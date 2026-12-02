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
def q11EdgeS002G016082E0U : Rat := ((187935481753586568241 : Rat) / 78554548910875045000)
def q11EdgeS002G016082E0LogArgument : Rat := ((35495729477227656132642596175247349834081 : Rat) / 6170817154591059718602667603752025000000)
def q11EdgeS002G016082E0AtanArgument : Rat := ((187935481753586568241 : Rat) / 13265902731250000000)
theorem q11EdgeS002G016082E0U_exact : q11EdgeS002G016082X = q11EdgeS002G016082E0U := by
  have hBridge1 : q11EdgeS002G016082X = N3.frac (187935481753586568241) (78554548910875045000) := rfl
  have hBridge2 : q11EdgeS002G016082E0U = N3.frac (187935481753586568241) (78554548910875045000) := rfl
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187935481753586568241 : Int) * 78554548910875045000 = (187935481753586568241 : Int) * 78554548910875045000 := rfl
  have hBridge6 : q11EdgeS002G016082X = q11EdgeS002G016082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G016082E0LogArgument_exact : q11EdgeS002G016082E0U ^ 2 + q11EdgeS002G016082Y ^ 2 = q11EdgeS002G016082E0LogArgument := by
  have hBridge1 : q11EdgeS002G016082E0U = N3.frac (187935481753586568241) (78554548910875045000) := rfl
  have hInt2 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187935481753586568241 : Int) * (187935481753586568241 : Int) * (6170817154591059718602667603752025000000 : Int) = (35319745301952669922916033675247349834081 : Int) * 78554548910875045000 * 78554548910875045000 := rfl
  have hBridge6 : (q11EdgeS002G016082E0U * q11EdgeS002G016082E0U) = N3.frac (35319745301952669922916033675247349834081) (6170817154591059718602667603752025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082E0U ^ 2) = (q11EdgeS002G016082E0U * q11EdgeS002G016082E0U) := pow_two q11EdgeS002G016082E0U
  have hBridge8 : (q11EdgeS002G016082E0U ^ 2) = N3.frac (35319745301952669922916033675247349834081) (6170817154591059718602667603752025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082Y = N3.frac (2653180546250000) (15710909782175009) := rfl
  have hInt10 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246832686183642388744106704150081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2653180546250000 : Int) * (2653180546250000 : Int) * (246832686183642388744106704150081 : Int) = (7039367010999448389062500000000 : Int) * 15710909782175009 * 15710909782175009 := rfl
  have hBridge14 : (q11EdgeS002G016082Y * q11EdgeS002G016082Y) = N3.frac (7039367010999448389062500000000) (246832686183642388744106704150081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G016082Y ^ 2) = (q11EdgeS002G016082Y * q11EdgeS002G016082Y) := pow_two q11EdgeS002G016082Y
  have hBridge16 : (q11EdgeS002G016082Y ^ 2) = N3.frac (7039367010999448389062500000000) (246832686183642388744106704150081) := hBridge15.trans hBridge14
  have hInt17 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246832686183642388744106704150081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((35319745301952669922916033675247349834081 : Int) * 246832686183642388744106704150081 + (7039367010999448389062500000000 : Int) * 6170817154591059718602667603752025000000) * (6170817154591059718602667603752025000000 : Int) = (35495729477227656132642596175247349834081 : Int) * 6170817154591059718602667603752025000000 * 246832686183642388744106704150081 := rfl
  have hBridge21 : ((q11EdgeS002G016082E0U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = N3.frac (35495729477227656132642596175247349834081) (6170817154591059718602667603752025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G016082E0LogArgument = N3.frac (35495729477227656132642596175247349834081) (6170817154591059718602667603752025000000) := rfl
  have hInt23 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35495729477227656132642596175247349834081 : Int) * 6170817154591059718602667603752025000000 = (35495729477227656132642596175247349834081 : Int) * 6170817154591059718602667603752025000000 := rfl
  have hBridge26 : ((q11EdgeS002G016082E0U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = q11EdgeS002G016082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G016082E0AtanArgument_exact : q11EdgeS002G016082E0U / q11EdgeS002G016082Y = q11EdgeS002G016082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G016082E0U = N3.frac (187935481753586568241) (78554548910875045000) := rfl
  have hBridge2 : q11EdgeS002G016082Y = N3.frac (2653180546250000) (15710909782175009) := rfl
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2653180546250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187935481753586568241 : Int) * 15710909782175009 * (13265902731250000000 : Int) = (187935481753586568241 : Int) * 78554548910875045000 * (2653180546250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G016082E0U / q11EdgeS002G016082Y) = N3.frac (187935481753586568241) (13265902731250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G016082E0AtanArgument = N3.frac (187935481753586568241) (13265902731250000000) := rfl
  have hInt10 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (187935481753586568241 : Int) * 13265902731250000000 = (187935481753586568241 : Int) * 13265902731250000000 := rfl
  have hBridge13 : (q11EdgeS002G016082E0U / q11EdgeS002G016082Y) = q11EdgeS002G016082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G016082E0LogK : Int := 3
def q11EdgeS002G016082E0LogDown : Rat := ((790575346807 : Rat) / 1099511627776)
def q11EdgeS002G016082E0LogUp : Rat := ((98821918351 : Rat) / 137438953472)
def q11EdgeS002G016082E0LogY : Rat := ((-308936280969 : Rat) / 1890086974583)
theorem q11EdgeS002G016082E0LogK_exact : logRed q11EdgeS002G016082E0LogArgument = q11EdgeS002G016082E0LogK := by
  have hBridge1 : q11EdgeS002G016082E0LogArgument = N3.frac (35495729477227656132642596175247349834081) (6170817154591059718602667603752025000000) := rfl
  have hInt2 : (6170817154591059718602667603752025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2903942139635704093597911859939778539679 : Int) * 35495729477227656132642596175247349834081 + (16704034818037249845018181937846796789005 : Int) * 6170817154591059718602667603752025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G016082E0LogArgument.num = (35495729477227656132642596175247349834081 : Int) ∧ q11EdgeS002G016082E0LogArgument.den = (6170817154591059718602667603752025000000 : Nat) := N3.canonical hInt2 (-2903942139635704093597911859939778539679) (16704034818037249845018181937846796789005) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 35495729477227656132642596175247349834081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (35495729477227656132642596175247349834081 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 35495729477227656132642596175247349834081 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6170817154591059718602667603752025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6170817154591059718602667603752025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6170817154591059718602667603752025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24683268618364238874410670415008100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35495729477227656132642596175247349834081 : Int) * 1 * (24683268618364238874410670415008100000000 : Int) = (35495729477227656132642596175247349834081 : Int) * 6170817154591059718602667603752025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G016082E0LogArgument / pow2z (2 : Int)) = N3.frac (35495729477227656132642596175247349834081) (24683268618364238874410670415008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24683268618364238874410670415008100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24683268618364238874410670415008099999999 rfl
  have hInt41 : (4 : Int) * 24683268618364238874410670415008100000000 < (35495729477227656132642596175247349834081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7754113958226012900285106865709649502242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G016082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G016082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G016082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 35495729477227656132642596175247349834081 : Int) - (Nat.log2 6170817154591059718602667603752025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G016082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G016082E0LogDown_exact : rdn (q11EdgeS002G016082E0LogArgument / pow2z q11EdgeS002G016082E0LogK) = q11EdgeS002G016082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G016082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G016082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G016082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082E0LogArgument = N3.frac (35495729477227656132642596175247349834081) (6170817154591059718602667603752025000000) := rfl
  have hInt10 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49366537236728477748821340830016200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35495729477227656132642596175247349834081 : Int) * 1 * (49366537236728477748821340830016200000000 : Int) = (35495729477227656132642596175247349834081 : Int) * 6170817154591059718602667603752025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082E0LogArgument / pow2z q11EdgeS002G016082E0LogK) = N3.frac (35495729477227656132642596175247349834081) (49366537236728477748821340830016200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49366537236728477748821340830016200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (790575346807 : Int) * 49366537236728477748821340830016200000000 ≤ (35495729477227656132642596175247349834081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15829963759435726908038825072250431033856 rfl
  have hInt18 : (35495729477227656132642596175247349834081 : Int) * 1099511627776 < ((790575346807 : Int)+1) * 49366537236728477748821340830016200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33536573477292750840782515757765768966143 rfl
  have hBridge19 : (rdn (q11EdgeS002G016082E0LogArgument / pow2z q11EdgeS002G016082E0LogK)) = N3.frac (790575346807) 1099511627776 := root129_rdn_cert (790575346807 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G016082E0LogDown = N3.frac (790575346807) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (790575346807 : Int) * 1099511627776 = (790575346807 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G016082E0LogArgument / pow2z q11EdgeS002G016082E0LogK)) = q11EdgeS002G016082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G016082E0LogUp_exact : rup (q11EdgeS002G016082E0LogArgument / pow2z q11EdgeS002G016082E0LogK) = q11EdgeS002G016082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G016082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G016082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G016082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082E0LogArgument = N3.frac (35495729477227656132642596175247349834081) (6170817154591059718602667603752025000000) := rfl
  have hInt10 : (6170817154591059718602667603752025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49366537236728477748821340830016200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35495729477227656132642596175247349834081 : Int) * 1 * (49366537236728477748821340830016200000000 : Int) = (35495729477227656132642596175247349834081 : Int) * 6170817154591059718602667603752025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082E0LogArgument / pow2z q11EdgeS002G016082E0LogK) = N3.frac (35495729477227656132642596175247349834081) (49366537236728477748821340830016200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49366537236728477748821340830016200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((790575346808 : Int)-1) * 49366537236728477748821340830016200000000 < (35495729477227656132642596175247349834081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15829963759435726908038825072250431033855 rfl
  have hInt18 : (35495729477227656132642596175247349834081 : Int) * 1099511627776 ≤ (790575346808 : Int) * 49366537236728477748821340830016200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33536573477292750840782515757765768966144 rfl
  have hBridge19 : (rup (q11EdgeS002G016082E0LogArgument / pow2z q11EdgeS002G016082E0LogK)) = N3.frac (790575346808) 1099511627776 := root129_rup_cert (790575346808 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G016082E0LogUp = N3.frac (98821918351) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (790575346808 : Int) * 137438953472 = (98821918351 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G016082E0LogArgument / pow2z q11EdgeS002G016082E0LogK)) = q11EdgeS002G016082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G016082E0LogY_exact : logCoordinate q11EdgeS002G016082E0LogDown = q11EdgeS002G016082E0LogY := by
  have hBridge1 : q11EdgeS002G016082E0LogDown = N3.frac (790575346807) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((790575346807 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-308936280969 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G016082E0LogDown - (1 : Rat)) = N3.frac (-308936280969) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((790575346807 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1890086974583 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G016082E0LogDown + (1 : Rat)) = N3.frac (1890086974583) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-308936280969 : Int) * 1099511627776 * (1890086974583 : Int) = (-308936280969 : Int) * 1099511627776 * (1890086974583 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G016082E0LogDown - (1 : Rat)) / (q11EdgeS002G016082E0LogDown + (1 : Rat))) = N3.frac (-308936280969) (1890086974583) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G016082E0LogDown = ((q11EdgeS002G016082E0LogDown - (1 : Rat)) / (q11EdgeS002G016082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G016082E0LogDown = N3.frac (-308936280969) (1890086974583) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G016082E0LogY = N3.frac (-308936280969) (1890086974583) := rfl
  have hInt23 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-308936280969 : Int) * 1890086974583 = (-308936280969 : Int) * 1890086974583 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G016082E0LogDown = q11EdgeS002G016082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G016082E0LogH0 : Rat := ((226043334863575735256746318692489980868013489793049437632497592505726250726420381133419304309496706022621700271448180183592908 : Rat) / 224015785064889591438487756502621123490581139245372320999056478157708435767800958995836932093071647467956201264425387620302865)
def q11EdgeS002G016082E0LogH1 : Rat := ((63731619736281474188852405330512820687092230534899565003534469485649484154671760370521623097786206689 : Rat) / 188120575155564408799109333570626045783175440456278752698828062445684716182675489080198957042331852355)
def q11EdgeS002G016082E0LogH2 : Rat := ((3579016121420130745976047862925911901509642484115358892448410264682064379488 : Rat) / 17553004523324248711372111384511062188262275198751705459100867783211371582065)
def q11EdgeS002G016082E0LogH3 : Rat := ((143365572944193297719978248129549948781356167576215 : Rat) / 982693044206530088382023746974235134631895670692717)
def q11EdgeS002G016082E0LogH4 : Rat := ((40155691117662111172473428 : Rat) / 353670448377343490714365011)
def q11EdgeS002G016082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082E0LogP1 : Rat := ((95441625698956911578961 : Rat) / 3572428771488318088023889)
def q11EdgeS002G016082E0LogP2 : Rat := ((9109103916059792380695471547249505634137839521 : Rat) / 12762247327357533615350957752912144605609034684321)
def q11EdgeS002G016082E0LogP3 : Rat := ((869387686409481322397166120668893379042506784654663116257957337917681 : Rat) / 45592219541101944704862626972756005683798117399355079114547708527821744369)
def q11EdgeS002G016082E0LogP4 : Rat := ((82975774153575845074283740477823333800526455993451971165817671547281743404173722361549509441 : Rat) / 162874956844644509782778643784091814530887827234873378960024296489770317041277479723115980123231041)
def q11EdgeS002G016082E0LogP5 : Rat := ((7919342778846769052894635359346089062797120883224982502966006507534769095360974597646797631225974389611762286470801 : Rat) / 581859181986726211528539627279535385689821140897070963633912930279762170825457036352823200241744538877808314972533474338449)
def q11EdgeS002G016082E0LogP6 : Rat := ((755834949280430634845859406603983874420932635962359272798252372814680447873133902783740226910316493344941517434857978093568663793132417761 : Rat) / 2078650482684038021411289071098609602043479369809217901528065698437259480417220850234888307836708807604732902270736715774406680657506332733983208161)
theorem q11EdgeS002G016082E0LogH6_exact : hsum (q11EdgeS002G016082E0LogY ^ 2) 6 0 = q11EdgeS002G016082E0LogH6 := by
  have hBridge1 : q11EdgeS002G016082E0LogY = N3.frac (-308936280969) (1890086974583) := rfl
  have hInt2 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308936280969 : Int) * (-308936280969 : Int) * (3572428771488318088023889 : Int) = (95441625698956911578961 : Int) * 1890086974583 * 1890086974583 := rfl
  have hBridge6 : (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogY) = N3.frac (95441625698956911578961) (3572428771488318088023889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082E0LogY ^ 2) = (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogY) := pow_two q11EdgeS002G016082E0LogY
  have hBridge8 : (q11EdgeS002G016082E0LogY ^ 2) = N3.frac (95441625698956911578961) (3572428771488318088023889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G016082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G016082E0LogH5_exact : hsum (q11EdgeS002G016082E0LogY ^ 2) 5 1 = q11EdgeS002G016082E0LogH5 := by
  have hBridge1 : q11EdgeS002G016082E0LogY = N3.frac (-308936280969) (1890086974583) := rfl
  have hInt2 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308936280969 : Int) * (-308936280969 : Int) * (3572428771488318088023889 : Int) = (95441625698956911578961 : Int) * 1890086974583 * 1890086974583 := rfl
  have hBridge6 : (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogY) = N3.frac (95441625698956911578961) (3572428771488318088023889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082E0LogY ^ 2) = (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogY) := pow_two q11EdgeS002G016082E0LogY
  have hBridge8 : (q11EdgeS002G016082E0LogY ^ 2) = N3.frac (95441625698956911578961) (3572428771488318088023889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95441625698956911578961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3572428771488318088023889 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G016082E0LogY ^ 2) * q11EdgeS002G016082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082E0LogY ^ 2) * q11EdgeS002G016082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082E0LogY ^ 2) * q11EdgeS002G016082E0LogH6)) = q11EdgeS002G016082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082E0LogY ^ 2) 5 0 q11EdgeS002G016082E0LogH6 q11EdgeS002G016082E0LogH5 q11EdgeS002G016082E0LogH6_exact hBridge32
theorem q11EdgeS002G016082E0LogH4_exact : hsum (q11EdgeS002G016082E0LogY ^ 2) 4 2 = q11EdgeS002G016082E0LogH4 := by
  have hBridge1 : q11EdgeS002G016082E0LogY = N3.frac (-308936280969) (1890086974583) := rfl
  have hInt2 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308936280969 : Int) * (-308936280969 : Int) * (3572428771488318088023889 : Int) = (95441625698956911578961 : Int) * 1890086974583 * 1890086974583 := rfl
  have hBridge6 : (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogY) = N3.frac (95441625698956911578961) (3572428771488318088023889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082E0LogY ^ 2) = (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogY) := pow_two q11EdgeS002G016082E0LogY
  have hBridge8 : (q11EdgeS002G016082E0LogY ^ 2) = N3.frac (95441625698956911578961) (3572428771488318088023889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082E0LogH4 = N3.frac (40155691117662111172473428) (353670448377343490714365011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39296716486371498968262779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95441625698956911578961 : Int) * (1 : Int) * (39296716486371498968262779 : Int) = (95441625698956911578961 : Int) * 3572428771488318088023889 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G016082E0LogY ^ 2) * q11EdgeS002G016082E0LogH5) = N3.frac (95441625698956911578961) (39296716486371498968262779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39296716486371498968262779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (353670448377343490714365011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39296716486371498968262779 + (95441625698956911578961 : Int) * 9) * (353670448377343490714365011 : Int) = (40155691117662111172473428 : Int) * 9 * 39296716486371498968262779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082E0LogY ^ 2) * q11EdgeS002G016082E0LogH5)) = N3.frac (40155691117662111172473428) (353670448377343490714365011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (353670448377343490714365011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (353670448377343490714365011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40155691117662111172473428 : Int) * 353670448377343490714365011 = (40155691117662111172473428 : Int) * 353670448377343490714365011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082E0LogY ^ 2) * q11EdgeS002G016082E0LogH5)) = q11EdgeS002G016082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082E0LogY ^ 2) 4 1 q11EdgeS002G016082E0LogH5 q11EdgeS002G016082E0LogH4 q11EdgeS002G016082E0LogH5_exact hBridge32
theorem q11EdgeS002G016082E0LogH3_exact : hsum (q11EdgeS002G016082E0LogY ^ 2) 3 3 = q11EdgeS002G016082E0LogH3 := by
  have hBridge1 : q11EdgeS002G016082E0LogY = N3.frac (-308936280969) (1890086974583) := rfl
  have hInt2 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308936280969 : Int) * (-308936280969 : Int) * (3572428771488318088023889 : Int) = (95441625698956911578961 : Int) * 1890086974583 * 1890086974583 := rfl
  have hBridge6 : (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogY) = N3.frac (95441625698956911578961) (3572428771488318088023889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082E0LogY ^ 2) = (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogY) := pow_two q11EdgeS002G016082E0LogY
  have hBridge8 : (q11EdgeS002G016082E0LogY ^ 2) = N3.frac (95441625698956911578961) (3572428771488318088023889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082E0LogH3 = N3.frac (143365572944193297719978248129549948781356167576215) (982693044206530088382023746974235134631895670692717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082E0LogH4 = N3.frac (40155691117662111172473428) (353670448377343490714365011) := rfl
  have hInt19 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (353670448377343490714365011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (140384720600932869768860535282033590661699381527531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95441625698956911578961 : Int) * (40155691117662111172473428 : Int) * (140384720600932869768860535282033590661699381527531 : Int) = (425836049037203993016816121073765445665255149812 : Int) * 3572428771488318088023889 * 353670448377343490714365011 := rfl
  have hBridge23 : ((q11EdgeS002G016082E0LogY ^ 2) * q11EdgeS002G016082E0LogH4) = N3.frac (425836049037203993016816121073765445665255149812) (140384720600932869768860535282033590661699381527531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (140384720600932869768860535282033590661699381527531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (982693044206530088382023746974235134631895670692717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 140384720600932869768860535282033590661699381527531 + (425836049037203993016816121073765445665255149812 : Int) * 7) * (982693044206530088382023746974235134631895670692717 : Int) = (143365572944193297719978248129549948781356167576215 : Int) * 7 * 140384720600932869768860535282033590661699381527531 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082E0LogY ^ 2) * q11EdgeS002G016082E0LogH4)) = N3.frac (143365572944193297719978248129549948781356167576215) (982693044206530088382023746974235134631895670692717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (982693044206530088382023746974235134631895670692717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (982693044206530088382023746974235134631895670692717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (143365572944193297719978248129549948781356167576215 : Int) * 982693044206530088382023746974235134631895670692717 = (143365572944193297719978248129549948781356167576215 : Int) * 982693044206530088382023746974235134631895670692717 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082E0LogY ^ 2) * q11EdgeS002G016082E0LogH4)) = q11EdgeS002G016082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082E0LogY ^ 2) 3 2 q11EdgeS002G016082E0LogH4 q11EdgeS002G016082E0LogH3 q11EdgeS002G016082E0LogH4_exact hBridge32
theorem q11EdgeS002G016082E0LogH2_exact : hsum (q11EdgeS002G016082E0LogY ^ 2) 2 4 = q11EdgeS002G016082E0LogH2 := by
  have hBridge1 : q11EdgeS002G016082E0LogY = N3.frac (-308936280969) (1890086974583) := rfl
  have hInt2 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308936280969 : Int) * (-308936280969 : Int) * (3572428771488318088023889 : Int) = (95441625698956911578961 : Int) * 1890086974583 * 1890086974583 := rfl
  have hBridge6 : (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogY) = N3.frac (95441625698956911578961) (3572428771488318088023889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082E0LogY ^ 2) = (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogY) := pow_two q11EdgeS002G016082E0LogY
  have hBridge8 : (q11EdgeS002G016082E0LogY ^ 2) = N3.frac (95441625698956911578961) (3572428771488318088023889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082E0LogH2 = N3.frac (3579016121420130745976047862925911901509642484115358892448410264682064379488) (17553004523324248711372111384511062188262275198751705459100867783211371582065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082E0LogH3 = N3.frac (143365572944193297719978248129549948781356167576215) (982693044206530088382023746974235134631895670692717) := rfl
  have hInt19 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (982693044206530088382023746974235134631895670692717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3510600904664849742274422276902212437652455039750341091820173556642274316413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95441625698956911578961 : Int) * (143365572944193297719978248129549948781356167576215 : Int) * (3510600904664849742274422276902212437652455039750341091820173556642274316413 : Int) = (13683043351056200740325117204739892771437488873003560125647341607958012615 : Int) * 3572428771488318088023889 * 982693044206530088382023746974235134631895670692717 := rfl
  have hBridge23 : ((q11EdgeS002G016082E0LogY ^ 2) * q11EdgeS002G016082E0LogH3) = N3.frac (13683043351056200740325117204739892771437488873003560125647341607958012615) (3510600904664849742274422276902212437652455039750341091820173556642274316413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3510600904664849742274422276902212437652455039750341091820173556642274316413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17553004523324248711372111384511062188262275198751705459100867783211371582065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3510600904664849742274422276902212437652455039750341091820173556642274316413 + (13683043351056200740325117204739892771437488873003560125647341607958012615 : Int) * 5) * (17553004523324248711372111384511062188262275198751705459100867783211371582065 : Int) = (3579016121420130745976047862925911901509642484115358892448410264682064379488 : Int) * 5 * 3510600904664849742274422276902212437652455039750341091820173556642274316413 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082E0LogY ^ 2) * q11EdgeS002G016082E0LogH3)) = N3.frac (3579016121420130745976047862925911901509642484115358892448410264682064379488) (17553004523324248711372111384511062188262275198751705459100867783211371582065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17553004523324248711372111384511062188262275198751705459100867783211371582065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17553004523324248711372111384511062188262275198751705459100867783211371582065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3579016121420130745976047862925911901509642484115358892448410264682064379488 : Int) * 17553004523324248711372111384511062188262275198751705459100867783211371582065 = (3579016121420130745976047862925911901509642484115358892448410264682064379488 : Int) * 17553004523324248711372111384511062188262275198751705459100867783211371582065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082E0LogY ^ 2) * q11EdgeS002G016082E0LogH3)) = q11EdgeS002G016082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082E0LogY ^ 2) 2 3 q11EdgeS002G016082E0LogH3 q11EdgeS002G016082E0LogH2 q11EdgeS002G016082E0LogH3_exact hBridge32
theorem q11EdgeS002G016082E0LogH1_exact : hsum (q11EdgeS002G016082E0LogY ^ 2) 1 5 = q11EdgeS002G016082E0LogH1 := by
  have hBridge1 : q11EdgeS002G016082E0LogY = N3.frac (-308936280969) (1890086974583) := rfl
  have hInt2 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308936280969 : Int) * (-308936280969 : Int) * (3572428771488318088023889 : Int) = (95441625698956911578961 : Int) * 1890086974583 * 1890086974583 := rfl
  have hBridge6 : (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogY) = N3.frac (95441625698956911578961) (3572428771488318088023889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082E0LogY ^ 2) = (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogY) := pow_two q11EdgeS002G016082E0LogY
  have hBridge8 : (q11EdgeS002G016082E0LogY ^ 2) = N3.frac (95441625698956911578961) (3572428771488318088023889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082E0LogH1 = N3.frac (63731619736281474188852405330512820687092230534899565003534469485649484154671760370521623097786206689) (188120575155564408799109333570626045783175440456278752698828062445684716182675489080198957042331852355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082E0LogH2 = N3.frac (3579016121420130745976047862925911901509642484115358892448410264682064379488) (17553004523324248711372111384511062188262275198751705459100867783211371582065) := rfl
  have hInt19 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17553004523324248711372111384511062188262275198751705459100867783211371582065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62706858385188136266369777856875348594391813485426250899609354148561572060891829693399652347443950785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95441625698956911578961 : Int) * (3579016121420130745976047862925911901509642484115358892448410264682064379488 : Int) * (62706858385188136266369777856875348594391813485426250899609354148561572060891829693399652347443950785 : Int) = (341587117031112640827542491212490697566805683157771367975038445695970697926643559040656916780751968 : Int) * 3572428771488318088023889 * 17553004523324248711372111384511062188262275198751705459100867783211371582065 := rfl
  have hBridge23 : ((q11EdgeS002G016082E0LogY ^ 2) * q11EdgeS002G016082E0LogH2) = N3.frac (341587117031112640827542491212490697566805683157771367975038445695970697926643559040656916780751968) (62706858385188136266369777856875348594391813485426250899609354148561572060891829693399652347443950785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62706858385188136266369777856875348594391813485426250899609354148561572060891829693399652347443950785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (188120575155564408799109333570626045783175440456278752698828062445684716182675489080198957042331852355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62706858385188136266369777856875348594391813485426250899609354148561572060891829693399652347443950785 + (341587117031112640827542491212490697566805683157771367975038445695970697926643559040656916780751968 : Int) * 3) * (188120575155564408799109333570626045783175440456278752698828062445684716182675489080198957042331852355 : Int) = (63731619736281474188852405330512820687092230534899565003534469485649484154671760370521623097786206689 : Int) * 3 * 62706858385188136266369777856875348594391813485426250899609354148561572060891829693399652347443950785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082E0LogY ^ 2) * q11EdgeS002G016082E0LogH2)) = N3.frac (63731619736281474188852405330512820687092230534899565003534469485649484154671760370521623097786206689) (188120575155564408799109333570626045783175440456278752698828062445684716182675489080198957042331852355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (188120575155564408799109333570626045783175440456278752698828062445684716182675489080198957042331852355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (188120575155564408799109333570626045783175440456278752698828062445684716182675489080198957042331852355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63731619736281474188852405330512820687092230534899565003534469485649484154671760370521623097786206689 : Int) * 188120575155564408799109333570626045783175440456278752698828062445684716182675489080198957042331852355 = (63731619736281474188852405330512820687092230534899565003534469485649484154671760370521623097786206689 : Int) * 188120575155564408799109333570626045783175440456278752698828062445684716182675489080198957042331852355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082E0LogY ^ 2) * q11EdgeS002G016082E0LogH2)) = q11EdgeS002G016082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082E0LogY ^ 2) 1 4 q11EdgeS002G016082E0LogH2 q11EdgeS002G016082E0LogH1 q11EdgeS002G016082E0LogH2_exact hBridge32
theorem q11EdgeS002G016082E0LogH0_exact : hsum (q11EdgeS002G016082E0LogY ^ 2) 0 6 = q11EdgeS002G016082E0LogH0 := by
  have hBridge1 : q11EdgeS002G016082E0LogY = N3.frac (-308936280969) (1890086974583) := rfl
  have hInt2 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308936280969 : Int) * (-308936280969 : Int) * (3572428771488318088023889 : Int) = (95441625698956911578961 : Int) * 1890086974583 * 1890086974583 := rfl
  have hBridge6 : (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogY) = N3.frac (95441625698956911578961) (3572428771488318088023889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082E0LogY ^ 2) = (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogY) := pow_two q11EdgeS002G016082E0LogY
  have hBridge8 : (q11EdgeS002G016082E0LogY ^ 2) = N3.frac (95441625698956911578961) (3572428771488318088023889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082E0LogH0 = N3.frac (226043334863575735256746318692489980868013489793049437632497592505726250726420381133419304309496706022621700271448180183592908) (224015785064889591438487756502621123490581139245372320999056478157708435767800958995836932093071647467956201264425387620302865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082E0LogH1 = N3.frac (63731619736281474188852405330512820687092230534899565003534469485649484154671760370521623097786206689) (188120575155564408799109333570626045783175440456278752698828062445684716182675489080198957042331852355) := rfl
  have hInt19 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (188120575155564408799109333570626045783175440456278752698828062445684716182675489080198957042331852355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (224015785064889591438487756502621123490581139245372320999056478157708435767800958995836932093071647467956201264425387620302865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95441625698956911578961 : Int) * (63731619736281474188852405330512820687092230534899565003534469485649484154671760370521623097786206689 : Int) * (224015785064889591438487756502621123490581139245372320999056478157708435767800958995836932093071647467956201264425387620302865 : Int) = (2027549798686143818258562189868857377432350547677116633441114348017814958619422137582372216425058554665499007022792563290043 : Int) * 3572428771488318088023889 * 188120575155564408799109333570626045783175440456278752698828062445684716182675489080198957042331852355 := rfl
  have hBridge23 : ((q11EdgeS002G016082E0LogY ^ 2) * q11EdgeS002G016082E0LogH1) = N3.frac (2027549798686143818258562189868857377432350547677116633441114348017814958619422137582372216425058554665499007022792563290043) (224015785064889591438487756502621123490581139245372320999056478157708435767800958995836932093071647467956201264425387620302865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (224015785064889591438487756502621123490581139245372320999056478157708435767800958995836932093071647467956201264425387620302865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (224015785064889591438487756502621123490581139245372320999056478157708435767800958995836932093071647467956201264425387620302865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 224015785064889591438487756502621123490581139245372320999056478157708435767800958995836932093071647467956201264425387620302865 + (2027549798686143818258562189868857377432350547677116633441114348017814958619422137582372216425058554665499007022792563290043 : Int) * 1) * (224015785064889591438487756502621123490581139245372320999056478157708435767800958995836932093071647467956201264425387620302865 : Int) = (226043334863575735256746318692489980868013489793049437632497592505726250726420381133419304309496706022621700271448180183592908 : Int) * 1 * 224015785064889591438487756502621123490581139245372320999056478157708435767800958995836932093071647467956201264425387620302865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082E0LogY ^ 2) * q11EdgeS002G016082E0LogH1)) = N3.frac (226043334863575735256746318692489980868013489793049437632497592505726250726420381133419304309496706022621700271448180183592908) (224015785064889591438487756502621123490581139245372320999056478157708435767800958995836932093071647467956201264425387620302865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (224015785064889591438487756502621123490581139245372320999056478157708435767800958995836932093071647467956201264425387620302865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (224015785064889591438487756502621123490581139245372320999056478157708435767800958995836932093071647467956201264425387620302865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (226043334863575735256746318692489980868013489793049437632497592505726250726420381133419304309496706022621700271448180183592908 : Int) * 224015785064889591438487756502621123490581139245372320999056478157708435767800958995836932093071647467956201264425387620302865 = (226043334863575735256746318692489980868013489793049437632497592505726250726420381133419304309496706022621700271448180183592908 : Int) * 224015785064889591438487756502621123490581139245372320999056478157708435767800958995836932093071647467956201264425387620302865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082E0LogY ^ 2) * q11EdgeS002G016082E0LogH1)) = q11EdgeS002G016082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082E0LogY ^ 2) 0 5 q11EdgeS002G016082E0LogH1 q11EdgeS002G016082E0LogH0 q11EdgeS002G016082E0LogH1_exact hBridge32
theorem q11EdgeS002G016082E0LogP0_exact : (q11EdgeS002G016082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G016082E0LogP0 := by
  have hBridge1 : q11EdgeS002G016082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G016082E0LogP1_exact : (q11EdgeS002G016082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G016082E0LogP1 := by
  have hBridge1 : q11EdgeS002G016082E0LogP1 = N3.frac (95441625698956911578961) (3572428771488318088023889) := rfl
  have hBridge2 : q11EdgeS002G016082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082E0LogY = N3.frac (-308936280969) (1890086974583) := rfl
  have hInt4 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308936280969 : Int) * (-308936280969 : Int) * (3572428771488318088023889 : Int) = (95441625698956911578961 : Int) * 1890086974583 * 1890086974583 := rfl
  have hBridge8 : (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogY) = N3.frac (95441625698956911578961) (3572428771488318088023889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082E0LogY ^ 2) = (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogY) := pow_two q11EdgeS002G016082E0LogY
  have hBridge10 : (q11EdgeS002G016082E0LogY ^ 2) = N3.frac (95441625698956911578961) (3572428771488318088023889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (95441625698956911578961 : Int) * (3572428771488318088023889 : Int) = (95441625698956911578961 : Int) * 1 * 3572428771488318088023889 := rfl
  have hBridge15 : (q11EdgeS002G016082E0LogP0 * (q11EdgeS002G016082E0LogY ^ 2)) = N3.frac (95441625698956911578961) (3572428771488318088023889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95441625698956911578961 : Int) * 3572428771488318088023889 = (95441625698956911578961 : Int) * 3572428771488318088023889 := rfl
  have hBridge19 : (q11EdgeS002G016082E0LogP0 * (q11EdgeS002G016082E0LogY ^ 2)) = q11EdgeS002G016082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082E0LogY ^ 2) 0 q11EdgeS002G016082E0LogP0 q11EdgeS002G016082E0LogP1 q11EdgeS002G016082E0LogP0_exact hBridge19
theorem q11EdgeS002G016082E0LogP2_exact : (q11EdgeS002G016082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G016082E0LogP2 := by
  have hBridge1 : q11EdgeS002G016082E0LogP2 = N3.frac (9109103916059792380695471547249505634137839521) (12762247327357533615350957752912144605609034684321) := rfl
  have hBridge2 : q11EdgeS002G016082E0LogP1 = N3.frac (95441625698956911578961) (3572428771488318088023889) := rfl
  have hBridge3 : q11EdgeS002G016082E0LogY = N3.frac (-308936280969) (1890086974583) := rfl
  have hInt4 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308936280969 : Int) * (-308936280969 : Int) * (3572428771488318088023889 : Int) = (95441625698956911578961 : Int) * 1890086974583 * 1890086974583 := rfl
  have hBridge8 : (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogY) = N3.frac (95441625698956911578961) (3572428771488318088023889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082E0LogY ^ 2) = (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogY) := pow_two q11EdgeS002G016082E0LogY
  have hBridge10 : (q11EdgeS002G016082E0LogY ^ 2) = N3.frac (95441625698956911578961) (3572428771488318088023889) := hBridge9.trans hBridge8
  have hInt11 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12762247327357533615350957752912144605609034684321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95441625698956911578961 : Int) * (95441625698956911578961 : Int) * (12762247327357533615350957752912144605609034684321 : Int) = (9109103916059792380695471547249505634137839521 : Int) * 3572428771488318088023889 * 3572428771488318088023889 := rfl
  have hBridge15 : (q11EdgeS002G016082E0LogP1 * (q11EdgeS002G016082E0LogY ^ 2)) = N3.frac (9109103916059792380695471547249505634137839521) (12762247327357533615350957752912144605609034684321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12762247327357533615350957752912144605609034684321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12762247327357533615350957752912144605609034684321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9109103916059792380695471547249505634137839521 : Int) * 12762247327357533615350957752912144605609034684321 = (9109103916059792380695471547249505634137839521 : Int) * 12762247327357533615350957752912144605609034684321 := rfl
  have hBridge19 : (q11EdgeS002G016082E0LogP1 * (q11EdgeS002G016082E0LogY ^ 2)) = q11EdgeS002G016082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082E0LogY ^ 2) 1 q11EdgeS002G016082E0LogP1 q11EdgeS002G016082E0LogP2 q11EdgeS002G016082E0LogP1_exact hBridge19
theorem q11EdgeS002G016082E0LogP3_exact : (q11EdgeS002G016082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G016082E0LogP3 := by
  have hBridge1 : q11EdgeS002G016082E0LogP3 = N3.frac (869387686409481322397166120668893379042506784654663116257957337917681) (45592219541101944704862626972756005683798117399355079114547708527821744369) := rfl
  have hBridge2 : q11EdgeS002G016082E0LogP2 = N3.frac (9109103916059792380695471547249505634137839521) (12762247327357533615350957752912144605609034684321) := rfl
  have hBridge3 : q11EdgeS002G016082E0LogY = N3.frac (-308936280969) (1890086974583) := rfl
  have hInt4 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308936280969 : Int) * (-308936280969 : Int) * (3572428771488318088023889 : Int) = (95441625698956911578961 : Int) * 1890086974583 * 1890086974583 := rfl
  have hBridge8 : (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogY) = N3.frac (95441625698956911578961) (3572428771488318088023889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082E0LogY ^ 2) = (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogY) := pow_two q11EdgeS002G016082E0LogY
  have hBridge10 : (q11EdgeS002G016082E0LogY ^ 2) = N3.frac (95441625698956911578961) (3572428771488318088023889) := hBridge9.trans hBridge8
  have hInt11 : (12762247327357533615350957752912144605609034684321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45592219541101944704862626972756005683798117399355079114547708527821744369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9109103916059792380695471547249505634137839521 : Int) * (95441625698956911578961 : Int) * (45592219541101944704862626972756005683798117399355079114547708527821744369 : Int) = (869387686409481322397166120668893379042506784654663116257957337917681 : Int) * 12762247327357533615350957752912144605609034684321 * 3572428771488318088023889 := rfl
  have hBridge15 : (q11EdgeS002G016082E0LogP2 * (q11EdgeS002G016082E0LogY ^ 2)) = N3.frac (869387686409481322397166120668893379042506784654663116257957337917681) (45592219541101944704862626972756005683798117399355079114547708527821744369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45592219541101944704862626972756005683798117399355079114547708527821744369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45592219541101944704862626972756005683798117399355079114547708527821744369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (869387686409481322397166120668893379042506784654663116257957337917681 : Int) * 45592219541101944704862626972756005683798117399355079114547708527821744369 = (869387686409481322397166120668893379042506784654663116257957337917681 : Int) * 45592219541101944704862626972756005683798117399355079114547708527821744369 := rfl
  have hBridge19 : (q11EdgeS002G016082E0LogP2 * (q11EdgeS002G016082E0LogY ^ 2)) = q11EdgeS002G016082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082E0LogY ^ 2) 2 q11EdgeS002G016082E0LogP2 q11EdgeS002G016082E0LogP3 q11EdgeS002G016082E0LogP2_exact hBridge19
theorem q11EdgeS002G016082E0LogP4_exact : (q11EdgeS002G016082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G016082E0LogP4 := by
  have hBridge1 : q11EdgeS002G016082E0LogP4 = N3.frac (82975774153575845074283740477823333800526455993451971165817671547281743404173722361549509441) (162874956844644509782778643784091814530887827234873378960024296489770317041277479723115980123231041) := rfl
  have hBridge2 : q11EdgeS002G016082E0LogP3 = N3.frac (869387686409481322397166120668893379042506784654663116257957337917681) (45592219541101944704862626972756005683798117399355079114547708527821744369) := rfl
  have hBridge3 : q11EdgeS002G016082E0LogY = N3.frac (-308936280969) (1890086974583) := rfl
  have hInt4 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308936280969 : Int) * (-308936280969 : Int) * (3572428771488318088023889 : Int) = (95441625698956911578961 : Int) * 1890086974583 * 1890086974583 := rfl
  have hBridge8 : (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogY) = N3.frac (95441625698956911578961) (3572428771488318088023889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082E0LogY ^ 2) = (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogY) := pow_two q11EdgeS002G016082E0LogY
  have hBridge10 : (q11EdgeS002G016082E0LogY ^ 2) = N3.frac (95441625698956911578961) (3572428771488318088023889) := hBridge9.trans hBridge8
  have hInt11 : (45592219541101944704862626972756005683798117399355079114547708527821744369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (162874956844644509782778643784091814530887827234873378960024296489770317041277479723115980123231041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (869387686409481322397166120668893379042506784654663116257957337917681 : Int) * (95441625698956911578961 : Int) * (162874956844644509782778643784091814530887827234873378960024296489770317041277479723115980123231041 : Int) = (82975774153575845074283740477823333800526455993451971165817671547281743404173722361549509441 : Int) * 45592219541101944704862626972756005683798117399355079114547708527821744369 * 3572428771488318088023889 := rfl
  have hBridge15 : (q11EdgeS002G016082E0LogP3 * (q11EdgeS002G016082E0LogY ^ 2)) = N3.frac (82975774153575845074283740477823333800526455993451971165817671547281743404173722361549509441) (162874956844644509782778643784091814530887827234873378960024296489770317041277479723115980123231041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (162874956844644509782778643784091814530887827234873378960024296489770317041277479723115980123231041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (162874956844644509782778643784091814530887827234873378960024296489770317041277479723115980123231041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82975774153575845074283740477823333800526455993451971165817671547281743404173722361549509441 : Int) * 162874956844644509782778643784091814530887827234873378960024296489770317041277479723115980123231041 = (82975774153575845074283740477823333800526455993451971165817671547281743404173722361549509441 : Int) * 162874956844644509782778643784091814530887827234873378960024296489770317041277479723115980123231041 := rfl
  have hBridge19 : (q11EdgeS002G016082E0LogP3 * (q11EdgeS002G016082E0LogY ^ 2)) = q11EdgeS002G016082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082E0LogY ^ 2) 3 q11EdgeS002G016082E0LogP3 q11EdgeS002G016082E0LogP4 q11EdgeS002G016082E0LogP3_exact hBridge19
theorem q11EdgeS002G016082E0LogP5_exact : (q11EdgeS002G016082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G016082E0LogP5 := by
  have hBridge1 : q11EdgeS002G016082E0LogP5 = N3.frac (7919342778846769052894635359346089062797120883224982502966006507534769095360974597646797631225974389611762286470801) (581859181986726211528539627279535385689821140897070963633912930279762170825457036352823200241744538877808314972533474338449) := rfl
  have hBridge2 : q11EdgeS002G016082E0LogP4 = N3.frac (82975774153575845074283740477823333800526455993451971165817671547281743404173722361549509441) (162874956844644509782778643784091814530887827234873378960024296489770317041277479723115980123231041) := rfl
  have hBridge3 : q11EdgeS002G016082E0LogY = N3.frac (-308936280969) (1890086974583) := rfl
  have hInt4 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308936280969 : Int) * (-308936280969 : Int) * (3572428771488318088023889 : Int) = (95441625698956911578961 : Int) * 1890086974583 * 1890086974583 := rfl
  have hBridge8 : (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogY) = N3.frac (95441625698956911578961) (3572428771488318088023889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082E0LogY ^ 2) = (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogY) := pow_two q11EdgeS002G016082E0LogY
  have hBridge10 : (q11EdgeS002G016082E0LogY ^ 2) = N3.frac (95441625698956911578961) (3572428771488318088023889) := hBridge9.trans hBridge8
  have hInt11 : (162874956844644509782778643784091814530887827234873378960024296489770317041277479723115980123231041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (581859181986726211528539627279535385689821140897070963633912930279762170825457036352823200241744538877808314972533474338449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82975774153575845074283740477823333800526455993451971165817671547281743404173722361549509441 : Int) * (95441625698956911578961 : Int) * (581859181986726211528539627279535385689821140897070963633912930279762170825457036352823200241744538877808314972533474338449 : Int) = (7919342778846769052894635359346089062797120883224982502966006507534769095360974597646797631225974389611762286470801 : Int) * 162874956844644509782778643784091814530887827234873378960024296489770317041277479723115980123231041 * 3572428771488318088023889 := rfl
  have hBridge15 : (q11EdgeS002G016082E0LogP4 * (q11EdgeS002G016082E0LogY ^ 2)) = N3.frac (7919342778846769052894635359346089062797120883224982502966006507534769095360974597646797631225974389611762286470801) (581859181986726211528539627279535385689821140897070963633912930279762170825457036352823200241744538877808314972533474338449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (581859181986726211528539627279535385689821140897070963633912930279762170825457036352823200241744538877808314972533474338449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (581859181986726211528539627279535385689821140897070963633912930279762170825457036352823200241744538877808314972533474338449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7919342778846769052894635359346089062797120883224982502966006507534769095360974597646797631225974389611762286470801 : Int) * 581859181986726211528539627279535385689821140897070963633912930279762170825457036352823200241744538877808314972533474338449 = (7919342778846769052894635359346089062797120883224982502966006507534769095360974597646797631225974389611762286470801 : Int) * 581859181986726211528539627279535385689821140897070963633912930279762170825457036352823200241744538877808314972533474338449 := rfl
  have hBridge19 : (q11EdgeS002G016082E0LogP4 * (q11EdgeS002G016082E0LogY ^ 2)) = q11EdgeS002G016082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082E0LogY ^ 2) 4 q11EdgeS002G016082E0LogP4 q11EdgeS002G016082E0LogP5 q11EdgeS002G016082E0LogP4_exact hBridge19
theorem q11EdgeS002G016082E0LogP6_exact : (q11EdgeS002G016082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G016082E0LogP6 := by
  have hBridge1 : q11EdgeS002G016082E0LogP6 = N3.frac (755834949280430634845859406603983874420932635962359272798252372814680447873133902783740226910316493344941517434857978093568663793132417761) (2078650482684038021411289071098609602043479369809217901528065698437259480417220850234888307836708807604732902270736715774406680657506332733983208161) := rfl
  have hBridge2 : q11EdgeS002G016082E0LogP5 = N3.frac (7919342778846769052894635359346089062797120883224982502966006507534769095360974597646797631225974389611762286470801) (581859181986726211528539627279535385689821140897070963633912930279762170825457036352823200241744538877808314972533474338449) := rfl
  have hBridge3 : q11EdgeS002G016082E0LogY = N3.frac (-308936280969) (1890086974583) := rfl
  have hInt4 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308936280969 : Int) * (-308936280969 : Int) * (3572428771488318088023889 : Int) = (95441625698956911578961 : Int) * 1890086974583 * 1890086974583 := rfl
  have hBridge8 : (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogY) = N3.frac (95441625698956911578961) (3572428771488318088023889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082E0LogY ^ 2) = (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogY) := pow_two q11EdgeS002G016082E0LogY
  have hBridge10 : (q11EdgeS002G016082E0LogY ^ 2) = N3.frac (95441625698956911578961) (3572428771488318088023889) := hBridge9.trans hBridge8
  have hInt11 : (581859181986726211528539627279535385689821140897070963633912930279762170825457036352823200241744538877808314972533474338449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2078650482684038021411289071098609602043479369809217901528065698437259480417220850234888307836708807604732902270736715774406680657506332733983208161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7919342778846769052894635359346089062797120883224982502966006507534769095360974597646797631225974389611762286470801 : Int) * (95441625698956911578961 : Int) * (2078650482684038021411289071098609602043479369809217901528065698437259480417220850234888307836708807604732902270736715774406680657506332733983208161 : Int) = (755834949280430634845859406603983874420932635962359272798252372814680447873133902783740226910316493344941517434857978093568663793132417761 : Int) * 581859181986726211528539627279535385689821140897070963633912930279762170825457036352823200241744538877808314972533474338449 * 3572428771488318088023889 := rfl
  have hBridge15 : (q11EdgeS002G016082E0LogP5 * (q11EdgeS002G016082E0LogY ^ 2)) = N3.frac (755834949280430634845859406603983874420932635962359272798252372814680447873133902783740226910316493344941517434857978093568663793132417761) (2078650482684038021411289071098609602043479369809217901528065698437259480417220850234888307836708807604732902270736715774406680657506332733983208161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2078650482684038021411289071098609602043479369809217901528065698437259480417220850234888307836708807604732902270736715774406680657506332733983208161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2078650482684038021411289071098609602043479369809217901528065698437259480417220850234888307836708807604732902270736715774406680657506332733983208161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (755834949280430634845859406603983874420932635962359272798252372814680447873133902783740226910316493344941517434857978093568663793132417761 : Int) * 2078650482684038021411289071098609602043479369809217901528065698437259480417220850234888307836708807604732902270736715774406680657506332733983208161 = (755834949280430634845859406603983874420932635962359272798252372814680447873133902783740226910316493344941517434857978093568663793132417761 : Int) * 2078650482684038021411289071098609602043479369809217901528065698437259480417220850234888307836708807604732902270736715774406680657506332733983208161 := rfl
  have hBridge19 : (q11EdgeS002G016082E0LogP5 * (q11EdgeS002G016082E0LogY ^ 2)) = q11EdgeS002G016082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082E0LogY ^ 2) 5 q11EdgeS002G016082E0LogP5 q11EdgeS002G016082E0LogP6 q11EdgeS002G016082E0LogP5_exact hBridge19
def q11EdgeS002G016082E0LogPositive : QI := ⟨((1923684789137 : Rat) / 1099511627776), ((60115149669 : Rat) / 34359738368)⟩
theorem q11EdgeS002G016082E0LogPositive_exact : logPos q11EdgeS002G016082E0LogArgument q11EdgeS002G016082E0LogK = q11EdgeS002G016082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G016082E0LogArgument q11EdgeS002G016082E0LogK q11EdgeS002G016082E0LogDown q11EdgeS002G016082E0LogUp q11EdgeS002G016082E0LogY q11EdgeS002G016082E0LogH0 q11EdgeS002G016082E0LogP6 q11EdgeS002G016082E0LogPositive
    q11EdgeS002G016082E0LogDown_exact q11EdgeS002G016082E0LogUp_exact q11EdgeS002G016082E0LogY_exact q11EdgeS002G016082E0LogH0_exact q11EdgeS002G016082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082E0LogDown = N3.frac (790575346807) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G016082E0LogUp = N3.frac (98821918351) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G016082E0LogY = N3.frac (-308936280969) (1890086974583) := rfl
  have hBridge7 : q11EdgeS002G016082E0LogH0 = N3.frac (226043334863575735256746318692489980868013489793049437632497592505726250726420381133419304309496706022621700271448180183592908) (224015785064889591438487756502621123490581139245372320999056478157708435767800958995836932093071647467956201264425387620302865) := rfl
  have hBridge8 : q11EdgeS002G016082E0LogP6 = N3.frac (755834949280430634845859406603983874420932635962359272798252372814680447873133902783740226910316493344941517434857978093568663793132417761) (2078650482684038021411289071098609602043479369809217901528065698437259480417220850234888307836708807604732902270736715774406680657506332733983208161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (790575346807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 790575346806 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G016082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1890086974583 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1890086974582 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-308936280969 : Int) * 1 < (0 : Int) * 1890086974583 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 308936280968 rfl
  have hBridge16 : q11EdgeS002G016082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G016082E0LogY) = N3.frac (308936280969) (1890086974583) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-308936280969) (1890086974583))
  have hInt18 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (224015785064889591438487756502621123490581139245372320999056478157708435767800958995836932093071647467956201264425387620302865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (423409317452132764218898262632726344407820937972767217880515378798650158900580299275367464671810207938164868886231220073195304054017080295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-308936280969 : Int) * (226043334863575735256746318692489980868013489793049437632497592505726250726420381133419304309496706022621700271448180183592908 : Int) * (423409317452132764218898262632726344407820937972767217880515378798650158900580299275367464671810207938164868886231220073195304054017080295 : Int) = (-69832987210583386631288940064339501439658049987587734727740718403565113735816347217442092871847186906784652065056618561722196629803767852 : Int) * 1890086974583 * 224015785064889591438487756502621123490581139245372320999056478157708435767800958995836932093071647467956201264425387620302865 := rfl
  have hBridge22 : (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogH0) = N3.frac (-69832987210583386631288940064339501439658049987587734727740718403565113735816347217442092871847186906784652065056618561722196629803767852) (423409317452132764218898262632726344407820937972767217880515378798650158900580299275367464671810207938164868886231220073195304054017080295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (423409317452132764218898262632726344407820937972767217880515378798650158900580299275367464671810207938164868886231220073195304054017080295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (423409317452132764218898262632726344407820937972767217880515378798650158900580299275367464671810207938164868886231220073195304054017080295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-69832987210583386631288940064339501439658049987587734727740718403565113735816347217442092871847186906784652065056618561722196629803767852 : Int) * (423409317452132764218898262632726344407820937972767217880515378798650158900580299275367464671810207938164868886231220073195304054017080295 : Int) = (-139665974421166773262577880128679002879316099975175469455481436807130227471632694434884185743694373813569304130113237123444393259607535704 : Int) * 1 * 423409317452132764218898262632726344407820937972767217880515378798650158900580299275367464671810207938164868886231220073195304054017080295 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogH0)) = N3.frac (-139665974421166773262577880128679002879316099975175469455481436807130227471632694434884185743694373813569304130113237123444393259607535704) (423409317452132764218898262632726344407820937972767217880515378798650158900580299275367464671810207938164868886231220073195304054017080295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2078650482684038021411289071098609602043479369809217901528065698437259480417220850234888307836708807604732902270736715774406680657506332733983208161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3928830202031766053395004736314823406784193536505480093404585708623338602383519491393406986674005319753579034164693769892585894985809569646337660863748805171863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (308936280969 : Int) * (755834949280430634845859406603983874420932635962359272798252372814680447873133902783740226910316493344941517434857978093568663793132417761 : Int) * (3928830202031766053395004736314823406784193536505480093404585708623338602383519491393406986674005319753579034164693769892585894985809569646337660863748805171863 : Int) = (233504838257088982980055463644879976342850456998689218009323413900047056212085253856957101985473350952727671265128496474925975689489053906034581890409 : Int) * 1890086974583 * 2078650482684038021411289071098609602043479369809217901528065698437259480417220850234888307836708807604732902270736715774406680657506332733983208161 := rfl
  have hBridge32 : ((-q11EdgeS002G016082E0LogY) * q11EdgeS002G016082E0LogP6) = N3.frac (233504838257088982980055463644879976342850456998689218009323413900047056212085253856957101985473350952727671265128496474925975689489053906034581890409) (3928830202031766053395004736314823406784193536505480093404585708623338602383519491393406986674005319753579034164693769892585894985809569646337660863748805171863) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1890086974583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-308936280969 : Int) * (-308936280969 : Int) * (3572428771488318088023889 : Int) = (95441625698956911578961 : Int) * 1890086974583 * 1890086974583 := rfl
  have hBridge37 : (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogY) = N3.frac (95441625698956911578961) (3572428771488318088023889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G016082E0LogY ^ 2) = (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogY) := pow_two q11EdgeS002G016082E0LogY
  have hBridge39 : (q11EdgeS002G016082E0LogY ^ 2) = N3.frac (95441625698956911578961) (3572428771488318088023889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3572428771488318088023889 - (95441625698956911578961 : Int) * 1) * (3572428771488318088023889 : Int) = (3476987145789361176444928 : Int) * 1 * 3572428771488318088023889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G016082E0LogY ^ 2)) = N3.frac (3476987145789361176444928) (3572428771488318088023889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3928830202031766053395004736314823406784193536505480093404585708623338602383519491393406986674005319753579034164693769892585894985809569646337660863748805171863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3572428771488318088023889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3823866893996136755751129164945782172320383709864275851450014699814211338860402433042026596968517241616221971730934930066491262698413271082158280630891788107776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3476987145789361176444928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (233504838257088982980055463644879976342850456998689218009323413900047056212085253856957101985473350952727671265128496474925975689489053906034581890409 : Int) * 3572428771488318088023889 * (3823866893996136755751129164945782172320383709864275851450014699814211338860402433042026596968517241616221971730934930066491262698413271082158280630891788107776 : Int) = (233504838257088982980055463644879976342850456998689218009323413900047056212085253856957101985473350952727671265128496474925975689489053906034581890409 : Int) * 3928830202031766053395004736314823406784193536505480093404585708623338602383519491393406986674005319753579034164693769892585894985809569646337660863748805171863 * (3476987145789361176444928 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G016082E0LogY) * q11EdgeS002G016082E0LogP6) / ((1 : Rat) - (q11EdgeS002G016082E0LogY ^ 2))) = N3.frac (233504838257088982980055463644879976342850456998689218009323413900047056212085253856957101985473350952727671265128496474925975689489053906034581890409) (3823866893996136755751129164945782172320383709864275851450014699814211338860402433042026596968517241616221971730934930066491262698413271082158280630891788107776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3823866893996136755751129164945782172320383709864275851450014699814211338860402433042026596968517241616221971730934930066491262698413271082158280630891788107776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1911933446998068377875564582472891086160191854932137925725007349907105669430201216521013298484258620808110985865467465033245631349206635541079140315445894053888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (233504838257088982980055463644879976342850456998689218009323413900047056212085253856957101985473350952727671265128496474925975689489053906034581890409 : Int) * (1911933446998068377875564582472891086160191854932137925725007349907105669430201216521013298484258620808110985865467465033245631349206635541079140315445894053888 : Int) = (233504838257088982980055463644879976342850456998689218009323413900047056212085253856957101985473350952727671265128496474925975689489053906034581890409 : Int) * 1 * 3823866893996136755751129164945782172320383709864275851450014699814211338860402433042026596968517241616221971730934930066491262698413271082158280630891788107776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G016082E0LogY) * q11EdgeS002G016082E0LogP6) / ((1 : Rat) - (q11EdgeS002G016082E0LogY ^ 2)))) = N3.frac (233504838257088982980055463644879976342850456998689218009323413900047056212085253856957101985473350952727671265128496474925975689489053906034581890409) (1911933446998068377875564582472891086160191854932137925725007349907105669430201216521013298484258620808110985865467465033245631349206635541079140315445894053888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G016082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G016082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G016082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G016082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((98821918351 : Int) * 1099511627776 - (790575346807 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G016082E0LogUp - q11EdgeS002G016082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (790575346807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (790575346807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (790575346807 : Int) = (1 : Int) * 1099511627776 * (790575346807 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G016082E0LogUp - q11EdgeS002G016082E0LogDown) / q11EdgeS002G016082E0LogDown) = N3.frac (1) (790575346807) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (423409317452132764218898262632726344407820937972767217880515378798650158900580299275367464671810207938164868886231220073195304054017080295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1911933446998068377875564582472891086160191854932137925725007349907105669430201216521013298484258620808110985865467465033245631349206635541079140315445894053888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (736094377094256325482092364252063068171673864148873101404127829714235682730627468360590119916439569011122729558204974037799568069444554683315469021446669210746880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-139665974421166773262577880128679002879316099975175469455481436807130227471632694434884185743694373813569304130113237123444393259607535704 : Int) * 1911933446998068377875564582472891086160191854932137925725007349907105669430201216521013298484258620808110985865467465033245631349206635541079140315445894053888 - (233504838257088982980055463644879976342850456998689218009323413900047056212085253856957101985473350952727671265128496474925975689489053906034581890409 : Int) * 423409317452132764218898262632726344407820937972767217880515378798650158900580299275367464671810207938164868886231220073195304054017080295) * (736094377094256325482092364252063068171673864148873101404127829714235682730627468360590119916439569011122729558204974037799568069444554683315469021446669210746880 : Int) = (-242808398973170654935745470882672634096745493939216006225133118268593225920481705126494663516070999419694376876616280382236740494302498234856620636814358802662121 : Int) * 423409317452132764218898262632726344407820937972767217880515378798650158900580299275367464671810207938164868886231220073195304054017080295 * 1911933446998068377875564582472891086160191854932137925725007349907105669430201216521013298484258620808110985865467465033245631349206635541079140315445894053888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082E0LogY) * q11EdgeS002G016082E0LogP6) / ((1 : Rat) - (q11EdgeS002G016082E0LogY ^ 2))))) = N3.frac (-242808398973170654935745470882672634096745493939216006225133118268593225920481705126494663516070999419694376876616280382236740494302498234856620636814358802662121) (736094377094256325482092364252063068171673864148873101404127829714235682730627468360590119916439569011122729558204974037799568069444554683315469021446669210746880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G016082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (736094377094256325482092364252063068171673864148873101404127829714235682730627468360590119916439569011122729558204974037799568069444554683315469021446669210746880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (70199430188584930942734943795400912110488306441199598446285994502471512101233240924891483298915821934807084041424271968631703192657905071574732687134425088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-242808398973170654935745470882672634096745493939216006225133118268593225920481705126494663516070999419694376876616280382236740494302498234856620636814358802662121 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 736094377094256325482092364252063068171673864148873101404127829714235682730627468360590119916439569011122729558204974037799568069444554683315469021446669210746880) * (70199430188584930942734943795400912110488306441199598446285994502471512101233240924891483298915821934807084041424271968631703192657905071574732687134425088000000000000000000000 : Int) = (122819597945553610315890276345884070619618278881857521441478818384365378037540515996584172673506241470117818352665587903754930423686075829491936122645336751433683004181130095463 : Int) * 736094377094256325482092364252063068171673864148873101404127829714235682730627468360590119916439569011122729558204974037799568069444554683315469021446669210746880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082E0LogY) * q11EdgeS002G016082E0LogP6) / ((1 : Rat) - (q11EdgeS002G016082E0LogY ^ 2))))) + ((q11EdgeS002G016082E0LogK : Rat) * L2.lo)) = N3.frac (122819597945553610315890276345884070619618278881857521441478818384365378037540515996584172673506241470117818352665587903754930423686075829491936122645336751433683004181130095463) (70199430188584930942734943795400912110488306441199598446285994502471512101233240924891483298915821934807084041424271968631703192657905071574732687134425088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (423409317452132764218898262632726344407820937972767217880515378798650158900580299275367464671810207938164868886231220073195304054017080295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1911933446998068377875564582472891086160191854932137925725007349907105669430201216521013298484258620808110985865467465033245631349206635541079140315445894053888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (736094377094256325482092364252063068171673864148873101404127829714235682730627468360590119916439569011122729558204974037799568069444554683315469021446669210746880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-139665974421166773262577880128679002879316099975175469455481436807130227471632694434884185743694373813569304130113237123444393259607535704 : Int) * 1911933446998068377875564582472891086160191854932137925725007349907105669430201216521013298484258620808110985865467465033245631349206635541079140315445894053888 + (233504838257088982980055463644879976342850456998689218009323413900047056212085253856957101985473350952727671265128496474925975689489053906034581890409 : Int) * 423409317452132764218898262632726344407820937972767217880515378798650158900580299275367464671810207938164868886231220073195304054017080295) * (736094377094256325482092364252063068171673864148873101404127829714235682730627468360590119916439569011122729558204974037799568069444554683315469021446669210746880 : Int) = (-242808398793371929477786953988029927090187912155221154336142420401414197217445471843189018046214030890879896643015973508087798208609496953950049129167730747047191 : Int) * 423409317452132764218898262632726344407820937972767217880515378798650158900580299275367464671810207938164868886231220073195304054017080295 * 1911933446998068377875564582472891086160191854932137925725007349907105669430201216521013298484258620808110985865467465033245631349206635541079140315445894053888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082E0LogY) * q11EdgeS002G016082E0LogP6) / ((1 : Rat) - (q11EdgeS002G016082E0LogY ^ 2))))) = N3.frac (-242808398793371929477786953988029927090187912155221154336142420401414197217445471843189018046214030890879896643015973508087798208609496953950049129167730747047191) (736094377094256325482092364252063068171673864148873101404127829714235682730627468360590119916439569011122729558204974037799568069444554683315469021446669210746880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (736094377094256325482092364252063068171673864148873101404127829714235682730627468360590119916439569011122729558204974037799568069444554683315469021446669210746880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (790575346807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (736094377094256325482092364252063068171673864148873101404127829714235682730627468360590119916439569011122729558204974037799568069444554683315469021446669210746880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-242808398793371929477786953988029927090187912155221154336142420401414197217445471843189018046214030890879896643015973508087798208609496953950049129167730747047191 : Int) * 790575346807 + (1 : Int) * 736094377094256325482092364252063068171673864148873101404127829714235682730627468360590119916439569011122729558204974037799568069444554683315469021446669210746880) * (736094377094256325482092364252063068171673864148873101404127829714235682730627468360590119916439569011122729558204974037799568069444554683315469021446669210746880 : Int) = (-242808398792440842542092314746931560614330617558843951947551275574832324583812061692060341847399517862196192212314724124601082798736318044698065985594006058499351 : Int) * 736094377094256325482092364252063068171673864148873101404127829714235682730627468360590119916439569011122729558204974037799568069444554683315469021446669210746880 * 790575346807 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082E0LogY) * q11EdgeS002G016082E0LogP6) / ((1 : Rat) - (q11EdgeS002G016082E0LogY ^ 2))))) + ((q11EdgeS002G016082E0LogUp - q11EdgeS002G016082E0LogDown) / q11EdgeS002G016082E0LogDown)) = N3.frac (-242808398792440842542092314746931560614330617558843951947551275574832324583812061692060341847399517862196192212314724124601082798736318044698065985594006058499351) (736094377094256325482092364252063068171673864148873101404127829714235682730627468360590119916439569011122729558204974037799568069444554683315469021446669210746880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G016082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (736094377094256325482092364252063068171673864148873101404127829714235682730627468360590119916439569011122729558204974037799568069444554683315469021446669210746880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (70199430188584930942734943795400912110488306441199598446285994502471512101233240924891483298915821934807084041424271968631703192657905071574732687134425088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-242808398792440842542092314746931560614330617558843951947551275574832324583812061692060341847399517862196192212314724124601082798736318044698065985594006058499351 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 736094377094256325482092364252063068171673864148873101404127829714235682730627468360590119916439569011122729558204974037799568069444554683315469021446669210746880) * (70199430188584930942734943795400912110488306441199598446285994502471512101233240924891483298915821934807084041424271968631703192657905071574732687134425088000000000000000000000 : Int) = (122819597962789348344975572906841392021105739349494415999631671805214941697292601388923595730763260890987641333932646749720222961779718551838428256303620596211049299715677901977 : Int) * 736094377094256325482092364252063068171673864148873101404127829714235682730627468360590119916439569011122729558204974037799568069444554683315469021446669210746880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082E0LogY) * q11EdgeS002G016082E0LogP6) / ((1 : Rat) - (q11EdgeS002G016082E0LogY ^ 2))))) + ((q11EdgeS002G016082E0LogUp - q11EdgeS002G016082E0LogDown) / q11EdgeS002G016082E0LogDown)) + ((q11EdgeS002G016082E0LogK : Rat) * L2.hi)) = N3.frac (122819597962789348344975572906841392021105739349494415999631671805214941697292601388923595730763260890987641333932646749720222961779718551838428256303620596211049299715677901977) (70199430188584930942734943795400912110488306441199598446285994502471512101233240924891483298915821934807084041424271968631703192657905071574732687134425088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (70199430188584930942734943795400912110488306441199598446285994502471512101233240924891483298915821934807084041424271968631703192657905071574732687134425088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1923684789137 : Int) * 70199430188584930942734943795400912110488306441199598446285994502471512101233240924891483298915821934807084041424271968631703192657905071574732687134425088000000000000000000000 ≤ (122819597945553610315890276345884070619618278881857521441478818384365378037540515996584172673506241470117818352665587903754930423686075829491936122645336751433683004181130095463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43960474907326326536113601123263310711400168156451371135399252983362312700238647563065288732552894440138989506581338151410777122045571488260268521522032585980165205745402380288 rfl
  have hInt115 : (122819597945553610315890276345884070619618278881857521441478818384365378037540515996584172673506241470117818352665587903754930423686075829491936122645336751433683004181130095463 : Int) * 1099511627776 < ((1923684789137 : Int)+1) * 70199430188584930942734943795400912110488306441199598446285994502471512101233240924891483298915821934807084041424271968631703192657905071574732687134425088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26238955281258604406621342672137601399088138284748227310886741519109199400994593361826194566362927494668094534842933817220926070612333583314464165612392502019834794254597619711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082E0LogY) * q11EdgeS002G016082E0LogP6) / ((1 : Rat) - (q11EdgeS002G016082E0LogY ^ 2))))) + ((q11EdgeS002G016082E0LogK : Rat) * L2.lo))) = N3.frac (1923684789137) 1099511627776 := root129_rdn_cert (1923684789137 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (70199430188584930942734943795400912110488306441199598446285994502471512101233240924891483298915821934807084041424271968631703192657905071574732687134425088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1923684789408 : Int)-1) * 70199430188584930942734943795400912110488306441199598446285994502471512101233240924891483298915821934807084041424271968631703192657905071574732687134425088000000000000000000000 < (122819597962789348344975572906841392021105739349494415999631671805214941697292601388923595730763260890987641333932646749720222961779718551838428256303620596211049299715677901977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41008700269675426083558039379296327303449532780879947215614453669405271708934244223736671067904863972143325017306755180218512668978778325281470913032990751369903990043838513151 rfl
  have hInt119 : (122819597962789348344975572906841392021105739349494415999631671805214941697292601388923595730763260890987641333932646749720222961779718551838428256303620596211049299715677901977 : Int) * 1099511627776 ≤ (1923684789408 : Int) * 70199430188584930942734943795400912110488306441199598446285994502471512101233240924891483298915821934807084041424271968631703192657905071574732687134425088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29190729918909504859176904416104584807038773660319651230671540833066240392298996701154812231010957962663759024117516788413190523679126746293261774101434336630096009956161486848 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082E0LogY) * q11EdgeS002G016082E0LogP6) / ((1 : Rat) - (q11EdgeS002G016082E0LogY ^ 2))))) + ((q11EdgeS002G016082E0LogUp - q11EdgeS002G016082E0LogDown) / q11EdgeS002G016082E0LogDown)) + ((q11EdgeS002G016082E0LogK : Rat) * L2.hi))) = N3.frac (1923684789408) 1099511627776 := root129_rup_cert (1923684789408 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G016082E0LogPositive.lo = N3.frac (1923684789137) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G016082E0LogPositive.hi = N3.frac (60115149669) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1923684789137 : Int) * 1099511627776 = (1923684789137 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082E0LogY) * q11EdgeS002G016082E0LogP6) / ((1 : Rat) - (q11EdgeS002G016082E0LogY ^ 2))))) + ((q11EdgeS002G016082E0LogK : Rat) * L2.lo))) = q11EdgeS002G016082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1923684789408 : Int) * 34359738368 = (60115149669 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G016082E0LogY * q11EdgeS002G016082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082E0LogY) * q11EdgeS002G016082E0LogP6) / ((1 : Rat) - (q11EdgeS002G016082E0LogY ^ 2))))) + ((q11EdgeS002G016082E0LogUp - q11EdgeS002G016082E0LogDown) / q11EdgeS002G016082E0LogDown)) + ((q11EdgeS002G016082E0LogK : Rat) * L2.hi))) = q11EdgeS002G016082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G016082E0LogValue : QI := ⟨((1923684789137 : Rat) / 1099511627776), ((60115149669 : Rat) / 34359738368)⟩
theorem q11EdgeS002G016082E0LogValue_exact : logI q11EdgeS002G016082E0LogArgument = q11EdgeS002G016082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G016082E0LogArgument q11EdgeS002G016082E0LogK q11EdgeS002G016082E0LogPositive q11EdgeS002G016082E0LogValue q11EdgeS002G016082E0LogK_exact q11EdgeS002G016082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082E0LogArgument = N3.frac (35495729477227656132642596175247349834081) (6170817154591059718602667603752025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6170817154591059718602667603752025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6170817154591059718602667603752024999999 rfl
  have hInt7 : (0 : Int) * 6170817154591059718602667603752025000000 < (35495729477227656132642596175247349834081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35495729477227656132642596175247349834080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G016082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082E0LogPositive.lo = N3.frac (1923684789137) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G016082E0LogPositive.hi = N3.frac (60115149669) (34359738368) := rfl
  have hBridge11 : q11EdgeS002G016082E0LogValue.lo = N3.frac (1923684789137) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G016082E0LogValue.hi = N3.frac (60115149669) (34359738368) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1923684789137 : Int) * 1099511627776 = (1923684789137 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G016082E0LogPositive.lo = q11EdgeS002G016082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (60115149669 : Int) * 34359738368 = (60115149669 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS002G016082E0LogPositive.hi = q11EdgeS002G016082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G016082E0AtanMagnitude : Rat := ((187935481753586568241 : Rat) / 13265902731250000000)
def q11EdgeS002G016082E0AtanReduced : Rat := ((13265902731250000000 : Rat) / 187935481753586568241)
def q11EdgeS002G016082E0AtanRatio : Rat := ((13265902731250000000 : Rat) / 187935481753586568241)
def q11EdgeS002G016082E0AtanDown : Rat := ((77611817469 : Rat) / 1099511627776)
def q11EdgeS002G016082E0AtanUp : Rat := ((38805908735 : Rat) / 549755813888)
def q11EdgeS002G016082E0AtanIndex : Nat := 0
theorem q11EdgeS002G016082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G016082E0AtanArgument = q11EdgeS002G016082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G016082E0AtanArgument = N3.frac (187935481753586568241) (13265902731250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt5 : (0 : Int) * 13265902731250000000 ≤ (187935481753586568241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187935481753586568241 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G016082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G016082E0AtanMagnitude = N3.frac (187935481753586568241) (13265902731250000000) := rfl
  have hInt8 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (187935481753586568241 : Int) * 13265902731250000000 = (187935481753586568241 : Int) * 13265902731250000000 := rfl
  have hBridge11 : q11EdgeS002G016082E0AtanArgument = q11EdgeS002G016082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G016082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G016082E0AtanMagnitude = q11EdgeS002G016082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G016082E0AtanMagnitude = N3.frac (187935481753586568241) (13265902731250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt5 : (1 : Int) * 13265902731250000000 < (187935481753586568241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174669579022336568240 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G016082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13265902731250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (187935481753586568241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (187935481753586568241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13265902731250000000 * (187935481753586568241 : Int) = (13265902731250000000 : Int) * 1 * (187935481753586568241 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G016082E0AtanMagnitude) = N3.frac (13265902731250000000) (187935481753586568241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G016082E0AtanReduced = N3.frac (13265902731250000000) (187935481753586568241) := rfl
  have hInt14 : (187935481753586568241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (187935481753586568241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13265902731250000000 : Int) * 187935481753586568241 = (13265902731250000000 : Int) * 187935481753586568241 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G016082E0AtanMagnitude) = q11EdgeS002G016082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G016082E0AtanIndex_exact : atIdx q11EdgeS002G016082E0AtanReduced = q11EdgeS002G016082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G016082E0AtanReduced = N3.frac (13265902731250000000) (187935481753586568241) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (187935481753586568241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187935481753586568240 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (13265902731250000000 : Int) * 8 < (1 : Int) * 187935481753586568241 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81808259903586568240 rfl
  have hBridge13 : q11EdgeS002G016082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G016082E0AtanIndex]
theorem q11EdgeS002G016082E0AtanRatio_exact : (q11EdgeS002G016082E0AtanReduced - (q11EdgeS002G016082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G016082E0AtanReduced * ((q11EdgeS002G016082E0AtanIndex : Rat) / 4)) = q11EdgeS002G016082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G016082E0AtanReduced = N3.frac (13265902731250000000) (187935481753586568241) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G016082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G016082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G016082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G016082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (187935481753586568241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (187935481753586568241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13265902731250000000 : Int) * 1 - (0 : Int) * 187935481753586568241) * (187935481753586568241 : Int) = (13265902731250000000 : Int) * 187935481753586568241 * 1 := rfl
  have hBridge16 : (q11EdgeS002G016082E0AtanReduced - ((q11EdgeS002G016082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (13265902731250000000) (187935481753586568241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (187935481753586568241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13265902731250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 187935481753586568241 * 1 := rfl
  have hBridge22 : (q11EdgeS002G016082E0AtanReduced * ((q11EdgeS002G016082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G016082E0AtanReduced * ((q11EdgeS002G016082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (187935481753586568241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (187935481753586568241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (13265902731250000000 : Int) * 1 * (187935481753586568241 : Int) = (13265902731250000000 : Int) * 187935481753586568241 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G016082E0AtanReduced - ((q11EdgeS002G016082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082E0AtanReduced * ((q11EdgeS002G016082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (13265902731250000000) (187935481753586568241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G016082E0AtanRatio = N3.frac (13265902731250000000) (187935481753586568241) := rfl
  have hInt35 : (187935481753586568241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (187935481753586568241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (13265902731250000000 : Int) * 187935481753586568241 = (13265902731250000000 : Int) * 187935481753586568241 := rfl
  have hBridge38 : ((q11EdgeS002G016082E0AtanReduced - ((q11EdgeS002G016082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082E0AtanReduced * ((q11EdgeS002G016082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G016082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G016082E0AtanDown_exact : rdn q11EdgeS002G016082E0AtanRatio = q11EdgeS002G016082E0AtanDown := by
  have hBridge1 : q11EdgeS002G016082E0AtanRatio = N3.frac (13265902731250000000) (187935481753586568241) := rfl
  have hInt2 : 0 < (187935481753586568241 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (77611817469 : Int) * 187935481753586568241 ≤ (13265902731250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146830992789395597971 rfl
  have hInt4 : (13265902731250000000 : Int) * 1099511627776 < ((77611817469 : Int)+1) * 187935481753586568241 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41104488964190970269 rfl
  have hBridge5 : (rdn q11EdgeS002G016082E0AtanRatio) = N3.frac (77611817469) 1099511627776 := root129_rdn_cert (77611817469 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082E0AtanDown = N3.frac (77611817469) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77611817469 : Int) * 1099511627776 = (77611817469 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G016082E0AtanRatio) = q11EdgeS002G016082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G016082E0AtanUp_exact : rup q11EdgeS002G016082E0AtanRatio = q11EdgeS002G016082E0AtanUp := by
  have hBridge1 : q11EdgeS002G016082E0AtanRatio = N3.frac (13265902731250000000) (187935481753586568241) := rfl
  have hInt2 : 0 < (187935481753586568241 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((77611817470 : Int)-1) * 187935481753586568241 < (13265902731250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146830992789395597970 rfl
  have hInt4 : (13265902731250000000 : Int) * 1099511627776 ≤ (77611817470 : Int) * 187935481753586568241 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41104488964190970270 rfl
  have hBridge5 : (rup q11EdgeS002G016082E0AtanRatio) = N3.frac (77611817470) 1099511627776 := root129_rup_cert (77611817470 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082E0AtanUp = N3.frac (38805908735) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77611817470 : Int) * 549755813888 = (38805908735 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G016082E0AtanRatio) = q11EdgeS002G016082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G016082E0AtanH0 : Rat := ((992519944234431919866740441189905904695980348357415860071605012196447250794061333193501357055440458903578181423137806883557 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G016082E0AtanH1 : Rat := ((819905244977286551420709534074412723668543099729439525272327603793877375353428938403943062699119369 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G016082E0AtanH2 : Rat := ((135564900650993450068089145769427771873450731299345775985170701276716193877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G016082E0AtanH3 : Rat := ((16014469768698863004698911205368368768836914526775 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G016082E0AtanH4 : Rat := ((13243971667863348559674287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G016082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082E0AtanP1 : Rat := ((6023594210841373565961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G016082E0AtanP2 : Rat := ((36283687216881709981447374849117929217853521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G016082E0AtanP3 : Rat := ((218558208267587817799026930486656166972716914165158818589929598681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G016082E0AtanP4 : Rat := ((1316505958052505209020900836470784204577080796467064307656459923423410201216174612097441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G016082E0AtanP5 : Rat := ((7930097667463246565588677038133015571011950812700328426912218610852318347208923983643658935828269863772805801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G016082E0AtanP6 : Rat := ((47767690401138291953174900376253513276125765645015156454075655538811258894259249029541236772669970862502855658753569515925716939761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G016082E0AtanH6_exact : hsum (-q11EdgeS002G016082E0AtanDown ^ 2) 6 0 = q11EdgeS002G016082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G016082E0AtanDown = N3.frac (77611817469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77611817469 : Int) * (77611817469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6023594210841373565961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanDown) = N3.frac (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082E0AtanDown ^ 2) = (q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanDown) := pow_two q11EdgeS002G016082E0AtanDown
  have hBridge8 : (q11EdgeS002G016082E0AtanDown ^ 2) = N3.frac (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082E0AtanDown ^ 2)) = N3.frac (-6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G016082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G016082E0AtanH5_exact : hsum (-q11EdgeS002G016082E0AtanDown ^ 2) 5 1 = q11EdgeS002G016082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G016082E0AtanDown = N3.frac (77611817469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77611817469 : Int) * (77611817469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6023594210841373565961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanDown) = N3.frac (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082E0AtanDown ^ 2) = (q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanDown) := pow_two q11EdgeS002G016082E0AtanDown
  have hBridge8 : (q11EdgeS002G016082E0AtanDown ^ 2) = N3.frac (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082E0AtanDown ^ 2)) = N3.frac (-6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6023594210841373565961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082E0AtanDown ^ 2)) * q11EdgeS002G016082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082E0AtanDown ^ 2)) * q11EdgeS002G016082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082E0AtanDown ^ 2)) * q11EdgeS002G016082E0AtanH6)) = q11EdgeS002G016082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082E0AtanDown ^ 2) 5 0 q11EdgeS002G016082E0AtanH6 q11EdgeS002G016082E0AtanH5 q11EdgeS002G016082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_45e4bf7813fc3625 : q11EdgeS002G016082E0AtanH4 = N3.frac (13243971667863348559674287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G016082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082E0AtanH4_exact : hsum (-q11EdgeS002G016082E0AtanDown ^ 2) 4 2 = q11EdgeS002G016082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G016082E0AtanDown = N3.frac (77611817469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77611817469 : Int) * (77611817469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6023594210841373565961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanDown) = N3.frac (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082E0AtanDown ^ 2) = (q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanDown) := pow_two q11EdgeS002G016082E0AtanDown
  have hBridge8 : (q11EdgeS002G016082E0AtanDown ^ 2) = N3.frac (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082E0AtanDown ^ 2)) = N3.frac (-6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082E0AtanH4 = N3.frac (13243971667863348559674287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_45e4bf7813fc3625
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6023594210841373565961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6023594210841373565961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082E0AtanDown ^ 2)) * q11EdgeS002G016082E0AtanH5) = N3.frac (-6023594210841373565961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6023594210841373565961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13243971667863348559674287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082E0AtanDown ^ 2)) * q11EdgeS002G016082E0AtanH5)) = N3.frac (13243971667863348559674287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13243971667863348559674287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13243971667863348559674287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082E0AtanDown ^ 2)) * q11EdgeS002G016082E0AtanH5)) = q11EdgeS002G016082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082E0AtanDown ^ 2) 4 1 q11EdgeS002G016082E0AtanH5 q11EdgeS002G016082E0AtanH4 q11EdgeS002G016082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e97ba006ba7b6922 : q11EdgeS002G016082E0AtanH3 = N3.frac (16014469768698863004698911205368368768836914526775) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G016082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082E0AtanH3_exact : hsum (-q11EdgeS002G016082E0AtanDown ^ 2) 3 3 = q11EdgeS002G016082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G016082E0AtanDown = N3.frac (77611817469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77611817469 : Int) * (77611817469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6023594210841373565961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanDown) = N3.frac (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082E0AtanDown ^ 2) = (q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanDown) := pow_two q11EdgeS002G016082E0AtanDown
  have hBridge8 : (q11EdgeS002G016082E0AtanDown ^ 2) = N3.frac (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082E0AtanDown ^ 2)) = N3.frac (-6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082E0AtanH3 = N3.frac (16014469768698863004698911205368368768836914526775) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e97ba006ba7b6922
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082E0AtanH4 = N3.frac (13243971667863348559674287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_45e4bf7813fc3625
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6023594210841373565961 : Int) * (13243971667863348559674287 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-8864034563009870791660279215820635339763349423 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082E0AtanDown ^ 2)) * q11EdgeS002G016082E0AtanH4) = N3.frac (-8864034563009870791660279215820635339763349423) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-8864034563009870791660279215820635339763349423 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16014469768698863004698911205368368768836914526775 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082E0AtanDown ^ 2)) * q11EdgeS002G016082E0AtanH4)) = N3.frac (16014469768698863004698911205368368768836914526775) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16014469768698863004698911205368368768836914526775 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16014469768698863004698911205368368768836914526775 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082E0AtanDown ^ 2)) * q11EdgeS002G016082E0AtanH4)) = q11EdgeS002G016082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082E0AtanDown ^ 2) 3 2 q11EdgeS002G016082E0AtanH4 q11EdgeS002G016082E0AtanH3 q11EdgeS002G016082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2bd05669e9f680d9 : q11EdgeS002G016082E0AtanH2 = N3.frac (135564900650993450068089145769427771873450731299345775985170701276716193877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G016082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082E0AtanH2_exact : hsum (-q11EdgeS002G016082E0AtanDown ^ 2) 2 4 = q11EdgeS002G016082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G016082E0AtanDown = N3.frac (77611817469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77611817469 : Int) * (77611817469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6023594210841373565961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanDown) = N3.frac (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082E0AtanDown ^ 2) = (q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanDown) := pow_two q11EdgeS002G016082E0AtanDown
  have hBridge8 : (q11EdgeS002G016082E0AtanDown ^ 2) = N3.frac (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082E0AtanDown ^ 2)) = N3.frac (-6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082E0AtanH2 = N3.frac (135564900650993450068089145769427771873450731299345775985170701276716193877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2bd05669e9f680d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082E0AtanH3 = N3.frac (16014469768698863004698911205368368768836914526775) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e97ba006ba7b6922
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6023594210841373565961 : Int) * (16014469768698863004698911205368368768836914526775 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-96464667388428661964952357555390769053105752015376758038595244563105775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082E0AtanDown ^ 2)) * q11EdgeS002G016082E0AtanH3) = N3.frac (-96464667388428661964952357555390769053105752015376758038595244563105775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-96464667388428661964952357555390769053105752015376758038595244563105775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135564900650993450068089145769427771873450731299345775985170701276716193877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082E0AtanDown ^ 2)) * q11EdgeS002G016082E0AtanH3)) = N3.frac (135564900650993450068089145769427771873450731299345775985170701276716193877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135564900650993450068089145769427771873450731299345775985170701276716193877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135564900650993450068089145769427771873450731299345775985170701276716193877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082E0AtanDown ^ 2)) * q11EdgeS002G016082E0AtanH3)) = q11EdgeS002G016082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082E0AtanDown ^ 2) 2 3 q11EdgeS002G016082E0AtanH3 q11EdgeS002G016082E0AtanH2 q11EdgeS002G016082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b69c7b5cb2fb4837 : q11EdgeS002G016082E0AtanH1 = N3.frac (819905244977286551420709534074412723668543099729439525272327603793877375353428938403943062699119369) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G016082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082E0AtanH1_exact : hsum (-q11EdgeS002G016082E0AtanDown ^ 2) 1 5 = q11EdgeS002G016082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G016082E0AtanDown = N3.frac (77611817469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77611817469 : Int) * (77611817469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6023594210841373565961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanDown) = N3.frac (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082E0AtanDown ^ 2) = (q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanDown) := pow_two q11EdgeS002G016082E0AtanDown
  have hBridge8 : (q11EdgeS002G016082E0AtanDown ^ 2) = N3.frac (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082E0AtanDown ^ 2)) = N3.frac (-6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082E0AtanH1 = N3.frac (819905244977286551420709534074412723668543099729439525272327603793877375353428938403943062699119369) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b69c7b5cb2fb4837
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082E0AtanH2 = N3.frac (135564900650993450068089145769427771873450731299345775985170701276716193877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2bd05669e9f680d9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6023594210841373565961 : Int) * (135564900650993450068089145769427771873450731299345775985170701276716193877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-816587950754610100457940933621613484499380459290597052427805072559073024039224451632446923820797 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082E0AtanDown ^ 2)) * q11EdgeS002G016082E0AtanH2) = N3.frac (-816587950754610100457940933621613484499380459290597052427805072559073024039224451632446923820797) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-816587950754610100457940933621613484499380459290597052427805072559073024039224451632446923820797 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819905244977286551420709534074412723668543099729439525272327603793877375353428938403943062699119369 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082E0AtanDown ^ 2)) * q11EdgeS002G016082E0AtanH2)) = N3.frac (819905244977286551420709534074412723668543099729439525272327603793877375353428938403943062699119369) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819905244977286551420709534074412723668543099729439525272327603793877375353428938403943062699119369 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819905244977286551420709534074412723668543099729439525272327603793877375353428938403943062699119369 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082E0AtanDown ^ 2)) * q11EdgeS002G016082E0AtanH2)) = q11EdgeS002G016082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082E0AtanDown ^ 2) 1 4 q11EdgeS002G016082E0AtanH2 q11EdgeS002G016082E0AtanH1 q11EdgeS002G016082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_593199c305571124 : q11EdgeS002G016082E0AtanH0 = N3.frac (992519944234431919866740441189905904695980348357415860071605012196447250794061333193501357055440458903578181423137806883557) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G016082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082E0AtanH0_exact : hsum (-q11EdgeS002G016082E0AtanDown ^ 2) 0 6 = q11EdgeS002G016082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G016082E0AtanDown = N3.frac (77611817469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77611817469 : Int) * (77611817469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6023594210841373565961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanDown) = N3.frac (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082E0AtanDown ^ 2) = (q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanDown) := pow_two q11EdgeS002G016082E0AtanDown
  have hBridge8 : (q11EdgeS002G016082E0AtanDown ^ 2) = N3.frac (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082E0AtanDown ^ 2)) = N3.frac (-6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082E0AtanH0 = N3.frac (992519944234431919866740441189905904695980348357415860071605012196447250794061333193501357055440458903578181423137806883557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_593199c305571124
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082E0AtanH1 = N3.frac (819905244977286551420709534074412723668543099729439525272327603793877375353428938403943062699119369) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b69c7b5cb2fb4837
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6023594210841373565961 : Int) * (819905244977286551420709534074412723668543099729439525272327603793877375353428938403943062699119369 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1646258829027887150788440031253666920956381881835192368198840071702083682422526738912103957412606199244539786369978066203 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082E0AtanDown ^ 2)) * q11EdgeS002G016082E0AtanH1) = N3.frac (-1646258829027887150788440031253666920956381881835192368198840071702083682422526738912103957412606199244539786369978066203) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1646258829027887150788440031253666920956381881835192368198840071702083682422526738912103957412606199244539786369978066203 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992519944234431919866740441189905904695980348357415860071605012196447250794061333193501357055440458903578181423137806883557 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082E0AtanDown ^ 2)) * q11EdgeS002G016082E0AtanH1)) = N3.frac (992519944234431919866740441189905904695980348357415860071605012196447250794061333193501357055440458903578181423137806883557) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992519944234431919866740441189905904695980348357415860071605012196447250794061333193501357055440458903578181423137806883557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992519944234431919866740441189905904695980348357415860071605012196447250794061333193501357055440458903578181423137806883557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082E0AtanDown ^ 2)) * q11EdgeS002G016082E0AtanH1)) = q11EdgeS002G016082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082E0AtanDown ^ 2) 0 5 q11EdgeS002G016082E0AtanH1 q11EdgeS002G016082E0AtanH0 q11EdgeS002G016082E0AtanH1_exact hBridge33
theorem q11EdgeS002G016082E0AtanP0_exact : (q11EdgeS002G016082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G016082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G016082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b5f292446a8c0264 : q11EdgeS002G016082E0AtanP1 = N3.frac (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G016082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082E0AtanP1_exact : (q11EdgeS002G016082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G016082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G016082E0AtanP1 = N3.frac (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b5f292446a8c0264
  have hBridge2 : q11EdgeS002G016082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082E0AtanDown = N3.frac (77611817469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77611817469 : Int) * (77611817469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6023594210841373565961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanDown) = N3.frac (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082E0AtanDown ^ 2) = (q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanDown) := pow_two q11EdgeS002G016082E0AtanDown
  have hBridge10 : (q11EdgeS002G016082E0AtanDown ^ 2) = N3.frac (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6023594210841373565961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6023594210841373565961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082E0AtanP0 * (q11EdgeS002G016082E0AtanDown ^ 2)) = N3.frac (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6023594210841373565961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6023594210841373565961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082E0AtanP0 * (q11EdgeS002G016082E0AtanDown ^ 2)) = q11EdgeS002G016082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082E0AtanDown ^ 2) 0 q11EdgeS002G016082E0AtanP0 q11EdgeS002G016082E0AtanP1 q11EdgeS002G016082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_adcdf6718f21e8e5 : q11EdgeS002G016082E0AtanP2 = N3.frac (36283687216881709981447374849117929217853521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G016082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082E0AtanP2_exact : (q11EdgeS002G016082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G016082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G016082E0AtanP2 = N3.frac (36283687216881709981447374849117929217853521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_adcdf6718f21e8e5
  have hBridge2 : q11EdgeS002G016082E0AtanP1 = N3.frac (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b5f292446a8c0264
  have hBridge3 : q11EdgeS002G016082E0AtanDown = N3.frac (77611817469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77611817469 : Int) * (77611817469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6023594210841373565961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanDown) = N3.frac (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082E0AtanDown ^ 2) = (q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanDown) := pow_two q11EdgeS002G016082E0AtanDown
  have hBridge10 : (q11EdgeS002G016082E0AtanDown ^ 2) = N3.frac (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6023594210841373565961 : Int) * (6023594210841373565961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (36283687216881709981447374849117929217853521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082E0AtanP1 * (q11EdgeS002G016082E0AtanDown ^ 2)) = N3.frac (36283687216881709981447374849117929217853521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36283687216881709981447374849117929217853521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (36283687216881709981447374849117929217853521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082E0AtanP1 * (q11EdgeS002G016082E0AtanDown ^ 2)) = q11EdgeS002G016082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082E0AtanDown ^ 2) 1 q11EdgeS002G016082E0AtanP1 q11EdgeS002G016082E0AtanP2 q11EdgeS002G016082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9390d421aacc1cd6 : q11EdgeS002G016082E0AtanP3 = N3.frac (218558208267587817799026930486656166972716914165158818589929598681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G016082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082E0AtanP3_exact : (q11EdgeS002G016082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G016082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G016082E0AtanP3 = N3.frac (218558208267587817799026930486656166972716914165158818589929598681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9390d421aacc1cd6
  have hBridge2 : q11EdgeS002G016082E0AtanP2 = N3.frac (36283687216881709981447374849117929217853521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_adcdf6718f21e8e5
  have hBridge3 : q11EdgeS002G016082E0AtanDown = N3.frac (77611817469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77611817469 : Int) * (77611817469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6023594210841373565961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanDown) = N3.frac (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082E0AtanDown ^ 2) = (q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanDown) := pow_two q11EdgeS002G016082E0AtanDown
  have hBridge10 : (q11EdgeS002G016082E0AtanDown ^ 2) = N3.frac (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36283687216881709981447374849117929217853521 : Int) * (6023594210841373565961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (218558208267587817799026930486656166972716914165158818589929598681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082E0AtanP2 * (q11EdgeS002G016082E0AtanDown ^ 2)) = N3.frac (218558208267587817799026930486656166972716914165158818589929598681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (218558208267587817799026930486656166972716914165158818589929598681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (218558208267587817799026930486656166972716914165158818589929598681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082E0AtanP2 * (q11EdgeS002G016082E0AtanDown ^ 2)) = q11EdgeS002G016082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082E0AtanDown ^ 2) 2 q11EdgeS002G016082E0AtanP2 q11EdgeS002G016082E0AtanP3 q11EdgeS002G016082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_37256880c6c5749a : q11EdgeS002G016082E0AtanP4 = N3.frac (1316505958052505209020900836470784204577080796467064307656459923423410201216174612097441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G016082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082E0AtanP4_exact : (q11EdgeS002G016082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G016082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G016082E0AtanP4 = N3.frac (1316505958052505209020900836470784204577080796467064307656459923423410201216174612097441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_37256880c6c5749a
  have hBridge2 : q11EdgeS002G016082E0AtanP3 = N3.frac (218558208267587817799026930486656166972716914165158818589929598681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9390d421aacc1cd6
  have hBridge3 : q11EdgeS002G016082E0AtanDown = N3.frac (77611817469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77611817469 : Int) * (77611817469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6023594210841373565961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanDown) = N3.frac (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082E0AtanDown ^ 2) = (q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanDown) := pow_two q11EdgeS002G016082E0AtanDown
  have hBridge10 : (q11EdgeS002G016082E0AtanDown ^ 2) = N3.frac (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (218558208267587817799026930486656166972716914165158818589929598681 : Int) * (6023594210841373565961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1316505958052505209020900836470784204577080796467064307656459923423410201216174612097441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082E0AtanP3 * (q11EdgeS002G016082E0AtanDown ^ 2)) = N3.frac (1316505958052505209020900836470784204577080796467064307656459923423410201216174612097441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1316505958052505209020900836470784204577080796467064307656459923423410201216174612097441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1316505958052505209020900836470784204577080796467064307656459923423410201216174612097441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082E0AtanP3 * (q11EdgeS002G016082E0AtanDown ^ 2)) = q11EdgeS002G016082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082E0AtanDown ^ 2) 3 q11EdgeS002G016082E0AtanP3 q11EdgeS002G016082E0AtanP4 q11EdgeS002G016082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6fae95c24d2b933a : q11EdgeS002G016082E0AtanP5 = N3.frac (7930097667463246565588677038133015571011950812700328426912218610852318347208923983643658935828269863772805801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G016082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082E0AtanP5_exact : (q11EdgeS002G016082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G016082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G016082E0AtanP5 = N3.frac (7930097667463246565588677038133015571011950812700328426912218610852318347208923983643658935828269863772805801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6fae95c24d2b933a
  have hBridge2 : q11EdgeS002G016082E0AtanP4 = N3.frac (1316505958052505209020900836470784204577080796467064307656459923423410201216174612097441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_37256880c6c5749a
  have hBridge3 : q11EdgeS002G016082E0AtanDown = N3.frac (77611817469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77611817469 : Int) * (77611817469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6023594210841373565961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanDown) = N3.frac (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082E0AtanDown ^ 2) = (q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanDown) := pow_two q11EdgeS002G016082E0AtanDown
  have hBridge10 : (q11EdgeS002G016082E0AtanDown ^ 2) = N3.frac (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1316505958052505209020900836470784204577080796467064307656459923423410201216174612097441 : Int) * (6023594210841373565961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (7930097667463246565588677038133015571011950812700328426912218610852318347208923983643658935828269863772805801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082E0AtanP4 * (q11EdgeS002G016082E0AtanDown ^ 2)) = N3.frac (7930097667463246565588677038133015571011950812700328426912218610852318347208923983643658935828269863772805801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7930097667463246565588677038133015571011950812700328426912218610852318347208923983643658935828269863772805801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (7930097667463246565588677038133015571011950812700328426912218610852318347208923983643658935828269863772805801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082E0AtanP4 * (q11EdgeS002G016082E0AtanDown ^ 2)) = q11EdgeS002G016082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082E0AtanDown ^ 2) 4 q11EdgeS002G016082E0AtanP4 q11EdgeS002G016082E0AtanP5 q11EdgeS002G016082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f67c7517c0c34689 : q11EdgeS002G016082E0AtanP6 = N3.frac (47767690401138291953174900376253513276125765645015156454075655538811258894259249029541236772669970862502855658753569515925716939761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G016082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082E0AtanP6_exact : (q11EdgeS002G016082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G016082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G016082E0AtanP6 = N3.frac (47767690401138291953174900376253513276125765645015156454075655538811258894259249029541236772669970862502855658753569515925716939761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f67c7517c0c34689
  have hBridge2 : q11EdgeS002G016082E0AtanP5 = N3.frac (7930097667463246565588677038133015571011950812700328426912218610852318347208923983643658935828269863772805801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6fae95c24d2b933a
  have hBridge3 : q11EdgeS002G016082E0AtanDown = N3.frac (77611817469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77611817469 : Int) * (77611817469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6023594210841373565961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanDown) = N3.frac (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082E0AtanDown ^ 2) = (q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanDown) := pow_two q11EdgeS002G016082E0AtanDown
  have hBridge10 : (q11EdgeS002G016082E0AtanDown ^ 2) = N3.frac (6023594210841373565961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7930097667463246565588677038133015571011950812700328426912218610852318347208923983643658935828269863772805801 : Int) * (6023594210841373565961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (47767690401138291953174900376253513276125765645015156454075655538811258894259249029541236772669970862502855658753569515925716939761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082E0AtanP5 * (q11EdgeS002G016082E0AtanDown ^ 2)) = N3.frac (47767690401138291953174900376253513276125765645015156454075655538811258894259249029541236772669970862502855658753569515925716939761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47767690401138291953174900376253513276125765645015156454075655538811258894259249029541236772669970862502855658753569515925716939761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (47767690401138291953174900376253513276125765645015156454075655538811258894259249029541236772669970862502855658753569515925716939761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082E0AtanP5 * (q11EdgeS002G016082E0AtanDown ^ 2)) = q11EdgeS002G016082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082E0AtanDown ^ 2) 5 q11EdgeS002G016082E0AtanP5 q11EdgeS002G016082E0AtanP6 q11EdgeS002G016082E0AtanP5_exact hBridge19
def q11EdgeS002G016082E0AtanSeries : QI := ⟨((1210626291893711883113193512649855292717538239097512205957000342550139253505501531835138362805361511768987207515798244929669951311550946832415236124174237933139 : Rat) / (5005 * 2 ^ 520)), ((1210626291909339089257221666981268956958887572674046671274699944326466122280161789336399608114801531057610035740221474472432597854700442067352476594972593643949 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G016082E0AtanShifted : QI := ⟨((1210626291893711883113193512649855292717538239097512205957000342550139253505501531835138362805361511768987207515798244929669951311550946832415236124174237933139 : Rat) / (5005 * 2 ^ 520)), ((1210626291909339089257221666981268956958887572674046671274699944326466122280161789336399608114801531057610035740221474472432597854700442067352476594972593643949 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G016082E0AtanPositive : QI := ⟨((491606313271920709578447046314863543851857463558935415865930118371735608736975608607037055607097110780517675767078939634940066268935174810896598304552985496322732357301812423 : Rat) / (95462799072265625 * 2 ^ 520)), ((491606313272218774882820290315370858882910250716471739374169548054836690159966569329661268909551166388138036250786361503491626988223722316678281832416389011499788336629826361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G016082E0AtanValue : QI := ⟨((1649625527601 : Rat) / 1099511627776), ((1649625527603 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_39c48a77d2d34436 : q11EdgeS002G016082E0AtanSeries.lo = N3.frac (1210626291893711883113193512649855292717538239097512205957000342550139253505501531835138362805361511768987207515798244929669951311550946832415236124174237933139) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8d7369a863bf4804 : q11EdgeS002G016082E0AtanSeries.hi = N3.frac (1210626291909339089257221666981268956958887572674046671274699944326466122280161789336399608114801531057610035740221474472432597854700442067352476594972593643949) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082E0AtanSeries_exact : atser q11EdgeS002G016082E0AtanRatio = q11EdgeS002G016082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G016082E0AtanRatio q11EdgeS002G016082E0AtanDown q11EdgeS002G016082E0AtanUp q11EdgeS002G016082E0AtanH0 q11EdgeS002G016082E0AtanP6 q11EdgeS002G016082E0AtanSeries
    q11EdgeS002G016082E0AtanDown_exact q11EdgeS002G016082E0AtanUp_exact q11EdgeS002G016082E0AtanH0_exact q11EdgeS002G016082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082E0AtanDown = N3.frac (77611817469) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G016082E0AtanUp = N3.frac (38805908735) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G016082E0AtanH0 = N3.frac (992519944234431919866740441189905904695980348357415860071605012196447250794061333193501357055440458903578181423137806883557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_593199c305571124
  have hBridge7 : q11EdgeS002G016082E0AtanP6 = N3.frac (47767690401138291953174900376253513276125765645015156454075655538811258894259249029541236772669970862502855658753569515925716939761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f67c7517c0c34689
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (77611817469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77611817469 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G016082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (77611817469 : Int) * (992519944234431919866740441189905904695980348357415860071605012196447250794061333193501357055440458903578181423137806883557 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (77031276746264789109604693925631506240549736734726793704403053476456182798915553501004818180790640209822105687583538121079597621457233 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanH0) = N3.frac (77031276746264789109604693925631506240549736734726793704403053476456182798915553501004818180790640209822105687583538121079597621457233) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (77611817469 : Int) * (47767690401138291953174900376253513276125765645015156454075655538811258894259249029541236772669970862502855658753569515925716939761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3707337268328848504896241863034047094456641118728787372452197058794738270543351607645769857208972426358120129878435789322229431691692000484909 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanP6) = N3.frac (3707337268328848504896241863034047094456641118728787372452197058794738270543351607645769857208972426358120129878435789322229431691692000484909) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3707337268328848504896241863034047094456641118728787372452197058794738270543351607645769857208972426358120129878435789322229431691692000484909 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3707337268328848504896241863034047094456641118728787372452197058794738270543351607645769857208972426358120129878435789322229431691692000484909 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanP6) / (13 : Rat)) = N3.frac (3707337268328848504896241863034047094456641118728787372452197058794738270543351607645769857208972426358120129878435789322229431691692000484909) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((77031276746264789109604693925631506240549736734726793704403053476456182798915553501004818180790640209822105687583538121079597621457233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3707337268328848504896241863034047094456641118728787372452197058794738270543351607645769857208972426358120129878435789322229431691692000484909 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1210626291893711883113193512649855292717538239097512205957000342550139253505501531835138362805361511768987207515798244929669951311550946832415236124174237933139 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanH0) - ((q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanP6) / (13 : Rat))) = N3.frac (1210626291893711883113193512649855292717538239097512205957000342550139253505501531835138362805361511768987207515798244929669951311550946832415236124174237933139) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((77031276746264789109604693925631506240549736734726793704403053476456182798915553501004818180790640209822105687583538121079597621457233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3707337268328848504896241863034047094456641118728787372452197058794738270543351607645769857208972426358120129878435789322229431691692000484909 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1210626291893714737762890125863204062823772775313774937570661763716416041697236803783606681186099399011777258424566540682169957707108724949077638727014611313069 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanH0) + ((q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanP6) / (13 : Rat))) = N3.frac (1210626291893714737762890125863204062823772775313774937570661763716416041697236803783606681186099399011777258424566540682169957707108724949077638727014611313069) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((38805908735 : Int) * 1099511627776 - (77611817469 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G016082E0AtanUp - q11EdgeS002G016082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1210626291893714737762890125863204062823772775313774937570661763716416041697236803783606681186099399011777258424566540682169957707108724949077638727014611313069 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1210626291909339089257221666981268956958887572674046671274699944326466122280161789336399608114801531057610035740221474472432597854700442067352476594972593643949 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanH0) + ((q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G016082E0AtanUp - q11EdgeS002G016082E0AtanDown)) = N3.frac (1210626291909339089257221666981268956958887572674046671274699944326466122280161789336399608114801531057610035740221474472432597854700442067352476594972593643949) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G016082E0AtanSeries.lo = N3.frac (1210626291893711883113193512649855292717538239097512205957000342550139253505501531835138362805361511768987207515798244929669951311550946832415236124174237933139) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39c48a77d2d34436
  have hBridge52 : q11EdgeS002G016082E0AtanSeries.hi = N3.frac (1210626291909339089257221666981268956958887572674046671274699944326466122280161789336399608114801531057610035740221474472432597854700442067352476594972593643949) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d7369a863bf4804
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1210626291893711883113193512649855292717538239097512205957000342550139253505501531835138362805361511768987207515798244929669951311550946832415236124174237933139 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1210626291893711883113193512649855292717538239097512205957000342550139253505501531835138362805361511768987207515798244929669951311550946832415236124174237933139 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanH0) - ((q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanP6) / (13 : Rat))) = q11EdgeS002G016082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1210626291909339089257221666981268956958887572674046671274699944326466122280161789336399608114801531057610035740221474472432597854700442067352476594972593643949 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1210626291909339089257221666981268956958887572674046671274699944326466122280161789336399608114801531057610035740221474472432597854700442067352476594972593643949 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanH0) + ((q11EdgeS002G016082E0AtanDown * q11EdgeS002G016082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G016082E0AtanUp - q11EdgeS002G016082E0AtanDown)) = q11EdgeS002G016082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ad89b641f2467d46 : q11EdgeS002G016082E0AtanShifted.lo = N3.frac (1210626291893711883113193512649855292717538239097512205957000342550139253505501531835138362805361511768987207515798244929669951311550946832415236124174237933139) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f228646d68ca6f69 : q11EdgeS002G016082E0AtanShifted.hi = N3.frac (1210626291909339089257221666981268956958887572674046671274699944326466122280161789336399608114801531057610035740221474472432597854700442067352476594972593643949) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082E0AtanShifted_exact : atanS q11EdgeS002G016082E0AtanReduced = q11EdgeS002G016082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G016082E0AtanReduced q11EdgeS002G016082E0AtanRatio q11EdgeS002G016082E0AtanIndex q11EdgeS002G016082E0AtanSeries q11EdgeS002G016082E0AtanShifted
    q11EdgeS002G016082E0AtanIndex_exact q11EdgeS002G016082E0AtanRatio_exact q11EdgeS002G016082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082E0AtanSeries.lo = N3.frac (1210626291893711883113193512649855292717538239097512205957000342550139253505501531835138362805361511768987207515798244929669951311550946832415236124174237933139) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39c48a77d2d34436
  have hBridge5 : q11EdgeS002G016082E0AtanSeries.hi = N3.frac (1210626291909339089257221666981268956958887572674046671274699944326466122280161789336399608114801531057610035740221474472432597854700442067352476594972593643949) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d7369a863bf4804
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1210626291893711883113193512649855292717538239097512205957000342550139253505501531835138362805361511768987207515798244929669951311550946832415236124174237933139 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1210626291893711883113193512649855292717538239097512205957000342550139253505501531835138362805361511768987207515798244929669951311550946832415236124174237933139 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G016082E0AtanSeries.lo) = N3.frac (1210626291893711883113193512649855292717538239097512205957000342550139253505501531835138362805361511768987207515798244929669951311550946832415236124174237933139) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1210626291909339089257221666981268956958887572674046671274699944326466122280161789336399608114801531057610035740221474472432597854700442067352476594972593643949 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1210626291909339089257221666981268956958887572674046671274699944326466122280161789336399608114801531057610035740221474472432597854700442067352476594972593643949 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G016082E0AtanSeries.hi) = N3.frac (1210626291909339089257221666981268956958887572674046671274699944326466122280161789336399608114801531057610035740221474472432597854700442067352476594972593643949) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G016082E0AtanShifted.lo = N3.frac (1210626291893711883113193512649855292717538239097512205957000342550139253505501531835138362805361511768987207515798244929669951311550946832415236124174237933139) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad89b641f2467d46
  have hBridge17 : q11EdgeS002G016082E0AtanShifted.hi = N3.frac (1210626291909339089257221666981268956958887572674046671274699944326466122280161789336399608114801531057610035740221474472432597854700442067352476594972593643949) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f228646d68ca6f69
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1210626291893711883113193512649855292717538239097512205957000342550139253505501531835138362805361511768987207515798244929669951311550946832415236124174237933139 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1210626291893711883113193512649855292717538239097512205957000342550139253505501531835138362805361511768987207515798244929669951311550946832415236124174237933139 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G016082E0AtanSeries.lo) = q11EdgeS002G016082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1210626291909339089257221666981268956958887572674046671274699944326466122280161789336399608114801531057610035740221474472432597854700442067352476594972593643949 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1210626291909339089257221666981268956958887572674046671274699944326466122280161789336399608114801531057610035740221474472432597854700442067352476594972593643949 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G016082E0AtanSeries.hi) = q11EdgeS002G016082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G016082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_568a64e88a0e5d29 : q11EdgeS002G016082E0AtanPositive.lo = N3.frac (491606313271920709578447046314863543851857463558935415865930118371735608736975608607037055607097110780517675767078939634940066268935174810896598304552985496322732357301812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_651807e4deaa75d9 : q11EdgeS002G016082E0AtanPositive.hi = N3.frac (491606313272218774882820290315370858882910250716471739374169548054836690159966569329661268909551166388138036250786361503491626988223722316678281832416389011499788336629826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G016082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082E0AtanPositive_exact : atanP q11EdgeS002G016082E0AtanMagnitude = q11EdgeS002G016082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G016082E0AtanMagnitude q11EdgeS002G016082E0AtanReduced q11EdgeS002G016082E0AtanShifted q11EdgeS002G016082E0AtanPositive
    q11EdgeS002G016082E0AtanReduced_exact q11EdgeS002G016082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082E0AtanMagnitude = N3.frac (187935481753586568241) (13265902731250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt7 : (1 : Int) * 13265902731250000000 < (187935481753586568241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174669579022336568240 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G016082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G016082E0AtanShifted.lo = N3.frac (1210626291893711883113193512649855292717538239097512205957000342550139253505501531835138362805361511768987207515798244929669951311550946832415236124174237933139) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad89b641f2467d46
  have hBridge24 : q11EdgeS002G016082E0AtanShifted.hi = N3.frac (1210626291909339089257221666981268956958887572674046671274699944326466122280161789336399608114801531057610035740221474472432597854700442067352476594972593643949) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f228646d68ca6f69
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1210626291909339089257221666981268956958887572674046671274699944326466122280161789336399608114801531057610035740221474472432597854700442067352476594972593643949 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (491606313271920709578447046314863543851857463558935415865930118371735608736975608607037055607097110780517675767078939634940066268935174810896598304552985496322732357301812423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082E0AtanShifted.hi) = N3.frac (491606313271920709578447046314863543851857463558935415865930118371735608736975608607037055607097110780517675767078939634940066268935174810896598304552985496322732357301812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1210626291893711883113193512649855292717538239097512205957000342550139253505501531835138362805361511768987207515798244929669951311550946832415236124174237933139 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (491606313272218774882820290315370858882910250716471739374169548054836690159966569329661268909551166388138036250786361503491626988223722316678281832416389011499788336629826361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082E0AtanShifted.lo) = N3.frac (491606313272218774882820290315370858882910250716471739374169548054836690159966569329661268909551166388138036250786361503491626988223722316678281832416389011499788336629826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G016082E0AtanPositive.lo = N3.frac (491606313271920709578447046314863543851857463558935415865930118371735608736975608607037055607097110780517675767078939634940066268935174810896598304552985496322732357301812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_568a64e88a0e5d29
  have hBridge46 : q11EdgeS002G016082E0AtanPositive.hi = N3.frac (491606313272218774882820290315370858882910250716471739374169548054836690159966569329661268909551166388138036250786361503491626988223722316678281832416389011499788336629826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_651807e4deaa75d9
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (491606313271920709578447046314863543851857463558935415865930118371735608736975608607037055607097110780517675767078939634940066268935174810896598304552985496322732357301812423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (491606313271920709578447046314863543851857463558935415865930118371735608736975608607037055607097110780517675767078939634940066268935174810896598304552985496322732357301812423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082E0AtanShifted.hi) = q11EdgeS002G016082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (491606313272218774882820290315370858882910250716471739374169548054836690159966569329661268909551166388138036250786361503491626988223722316678281832416389011499788336629826361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (491606313272218774882820290315370858882910250716471739374169548054836690159966569329661268909551166388138036250786361503491626988223722316678281832416389011499788336629826361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082E0AtanShifted.lo) = q11EdgeS002G016082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G016082E0AtanValue_exact : atanI q11EdgeS002G016082E0AtanArgument = q11EdgeS002G016082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G016082E0AtanArgument q11EdgeS002G016082E0AtanMagnitude q11EdgeS002G016082E0AtanPositive q11EdgeS002G016082E0AtanValue
    q11EdgeS002G016082E0AtanMagnitude_exact q11EdgeS002G016082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082E0AtanArgument = N3.frac (187935481753586568241) (13265902731250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13265902731250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13265902731249999999 rfl
  have hInt7 : (0 : Int) * 13265902731250000000 ≤ (187935481753586568241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187935481753586568241 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G016082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082E0AtanPositive.lo = N3.frac (491606313271920709578447046314863543851857463558935415865930118371735608736975608607037055607097110780517675767078939634940066268935174810896598304552985496322732357301812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_568a64e88a0e5d29
  have hBridge10 : q11EdgeS002G016082E0AtanPositive.hi = N3.frac (491606313272218774882820290315370858882910250716471739374169548054836690159966569329661268909551166388138036250786361503491626988223722316678281832416389011499788336629826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_651807e4deaa75d9
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1649625527601 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (491606313271920709578447046314863543851857463558935415865930118371735608736975608607037055607097110780517675767078939634940066268935174810896598304552985496322732357301812423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 225133894424499732616516033782560528798957347792429052285041173181226070579961811077079161806582157385093726908551227067874804186270885213987119997392418808901416527748661248 rfl
  have hInt13 : (491606313271920709578447046314863543851857463558935415865930118371735608736975608607037055607097110780517675767078939634940066268935174810896598304552985496322732357301812423 : Int) * 1099511627776 < ((1649625527601 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 102532505425904068571804254869882146337928521016481733142236292765196922440146111866736174435240848745710030172617536040147843193972242630651065614304118791098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G016082E0AtanPositive.lo) = N3.frac (1649625527601) 1099511627776 := root129_rdn_cert (1649625527601 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1649625527603 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (491606313272218774882820290315370858882910250716471739374169548054836690159966569329661268909551166388138036250786361503491626988223722316678281832416389011499788336629826361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 225193762569070333887619864718199848226502685374388545670125582173508692226483886665955122152242456535344115850848493810104425522751384376125984737541021887319828135344603135 rfl
  have hInt17 : (491606313272218774882820290315370858882910250716471739374169548054836690159966569329661268909551166388138036250786361503491626988223722316678281832416389011499788336629826361 : Int) * 1099511627776 ≤ (1649625527603 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 102472637281333467300700423934242826910383183434522239757151883772914300793624036277860214089580549595459641230320269297918221857491743468512200874155515712680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G016082E0AtanPositive.hi) = N3.frac (1649625527603) 1099511627776 := root129_rup_cert (1649625527603 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G016082E0AtanValue.lo = N3.frac (1649625527601) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G016082E0AtanValue.hi = N3.frac (1649625527603) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1649625527601 : Int) * 1099511627776 = (1649625527601 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G016082E0AtanPositive.lo) = q11EdgeS002G016082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1649625527603 : Int) * 1099511627776 = (1649625527603 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G016082E0AtanPositive.hi) = q11EdgeS002G016082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G016082E0 : EV := ⟨⟨((-25391030365 : Rat) / 549755813888), ((-12695515101 : Rat) / 274877906944)⟩, ⟨((1923684789137 : Rat) / 2199023255552), ((60115149669 : Rat) / 68719476736)⟩, ⟨((1649625527601 : Rat) / 1099511627776), ((1649625527603 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G016082E0AtU_exact : edge q11EdgeS002G016082E0U q11EdgeS002G016082Y = q11EdgeS002G016082E0 := by
  refine q11Edge082_exact q11EdgeS002G016082E0U q11EdgeS002G016082Y q11EdgeS002G016082E0LogArgument q11EdgeS002G016082E0AtanArgument q11EdgeS002G016082E0LogValue q11EdgeS002G016082E0AtanValue q11EdgeS002G016082E0
    q11EdgeS002G016082E0LogArgument_exact q11EdgeS002G016082E0AtanArgument_exact q11EdgeS002G016082E0LogValue_exact q11EdgeS002G016082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082E0U = N3.frac (187935481753586568241) (78554548910875045000) := rfl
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
  have hInt17 : 0 < (78554548910875045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78554548910875044999 rfl
  have hInt18 : (0 : Int) * 78554548910875045000 ≤ (187935481753586568241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187935481753586568241 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G016082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15710909782175009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15710909782175008 rfl
  have hInt22 : (0 : Int) * 15710909782175009 ≤ (2653180546250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2653180546250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G016082E0LogValue.lo = N3.frac (1923684789137) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G016082E0LogValue.hi = N3.frac (60115149669) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1923684789137 : Int) * (2199023255552 : Int) = (1923684789137 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082E0LogValue.lo) = N3.frac (1923684789137) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (60115149669 : Int) * (68719476736 : Int) = (60115149669 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082E0LogValue.hi) = N3.frac (60115149669) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G016082E0AtanValue.lo = N3.frac (1649625527601) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G016082E0AtanValue.hi = N3.frac (1649625527603) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1923684789137 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-275338466415 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082E0LogValue.lo) - (1 : Rat)) = N3.frac (-275338466415) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (34548655976882251470594899968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (187935481753586568241 : Int) * (-275338466415 : Int) * (34548655976882251470594899968000 : Int) = (-10349173466199348125083936825203 : Int) * 78554548910875045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082E0LogValue.lo) - (1 : Rat))) = N3.frac (-10349173466199348125083936825203) (34548655976882251470594899968000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2653180546250000 : Int) * (1649625527601 : Int) * (1079645499277570358456090624 : Int) = (273547147401772852002890625 : Int) * 15710909782175009 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G016082Y * q11EdgeS002G016082E0AtanValue.lo) = N3.frac (273547147401772852002890625) (1079645499277570358456090624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (34548655976882251470594899968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (34548655976882251470594899968000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10349173466199348125083936825203 : Int) * 1079645499277570358456090624 + (273547147401772852002890625 : Int) * 34548655976882251470594899968000) * (34548655976882251470594899968000 : Int) = (-1595664749342616860991436825203 : Int) * 34548655976882251470594899968000 * 1079645499277570358456090624 := rfl
  have hBridge57 : ((q11EdgeS002G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082E0AtanValue.lo)) = N3.frac (-1595664749342616860991436825203) (34548655976882251470594899968000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((60115149669 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-8604327067 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082E0LogValue.hi) - (1 : Rat)) = N3.frac (-8604327067) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5398227496387851792280453120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (187935481753586568241 : Int) * (-8604327067 : Int) * (5398227496387851792280453120000 : Int) = (-1617058352502069533443678879147 : Int) * 78554548910875045000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS002G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082E0LogValue.hi) - (1 : Rat))) = N3.frac (-1617058352502069533443678879147) (5398227496387851792280453120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2653180546250000 : Int) * (1649625527603 : Int) * (1079645499277570358456090624 : Int) = (273547147402104499571171875 : Int) * 15710909782175009 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G016082Y * q11EdgeS002G016082E0AtanValue.hi) = N3.frac (273547147402104499571171875) (1079645499277570358456090624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5398227496387851792280453120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079645499277570358456090624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5398227496387851792280453120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1617058352502069533443678879147 : Int) * 1079645499277570358456090624 + (273547147402104499571171875 : Int) * 5398227496387851792280453120000) * (5398227496387851792280453120000 : Int) = (-249322615491547035587819504147 : Int) * 5398227496387851792280453120000 * 1079645499277570358456090624 := rfl
  have hBridge77 : ((q11EdgeS002G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082E0AtanValue.hi)) = N3.frac (-249322615491547035587819504147) (5398227496387851792280453120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (34548655976882251470594899968000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-50782060730 : Int) * 34548655976882251470594899968000 ≤ (-1595664749342616860991436825203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23428279482683798527230945001472 rfl
  have hInt80 : (-1595664749342616860991436825203 : Int) * 1099511627776 < ((-50782060730 : Int)+1) * 34548655976882251470594899968000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11120376494198452943363954966527 rfl
  have hBridge81 : (rdn ((q11EdgeS002G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082E0AtanValue.lo))) = N3.frac (-50782060730) 1099511627776 := root129_rdn_cert (-50782060730 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5398227496387851792280453120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-50782060404 : Int)-1) * 5398227496387851792280453120000 < (-249322615491547035587819504147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1019173556142659037461561212927 rfl
  have hInt84 : (-249322615491547035587819504147 : Int) * 1099511627776 ≤ (-50782060404 : Int) * 5398227496387851792280453120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4379053940245192754818891907072 rfl
  have hBridge85 : (rup ((q11EdgeS002G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082E0AtanValue.hi))) = N3.frac (-50782060404) 1099511627776 := root129_rup_cert (-50782060404 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G016082E0.g.lo = N3.frac (-25391030365) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-50782060730 : Int) * 549755813888 = (-25391030365 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082E0AtanValue.lo))) = q11EdgeS002G016082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G016082E0.g.hi = N3.frac (-12695515101) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-50782060404 : Int) * 274877906944 = (-12695515101 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G016082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082E0AtanValue.hi))) = q11EdgeS002G016082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G016082E0.l.lo = N3.frac (1923684789137) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1923684789137 : Int) * 2199023255552 = (1923684789137 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082E0LogValue.lo) = q11EdgeS002G016082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G016082E0.l.hi = N3.frac (60115149669) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (60115149669 : Int) * 68719476736 = (60115149669 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082E0LogValue.hi) = q11EdgeS002G016082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G016082E0.a.lo = N3.frac (1649625527601) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1649625527601 : Int) * 1099511627776 = (1649625527601 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G016082E0AtanValue.lo = q11EdgeS002G016082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G016082E0.a.hi = N3.frac (1649625527603) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1649625527603 : Int) * 1099511627776 = (1649625527603 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G016082E0AtanValue.hi = q11EdgeS002G016082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G016082E0_exact : edge (q11EdgeS002G016082X) q11EdgeS002G016082Y = q11EdgeS002G016082E0 := by
  rw [q11EdgeS002G016082E0U_exact]
  exact q11EdgeS002G016082E0AtU_exact

end Li2Lean.P0.Q11Data
end
