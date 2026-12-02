/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G020.Coordinates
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
def q11EdgeS000G020082P06U : Rat := ((7030577990408149183449 : Rat) / 5001236315068554005000)
def q11EdgeS000G020082P06LogArgument : Rat := ((49461443678466509719855109130970085455535601 : Rat) / 25012364679160488783694082801601540025000000)
def q11EdgeS000G020082P06AtanArgument : Rat := ((2343525996802716394483 : Rat) / 60015552850000000000)
theorem q11EdgeS000G020082P06U_exact : q11EdgeS000G020082X - pinnedEdge 6 = q11EdgeS000G020082P06U := by
  have hBridge1 : q11EdgeS000G020082X = N3.frac (12031814305476703188449) (5001236315068554005000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031814305476703188449 : Int) * 32 - (32 : Int) * 5001236315068554005000) * (5001236315068554005000 : Int) = (7030577990408149183449 : Int) * 5001236315068554005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G020082X - pinnedEdge 6) = N3.frac (7030577990408149183449) (5001236315068554005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G020082P06U = N3.frac (7030577990408149183449) (5001236315068554005000) := rfl
  have hInt9 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7030577990408149183449 : Int) * 5001236315068554005000 = (7030577990408149183449 : Int) * 5001236315068554005000 := rfl
  have hBridge12 : (q11EdgeS000G020082X - pinnedEdge 6) = q11EdgeS000G020082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G020082P06LogArgument_exact : q11EdgeS000G020082P06U ^ 2 + q11EdgeS000G020082Y ^ 2 = q11EdgeS000G020082P06LogArgument := by
  have hBridge1 : q11EdgeS000G020082P06U = N3.frac (7030577990408149183449) (5001236315068554005000) := rfl
  have hInt2 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7030577990408149183449 : Int) * (7030577990408149183449 : Int) * (25012364679160488783694082801601540025000000 : Int) = (49429026879211489431752609130970085455535601 : Int) * 5001236315068554005000 * 5001236315068554005000 := rfl
  have hBridge6 : (q11EdgeS000G020082P06U * q11EdgeS000G020082P06U) = N3.frac (49429026879211489431752609130970085455535601) (25012364679160488783694082801601540025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P06U ^ 2) = (q11EdgeS000G020082P06U * q11EdgeS000G020082P06U) := pow_two q11EdgeS000G020082P06U
  have hBridge8 : (q11EdgeS000G020082P06U ^ 2) = N3.frac (49429026879211489431752609130970085455535601) (25012364679160488783694082801601540025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
  have hInt10 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000494587166419551347763312064061601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36009331710000000 : Int) * (36009331710000000 : Int) * (1000494587166419551347763312064061601 : Int) = (1296671970200811524100000000000000 : Int) * 1000247263013710801 * 1000247263013710801 := rfl
  have hBridge14 : (q11EdgeS000G020082Y * q11EdgeS000G020082Y) = N3.frac (1296671970200811524100000000000000) (1000494587166419551347763312064061601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G020082Y ^ 2) = (q11EdgeS000G020082Y * q11EdgeS000G020082Y) := pow_two q11EdgeS000G020082Y
  have hBridge16 : (q11EdgeS000G020082Y ^ 2) = N3.frac (1296671970200811524100000000000000) (1000494587166419551347763312064061601) := hBridge15.trans hBridge14
  have hInt17 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000494587166419551347763312064061601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((49429026879211489431752609130970085455535601 : Int) * 1000494587166419551347763312064061601 + (1296671970200811524100000000000000 : Int) * 25012364679160488783694082801601540025000000) * (25012364679160488783694082801601540025000000 : Int) = (49461443678466509719855109130970085455535601 : Int) * 25012364679160488783694082801601540025000000 * 1000494587166419551347763312064061601 := rfl
  have hBridge21 : ((q11EdgeS000G020082P06U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = N3.frac (49461443678466509719855109130970085455535601) (25012364679160488783694082801601540025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G020082P06LogArgument = N3.frac (49461443678466509719855109130970085455535601) (25012364679160488783694082801601540025000000) := rfl
  have hInt23 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49461443678466509719855109130970085455535601 : Int) * 25012364679160488783694082801601540025000000 = (49461443678466509719855109130970085455535601 : Int) * 25012364679160488783694082801601540025000000 := rfl
  have hBridge26 : ((q11EdgeS000G020082P06U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = q11EdgeS000G020082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G020082P06AtanArgument_exact : q11EdgeS000G020082P06U / q11EdgeS000G020082Y = q11EdgeS000G020082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G020082P06U = N3.frac (7030577990408149183449) (5001236315068554005000) := rfl
  have hBridge2 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60015552850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36009331710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7030577990408149183449 : Int) * 1000247263013710801 * (60015552850000000000 : Int) = (2343525996802716394483 : Int) * 5001236315068554005000 * (36009331710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G020082P06U / q11EdgeS000G020082Y) = N3.frac (2343525996802716394483) (60015552850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G020082P06AtanArgument = N3.frac (2343525996802716394483) (60015552850000000000) := rfl
  have hInt10 : (60015552850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (60015552850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2343525996802716394483 : Int) * 60015552850000000000 = (2343525996802716394483 : Int) * 60015552850000000000 := rfl
  have hBridge13 : (q11EdgeS000G020082P06U / q11EdgeS000G020082Y) = q11EdgeS000G020082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G020082P06LogK : Int := 1
def q11EdgeS000G020082P06LogDown : Rat := ((271782741999 : Rat) / 274877906944)
def q11EdgeS000G020082P06LogUp : Rat := ((1087130967997 : Rat) / 1099511627776)
def q11EdgeS000G020082P06LogY : Rat := ((-3095164945 : Rat) / 546660648943)
theorem q11EdgeS000G020082P06LogK_exact : logRed q11EdgeS000G020082P06LogArgument = q11EdgeS000G020082P06LogK := by
  have hBridge1 : q11EdgeS000G020082P06LogArgument = N3.frac (49461443678466509719855109130970085455535601) (25012364679160488783694082801601540025000000) := rfl
  have hInt2 : (25012364679160488783694082801601540025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3749854440114906597618517996810913045824401 : Int) * 49461443678466509719855109130970085455535601 + (-7415261074724431649169534232829906381878562 : Int) * 25012364679160488783694082801601540025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G020082P06LogArgument.num = (49461443678466509719855109130970085455535601 : Int) ∧ q11EdgeS000G020082P06LogArgument.den = (25012364679160488783694082801601540025000000 : Nat) := N3.canonical hInt2 (3749854440114906597618517996810913045824401) (-7415261074724431649169534232829906381878562) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49461443678466509719855109130970085455535601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49461443678466509719855109130970085455535601 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49461443678466509719855109130970085455535601 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25012364679160488783694082801601540025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25012364679160488783694082801601540025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25012364679160488783694082801601540025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50024729358320977567388165603203080050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49461443678466509719855109130970085455535601 : Int) * 1 * (50024729358320977567388165603203080050000000 : Int) = (49461443678466509719855109130970085455535601 : Int) * 25012364679160488783694082801601540025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G020082P06LogArgument / pow2z (1 : Int)) = N3.frac (49461443678466509719855109130970085455535601) (50024729358320977567388165603203080050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50024729358320977567388165603203080050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50024729358320977567388165603203080049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49461443678466509719855109130970085455535601 : Int) * 3 ≤ (4 : Int) * 50024729358320977567388165603203080050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51714586397884381109987335019902063833393197 rfl
  have hBridge42 : (q11EdgeS000G020082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50024729358320977567388165603203080050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50024729358320977567388165603203080049999999 rfl
  have hInt45 : (2 : Int) * 50024729358320977567388165603203080050000000 ≤ (49461443678466509719855109130970085455535601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48334872318757574024788996186504096266606803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G020082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G020082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G020082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49461443678466509719855109130970085455535601 : Int) - (Nat.log2 25012364679160488783694082801601540025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G020082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G020082P06LogDown_exact : rdn (q11EdgeS000G020082P06LogArgument / pow2z q11EdgeS000G020082P06LogK) = q11EdgeS000G020082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G020082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G020082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G020082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P06LogArgument = N3.frac (49461443678466509719855109130970085455535601) (25012364679160488783694082801601540025000000) := rfl
  have hInt10 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50024729358320977567388165603203080050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49461443678466509719855109130970085455535601 : Int) * 1 * (50024729358320977567388165603203080050000000 : Int) = (49461443678466509719855109130970085455535601 : Int) * 25012364679160488783694082801601540025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P06LogArgument / pow2z q11EdgeS000G020082P06LogK) = N3.frac (49461443678466509719855109130970085455535601) (50024729358320977567388165603203080050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50024729358320977567388165603203080050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1087130967996 : Int) * 50024729358320977567388165603203080050000000 ≤ (49461443678466509719855109130970085455535601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12252981471518993778123780252595045628453376 rfl
  have hInt18 : (49461443678466509719855109130970085455535601 : Int) * 1099511627776 < ((1087130967996 : Int)+1) * 50024729358320977567388165603203080050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37771747886801983789264385350608034421546623 rfl
  have hBridge19 : (rdn (q11EdgeS000G020082P06LogArgument / pow2z q11EdgeS000G020082P06LogK)) = N3.frac (1087130967996) 1099511627776 := root129_rdn_cert (1087130967996 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G020082P06LogDown = N3.frac (271782741999) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087130967996 : Int) * 274877906944 = (271782741999 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G020082P06LogArgument / pow2z q11EdgeS000G020082P06LogK)) = q11EdgeS000G020082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G020082P06LogUp_exact : rup (q11EdgeS000G020082P06LogArgument / pow2z q11EdgeS000G020082P06LogK) = q11EdgeS000G020082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G020082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G020082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G020082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P06LogArgument = N3.frac (49461443678466509719855109130970085455535601) (25012364679160488783694082801601540025000000) := rfl
  have hInt10 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50024729358320977567388165603203080050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49461443678466509719855109130970085455535601 : Int) * 1 * (50024729358320977567388165603203080050000000 : Int) = (49461443678466509719855109130970085455535601 : Int) * 25012364679160488783694082801601540025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P06LogArgument / pow2z q11EdgeS000G020082P06LogK) = N3.frac (49461443678466509719855109130970085455535601) (50024729358320977567388165603203080050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50024729358320977567388165603203080050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1087130967997 : Int)-1) * 50024729358320977567388165603203080050000000 < (49461443678466509719855109130970085455535601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12252981471518993778123780252595045628453375 rfl
  have hInt18 : (49461443678466509719855109130970085455535601 : Int) * 1099511627776 ≤ (1087130967997 : Int) * 50024729358320977567388165603203080050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37771747886801983789264385350608034421546624 rfl
  have hBridge19 : (rup (q11EdgeS000G020082P06LogArgument / pow2z q11EdgeS000G020082P06LogK)) = N3.frac (1087130967997) 1099511627776 := root129_rup_cert (1087130967997 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G020082P06LogUp = N3.frac (1087130967997) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087130967997 : Int) * 1099511627776 = (1087130967997 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G020082P06LogArgument / pow2z q11EdgeS000G020082P06LogK)) = q11EdgeS000G020082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G020082P06LogY_exact : logCoordinate q11EdgeS000G020082P06LogDown = q11EdgeS000G020082P06LogY := by
  have hBridge1 : q11EdgeS000G020082P06LogDown = N3.frac (271782741999) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((271782741999 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-3095164945 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G020082P06LogDown - (1 : Rat)) = N3.frac (-3095164945) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((271782741999 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (546660648943 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G020082P06LogDown + (1 : Rat)) = N3.frac (546660648943) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-3095164945 : Int) * 274877906944 * (546660648943 : Int) = (-3095164945 : Int) * 274877906944 * (546660648943 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G020082P06LogDown - (1 : Rat)) / (q11EdgeS000G020082P06LogDown + (1 : Rat))) = N3.frac (-3095164945) (546660648943) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G020082P06LogDown = ((q11EdgeS000G020082P06LogDown - (1 : Rat)) / (q11EdgeS000G020082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G020082P06LogDown = N3.frac (-3095164945) (546660648943) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G020082P06LogY = N3.frac (-3095164945) (546660648943) := rfl
  have hInt23 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-3095164945 : Int) * 546660648943 = (-3095164945 : Int) * 546660648943 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G020082P06LogDown = q11EdgeS000G020082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G020082P06LogH0 : Rat := ((1651642316123058127474447834288832337379984595456554655219624371196233040174319705027365472973563522175717549082342958332 : Rat) / 1651624666703379009281768509662304174845006323539030419310120256960885944438374595692650608325507300614618243212969145557)
def q11EdgeS000G020082P06LogH1 : Rat := ((1842310528717780201560111293323920205281051763414545297472342168367453648961292748124013872107591 : Rat) / 5526825277430360031694261318942938871639468805252735556893700157741225825558197966739481921808693)
def q11EdgeS000G020082P06LogH2 : Rat := ((18494817695845129311896812404665192138590255870971643190870991905009134432 : Rat) / 92471970972110098851608236579029032089929182861500937637458313024960247785)
def q11EdgeS000G020082P06LogH3 : Rat := ((8841323339880527972676444781796958402895011034799 : Rat) / 61887720246097605804512522931158401206850304904693)
def q11EdgeS000G020082P06LogH4 : Rat := ((3287302736544931568866964 : Rat) / 29584948645175406814707651)
def q11EdgeS000G020082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082P06LogP1 : Rat := ((9580046036756853025 : Rat) / 298837865102781887017249)
def q11EdgeS000G020082P06LogP2 : Rat := ((91777282066380686940544544301451650625 : Rat) / 89304069619188464364375934965596538538023528001)
def q11EdgeS000G020082P06LogP3 : Rat := ((879230587324346102349939203029077408117488366166774390625 : Rat) / 26687437509988484517058654135361914023067585241414412016582485721489249)
def q11EdgeS000G020082P06LogP4 : Rat := ((8423069503492002053798543350530223310751745043865004141148977664537062890625 : Rat) / 7975216850548860074594893678128338920114673600653298061895671223291812158092637758642831056001)
def q11EdgeS000G020082P06LogP5 : Rat := ((80693393614256068066699763785544864601804486154229552302015834036466957841477044085884775390625 : Rat) / 2383296777349753260146852106294811219112563237430058325122828653623212041036615578200073027886734921521815646771961249)
def q11EdgeS000G020082P06LogP6 : Rat := ((773046425686714597025798643896733052216548868075934852969380718874465556502619249934847057318167634868340087890625 : Rat) / 712219320849540362637210855090695695876823919941725630373545006068200112632781378240261936214597477220897235965754456016570818954266422584001)
theorem q11EdgeS000G020082P06LogH6_exact : hsum (q11EdgeS000G020082P06LogY ^ 2) 6 0 = q11EdgeS000G020082P06LogH6 := by
  have hBridge1 : q11EdgeS000G020082P06LogY = N3.frac (-3095164945) (546660648943) := rfl
  have hInt2 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3095164945 : Int) * (-3095164945 : Int) * (298837865102781887017249 : Int) = (9580046036756853025 : Int) * 546660648943 * 546660648943 := rfl
  have hBridge6 : (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogY) = N3.frac (9580046036756853025) (298837865102781887017249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P06LogY ^ 2) = (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogY) := pow_two q11EdgeS000G020082P06LogY
  have hBridge8 : (q11EdgeS000G020082P06LogY ^ 2) = N3.frac (9580046036756853025) (298837865102781887017249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G020082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G020082P06LogH5_exact : hsum (q11EdgeS000G020082P06LogY ^ 2) 5 1 = q11EdgeS000G020082P06LogH5 := by
  have hBridge1 : q11EdgeS000G020082P06LogY = N3.frac (-3095164945) (546660648943) := rfl
  have hInt2 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3095164945 : Int) * (-3095164945 : Int) * (298837865102781887017249 : Int) = (9580046036756853025 : Int) * 546660648943 * 546660648943 := rfl
  have hBridge6 : (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogY) = N3.frac (9580046036756853025) (298837865102781887017249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P06LogY ^ 2) = (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogY) := pow_two q11EdgeS000G020082P06LogY
  have hBridge8 : (q11EdgeS000G020082P06LogY ^ 2) = N3.frac (9580046036756853025) (298837865102781887017249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9580046036756853025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 298837865102781887017249 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G020082P06LogY ^ 2) * q11EdgeS000G020082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082P06LogY ^ 2) * q11EdgeS000G020082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082P06LogY ^ 2) * q11EdgeS000G020082P06LogH6)) = q11EdgeS000G020082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P06LogY ^ 2) 5 0 q11EdgeS000G020082P06LogH6 q11EdgeS000G020082P06LogH5 q11EdgeS000G020082P06LogH6_exact hBridge32
theorem q11EdgeS000G020082P06LogH4_exact : hsum (q11EdgeS000G020082P06LogY ^ 2) 4 2 = q11EdgeS000G020082P06LogH4 := by
  have hBridge1 : q11EdgeS000G020082P06LogY = N3.frac (-3095164945) (546660648943) := rfl
  have hInt2 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3095164945 : Int) * (-3095164945 : Int) * (298837865102781887017249 : Int) = (9580046036756853025 : Int) * 546660648943 * 546660648943 := rfl
  have hBridge6 : (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogY) = N3.frac (9580046036756853025) (298837865102781887017249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P06LogY ^ 2) = (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogY) := pow_two q11EdgeS000G020082P06LogY
  have hBridge8 : (q11EdgeS000G020082P06LogY ^ 2) = N3.frac (9580046036756853025) (298837865102781887017249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P06LogH4 = N3.frac (3287302736544931568866964) (29584948645175406814707651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3287216516130600757189739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9580046036756853025 : Int) * (1 : Int) * (3287216516130600757189739 : Int) = (9580046036756853025 : Int) * 298837865102781887017249 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G020082P06LogY ^ 2) * q11EdgeS000G020082P06LogH5) = N3.frac (9580046036756853025) (3287216516130600757189739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3287216516130600757189739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29584948645175406814707651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3287216516130600757189739 + (9580046036756853025 : Int) * 9) * (29584948645175406814707651 : Int) = (3287302736544931568866964 : Int) * 9 * 3287216516130600757189739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082P06LogY ^ 2) * q11EdgeS000G020082P06LogH5)) = N3.frac (3287302736544931568866964) (29584948645175406814707651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29584948645175406814707651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29584948645175406814707651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3287302736544931568866964 : Int) * 29584948645175406814707651 = (3287302736544931568866964 : Int) * 29584948645175406814707651 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082P06LogY ^ 2) * q11EdgeS000G020082P06LogH5)) = q11EdgeS000G020082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P06LogY ^ 2) 4 1 q11EdgeS000G020082P06LogH5 q11EdgeS000G020082P06LogH4 q11EdgeS000G020082P06LogH5_exact hBridge32
theorem q11EdgeS000G020082P06LogH3_exact : hsum (q11EdgeS000G020082P06LogY ^ 2) 3 3 = q11EdgeS000G020082P06LogH3 := by
  have hBridge1 : q11EdgeS000G020082P06LogY = N3.frac (-3095164945) (546660648943) := rfl
  have hInt2 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3095164945 : Int) * (-3095164945 : Int) * (298837865102781887017249 : Int) = (9580046036756853025 : Int) * 546660648943 * 546660648943 := rfl
  have hBridge6 : (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogY) = N3.frac (9580046036756853025) (298837865102781887017249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P06LogY ^ 2) = (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogY) := pow_two q11EdgeS000G020082P06LogY
  have hBridge8 : (q11EdgeS000G020082P06LogY ^ 2) = N3.frac (9580046036756853025) (298837865102781887017249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P06LogH3 = N3.frac (8841323339880527972676444781796958402895011034799) (61887720246097605804512522931158401206850304904693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P06LogH4 = N3.frac (3287302736544931568866964) (29584948645175406814707651) := rfl
  have hInt19 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29584948645175406814707651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8841102892299657972073217561594057315264329272099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9580046036756853025 : Int) * (3287302736544931568866964 : Int) * (8841102892299657972073217561594057315264329272099 : Int) = (31492511552857229032460028985869661525966100 : Int) * 298837865102781887017249 * 29584948645175406814707651 := rfl
  have hBridge23 : ((q11EdgeS000G020082P06LogY ^ 2) * q11EdgeS000G020082P06LogH4) = N3.frac (31492511552857229032460028985869661525966100) (8841102892299657972073217561594057315264329272099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8841102892299657972073217561594057315264329272099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61887720246097605804512522931158401206850304904693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8841102892299657972073217561594057315264329272099 + (31492511552857229032460028985869661525966100 : Int) * 7) * (61887720246097605804512522931158401206850304904693 : Int) = (8841323339880527972676444781796958402895011034799 : Int) * 7 * 8841102892299657972073217561594057315264329272099 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082P06LogY ^ 2) * q11EdgeS000G020082P06LogH4)) = N3.frac (8841323339880527972676444781796958402895011034799) (61887720246097605804512522931158401206850304904693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61887720246097605804512522931158401206850304904693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61887720246097605804512522931158401206850304904693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8841323339880527972676444781796958402895011034799 : Int) * 61887720246097605804512522931158401206850304904693 = (8841323339880527972676444781796958402895011034799 : Int) * 61887720246097605804512522931158401206850304904693 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082P06LogY ^ 2) * q11EdgeS000G020082P06LogH4)) = q11EdgeS000G020082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P06LogY ^ 2) 3 2 q11EdgeS000G020082P06LogH4 q11EdgeS000G020082P06LogH3 q11EdgeS000G020082P06LogH4_exact hBridge32
theorem q11EdgeS000G020082P06LogH2_exact : hsum (q11EdgeS000G020082P06LogY ^ 2) 2 4 = q11EdgeS000G020082P06LogH2 := by
  have hBridge1 : q11EdgeS000G020082P06LogY = N3.frac (-3095164945) (546660648943) := rfl
  have hInt2 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3095164945 : Int) * (-3095164945 : Int) * (298837865102781887017249 : Int) = (9580046036756853025 : Int) * 546660648943 * 546660648943 := rfl
  have hBridge6 : (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogY) = N3.frac (9580046036756853025) (298837865102781887017249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P06LogY ^ 2) = (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogY) := pow_two q11EdgeS000G020082P06LogY
  have hBridge8 : (q11EdgeS000G020082P06LogY ^ 2) = N3.frac (9580046036756853025) (298837865102781887017249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P06LogH2 = N3.frac (18494817695845129311896812404665192138590255870971643190870991905009134432) (92471970972110098851608236579029032089929182861500937637458313024960247785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P06LogH3 = N3.frac (8841323339880527972676444781796958402895011034799) (61887720246097605804512522931158401206850304904693) := rfl
  have hInt19 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61887720246097605804512522931158401206850304904693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18494394194422019770321647315805806417985836572300187527491662604992049557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9580046036756853025 : Int) * (8841323339880527972676444781796958402895011034799 : Int) * (18494394194422019770321647315805806417985836572300187527491662604992049557 : Int) = (84700284621908315033017771877144120883859734291132675865860003416975 : Int) * 298837865102781887017249 * 61887720246097605804512522931158401206850304904693 := rfl
  have hBridge23 : ((q11EdgeS000G020082P06LogY ^ 2) * q11EdgeS000G020082P06LogH3) = N3.frac (84700284621908315033017771877144120883859734291132675865860003416975) (18494394194422019770321647315805806417985836572300187527491662604992049557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18494394194422019770321647315805806417985836572300187527491662604992049557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (92471970972110098851608236579029032089929182861500937637458313024960247785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18494394194422019770321647315805806417985836572300187527491662604992049557 + (84700284621908315033017771877144120883859734291132675865860003416975 : Int) * 5) * (92471970972110098851608236579029032089929182861500937637458313024960247785 : Int) = (18494817695845129311896812404665192138590255870971643190870991905009134432 : Int) * 5 * 18494394194422019770321647315805806417985836572300187527491662604992049557 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082P06LogY ^ 2) * q11EdgeS000G020082P06LogH3)) = N3.frac (18494817695845129311896812404665192138590255870971643190870991905009134432) (92471970972110098851608236579029032089929182861500937637458313024960247785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (92471970972110098851608236579029032089929182861500937637458313024960247785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92471970972110098851608236579029032089929182861500937637458313024960247785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18494817695845129311896812404665192138590255870971643190870991905009134432 : Int) * 92471970972110098851608236579029032089929182861500937637458313024960247785 = (18494817695845129311896812404665192138590255870971643190870991905009134432 : Int) * 92471970972110098851608236579029032089929182861500937637458313024960247785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082P06LogY ^ 2) * q11EdgeS000G020082P06LogH3)) = q11EdgeS000G020082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P06LogY ^ 2) 2 3 q11EdgeS000G020082P06LogH3 q11EdgeS000G020082P06LogH2 q11EdgeS000G020082P06LogH3_exact hBridge32
theorem q11EdgeS000G020082P06LogH1_exact : hsum (q11EdgeS000G020082P06LogY ^ 2) 1 5 = q11EdgeS000G020082P06LogH1 := by
  have hBridge1 : q11EdgeS000G020082P06LogY = N3.frac (-3095164945) (546660648943) := rfl
  have hInt2 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3095164945 : Int) * (-3095164945 : Int) * (298837865102781887017249 : Int) = (9580046036756853025 : Int) * 546660648943 * 546660648943 := rfl
  have hBridge6 : (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogY) = N3.frac (9580046036756853025) (298837865102781887017249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P06LogY ^ 2) = (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogY) := pow_two q11EdgeS000G020082P06LogY
  have hBridge8 : (q11EdgeS000G020082P06LogY ^ 2) = N3.frac (9580046036756853025) (298837865102781887017249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P06LogH1 = N3.frac (1842310528717780201560111293323920205281051763414545297472342168367453648961292748124013872107591) (5526825277430360031694261318942938871639468805252735556893700157741225825558197966739481921808693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P06LogH2 = N3.frac (18494817695845129311896812404665192138590255870971643190870991905009134432) (92471970972110098851608236579029032089929182861500937637458313024960247785) := rfl
  have hInt19 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92471970972110098851608236579029032089929182861500937637458313024960247785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5526825277430360031694261318942938871639468805252735556893700157741225825558197966739481921808693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9580046036756853025 : Int) * (18494817695845129311896812404665192138590255870971643190870991905009134432 : Int) * (5526825277430360031694261318942938871639468805252735556893700157741225825558197966739481921808693 : Int) = (35436240993524328690853676273914734562161663633445174442115787045040441893425877519898171360 : Int) * 298837865102781887017249 * 92471970972110098851608236579029032089929182861500937637458313024960247785 := rfl
  have hBridge23 : ((q11EdgeS000G020082P06LogY ^ 2) * q11EdgeS000G020082P06LogH2) = N3.frac (35436240993524328690853676273914734562161663633445174442115787045040441893425877519898171360) (5526825277430360031694261318942938871639468805252735556893700157741225825558197966739481921808693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5526825277430360031694261318942938871639468805252735556893700157741225825558197966739481921808693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5526825277430360031694261318942938871639468805252735556893700157741225825558197966739481921808693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5526825277430360031694261318942938871639468805252735556893700157741225825558197966739481921808693 + (35436240993524328690853676273914734562161663633445174442115787045040441893425877519898171360 : Int) * 3) * (5526825277430360031694261318942938871639468805252735556893700157741225825558197966739481921808693 : Int) = (1842310528717780201560111293323920205281051763414545297472342168367453648961292748124013872107591 : Int) * 3 * 5526825277430360031694261318942938871639468805252735556893700157741225825558197966739481921808693 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082P06LogY ^ 2) * q11EdgeS000G020082P06LogH2)) = N3.frac (1842310528717780201560111293323920205281051763414545297472342168367453648961292748124013872107591) (5526825277430360031694261318942938871639468805252735556893700157741225825558197966739481921808693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5526825277430360031694261318942938871639468805252735556893700157741225825558197966739481921808693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5526825277430360031694261318942938871639468805252735556893700157741225825558197966739481921808693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1842310528717780201560111293323920205281051763414545297472342168367453648961292748124013872107591 : Int) * 5526825277430360031694261318942938871639468805252735556893700157741225825558197966739481921808693 = (1842310528717780201560111293323920205281051763414545297472342168367453648961292748124013872107591 : Int) * 5526825277430360031694261318942938871639468805252735556893700157741225825558197966739481921808693 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082P06LogY ^ 2) * q11EdgeS000G020082P06LogH2)) = q11EdgeS000G020082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P06LogY ^ 2) 1 4 q11EdgeS000G020082P06LogH2 q11EdgeS000G020082P06LogH1 q11EdgeS000G020082P06LogH2_exact hBridge32
theorem q11EdgeS000G020082P06LogH0_exact : hsum (q11EdgeS000G020082P06LogY ^ 2) 0 6 = q11EdgeS000G020082P06LogH0 := by
  have hBridge1 : q11EdgeS000G020082P06LogY = N3.frac (-3095164945) (546660648943) := rfl
  have hInt2 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3095164945 : Int) * (-3095164945 : Int) * (298837865102781887017249 : Int) = (9580046036756853025 : Int) * 546660648943 * 546660648943 := rfl
  have hBridge6 : (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogY) = N3.frac (9580046036756853025) (298837865102781887017249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P06LogY ^ 2) = (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogY) := pow_two q11EdgeS000G020082P06LogY
  have hBridge8 : (q11EdgeS000G020082P06LogY ^ 2) = N3.frac (9580046036756853025) (298837865102781887017249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082P06LogH0 = N3.frac (1651642316123058127474447834288832337379984595456554655219624371196233040174319705027365472973563522175717549082342958332) (1651624666703379009281768509662304174845006323539030419310120256960885944438374595692650608325507300614618243212969145557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082P06LogH1 = N3.frac (1842310528717780201560111293323920205281051763414545297472342168367453648961292748124013872107591) (5526825277430360031694261318942938871639468805252735556893700157741225825558197966739481921808693) := rfl
  have hInt19 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5526825277430360031694261318942938871639468805252735556893700157741225825558197966739481921808693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1651624666703379009281768509662304174845006323539030419310120256960885944438374595692650608325507300614618243212969145557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9580046036756853025 : Int) * (1842310528717780201560111293323920205281051763414545297472342168367453648961292748124013872107591 : Int) * (1651624666703379009281768509662304174845006323539030419310120256960885944438374595692650608325507300614618243212969145557 : Int) = (17649419679118192679324626528162534978271917524235909504114235347095735945109334714864648056221561099305869373812775 : Int) * 298837865102781887017249 * 5526825277430360031694261318942938871639468805252735556893700157741225825558197966739481921808693 := rfl
  have hBridge23 : ((q11EdgeS000G020082P06LogY ^ 2) * q11EdgeS000G020082P06LogH1) = N3.frac (17649419679118192679324626528162534978271917524235909504114235347095735945109334714864648056221561099305869373812775) (1651624666703379009281768509662304174845006323539030419310120256960885944438374595692650608325507300614618243212969145557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1651624666703379009281768509662304174845006323539030419310120256960885944438374595692650608325507300614618243212969145557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1651624666703379009281768509662304174845006323539030419310120256960885944438374595692650608325507300614618243212969145557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1651624666703379009281768509662304174845006323539030419310120256960885944438374595692650608325507300614618243212969145557 + (17649419679118192679324626528162534978271917524235909504114235347095735945109334714864648056221561099305869373812775 : Int) * 1) * (1651624666703379009281768509662304174845006323539030419310120256960885944438374595692650608325507300614618243212969145557 : Int) = (1651642316123058127474447834288832337379984595456554655219624371196233040174319705027365472973563522175717549082342958332 : Int) * 1 * 1651624666703379009281768509662304174845006323539030419310120256960885944438374595692650608325507300614618243212969145557 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082P06LogY ^ 2) * q11EdgeS000G020082P06LogH1)) = N3.frac (1651642316123058127474447834288832337379984595456554655219624371196233040174319705027365472973563522175717549082342958332) (1651624666703379009281768509662304174845006323539030419310120256960885944438374595692650608325507300614618243212969145557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1651624666703379009281768509662304174845006323539030419310120256960885944438374595692650608325507300614618243212969145557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1651624666703379009281768509662304174845006323539030419310120256960885944438374595692650608325507300614618243212969145557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1651642316123058127474447834288832337379984595456554655219624371196233040174319705027365472973563522175717549082342958332 : Int) * 1651624666703379009281768509662304174845006323539030419310120256960885944438374595692650608325507300614618243212969145557 = (1651642316123058127474447834288832337379984595456554655219624371196233040174319705027365472973563522175717549082342958332 : Int) * 1651624666703379009281768509662304174845006323539030419310120256960885944438374595692650608325507300614618243212969145557 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082P06LogY ^ 2) * q11EdgeS000G020082P06LogH1)) = q11EdgeS000G020082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082P06LogY ^ 2) 0 5 q11EdgeS000G020082P06LogH1 q11EdgeS000G020082P06LogH0 q11EdgeS000G020082P06LogH1_exact hBridge32
theorem q11EdgeS000G020082P06LogP0_exact : (q11EdgeS000G020082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G020082P06LogP0 := by
  have hBridge1 : q11EdgeS000G020082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G020082P06LogP1_exact : (q11EdgeS000G020082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G020082P06LogP1 := by
  have hBridge1 : q11EdgeS000G020082P06LogP1 = N3.frac (9580046036756853025) (298837865102781887017249) := rfl
  have hBridge2 : q11EdgeS000G020082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082P06LogY = N3.frac (-3095164945) (546660648943) := rfl
  have hInt4 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3095164945 : Int) * (-3095164945 : Int) * (298837865102781887017249 : Int) = (9580046036756853025 : Int) * 546660648943 * 546660648943 := rfl
  have hBridge8 : (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogY) = N3.frac (9580046036756853025) (298837865102781887017249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P06LogY ^ 2) = (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogY) := pow_two q11EdgeS000G020082P06LogY
  have hBridge10 : (q11EdgeS000G020082P06LogY ^ 2) = N3.frac (9580046036756853025) (298837865102781887017249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9580046036756853025 : Int) * (298837865102781887017249 : Int) = (9580046036756853025 : Int) * 1 * 298837865102781887017249 := rfl
  have hBridge15 : (q11EdgeS000G020082P06LogP0 * (q11EdgeS000G020082P06LogY ^ 2)) = N3.frac (9580046036756853025) (298837865102781887017249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9580046036756853025 : Int) * 298837865102781887017249 = (9580046036756853025 : Int) * 298837865102781887017249 := rfl
  have hBridge19 : (q11EdgeS000G020082P06LogP0 * (q11EdgeS000G020082P06LogY ^ 2)) = q11EdgeS000G020082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P06LogY ^ 2) 0 q11EdgeS000G020082P06LogP0 q11EdgeS000G020082P06LogP1 q11EdgeS000G020082P06LogP0_exact hBridge19
theorem q11EdgeS000G020082P06LogP2_exact : (q11EdgeS000G020082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G020082P06LogP2 := by
  have hBridge1 : q11EdgeS000G020082P06LogP2 = N3.frac (91777282066380686940544544301451650625) (89304069619188464364375934965596538538023528001) := rfl
  have hBridge2 : q11EdgeS000G020082P06LogP1 = N3.frac (9580046036756853025) (298837865102781887017249) := rfl
  have hBridge3 : q11EdgeS000G020082P06LogY = N3.frac (-3095164945) (546660648943) := rfl
  have hInt4 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3095164945 : Int) * (-3095164945 : Int) * (298837865102781887017249 : Int) = (9580046036756853025 : Int) * 546660648943 * 546660648943 := rfl
  have hBridge8 : (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogY) = N3.frac (9580046036756853025) (298837865102781887017249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P06LogY ^ 2) = (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogY) := pow_two q11EdgeS000G020082P06LogY
  have hBridge10 : (q11EdgeS000G020082P06LogY ^ 2) = N3.frac (9580046036756853025) (298837865102781887017249) := hBridge9.trans hBridge8
  have hInt11 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (89304069619188464364375934965596538538023528001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9580046036756853025 : Int) * (9580046036756853025 : Int) * (89304069619188464364375934965596538538023528001 : Int) = (91777282066380686940544544301451650625 : Int) * 298837865102781887017249 * 298837865102781887017249 := rfl
  have hBridge15 : (q11EdgeS000G020082P06LogP1 * (q11EdgeS000G020082P06LogY ^ 2)) = N3.frac (91777282066380686940544544301451650625) (89304069619188464364375934965596538538023528001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (89304069619188464364375934965596538538023528001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (89304069619188464364375934965596538538023528001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91777282066380686940544544301451650625 : Int) * 89304069619188464364375934965596538538023528001 = (91777282066380686940544544301451650625 : Int) * 89304069619188464364375934965596538538023528001 := rfl
  have hBridge19 : (q11EdgeS000G020082P06LogP1 * (q11EdgeS000G020082P06LogY ^ 2)) = q11EdgeS000G020082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P06LogY ^ 2) 1 q11EdgeS000G020082P06LogP1 q11EdgeS000G020082P06LogP2 q11EdgeS000G020082P06LogP1_exact hBridge19
theorem q11EdgeS000G020082P06LogP3_exact : (q11EdgeS000G020082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G020082P06LogP3 := by
  have hBridge1 : q11EdgeS000G020082P06LogP3 = N3.frac (879230587324346102349939203029077408117488366166774390625) (26687437509988484517058654135361914023067585241414412016582485721489249) := rfl
  have hBridge2 : q11EdgeS000G020082P06LogP2 = N3.frac (91777282066380686940544544301451650625) (89304069619188464364375934965596538538023528001) := rfl
  have hBridge3 : q11EdgeS000G020082P06LogY = N3.frac (-3095164945) (546660648943) := rfl
  have hInt4 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3095164945 : Int) * (-3095164945 : Int) * (298837865102781887017249 : Int) = (9580046036756853025 : Int) * 546660648943 * 546660648943 := rfl
  have hBridge8 : (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogY) = N3.frac (9580046036756853025) (298837865102781887017249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P06LogY ^ 2) = (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogY) := pow_two q11EdgeS000G020082P06LogY
  have hBridge10 : (q11EdgeS000G020082P06LogY ^ 2) = N3.frac (9580046036756853025) (298837865102781887017249) := hBridge9.trans hBridge8
  have hInt11 : (89304069619188464364375934965596538538023528001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26687437509988484517058654135361914023067585241414412016582485721489249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91777282066380686940544544301451650625 : Int) * (9580046036756853025 : Int) * (26687437509988484517058654135361914023067585241414412016582485721489249 : Int) = (879230587324346102349939203029077408117488366166774390625 : Int) * 89304069619188464364375934965596538538023528001 * 298837865102781887017249 := rfl
  have hBridge15 : (q11EdgeS000G020082P06LogP2 * (q11EdgeS000G020082P06LogY ^ 2)) = N3.frac (879230587324346102349939203029077408117488366166774390625) (26687437509988484517058654135361914023067585241414412016582485721489249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26687437509988484517058654135361914023067585241414412016582485721489249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26687437509988484517058654135361914023067585241414412016582485721489249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (879230587324346102349939203029077408117488366166774390625 : Int) * 26687437509988484517058654135361914023067585241414412016582485721489249 = (879230587324346102349939203029077408117488366166774390625 : Int) * 26687437509988484517058654135361914023067585241414412016582485721489249 := rfl
  have hBridge19 : (q11EdgeS000G020082P06LogP2 * (q11EdgeS000G020082P06LogY ^ 2)) = q11EdgeS000G020082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P06LogY ^ 2) 2 q11EdgeS000G020082P06LogP2 q11EdgeS000G020082P06LogP3 q11EdgeS000G020082P06LogP2_exact hBridge19
theorem q11EdgeS000G020082P06LogP4_exact : (q11EdgeS000G020082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G020082P06LogP4 := by
  have hBridge1 : q11EdgeS000G020082P06LogP4 = N3.frac (8423069503492002053798543350530223310751745043865004141148977664537062890625) (7975216850548860074594893678128338920114673600653298061895671223291812158092637758642831056001) := rfl
  have hBridge2 : q11EdgeS000G020082P06LogP3 = N3.frac (879230587324346102349939203029077408117488366166774390625) (26687437509988484517058654135361914023067585241414412016582485721489249) := rfl
  have hBridge3 : q11EdgeS000G020082P06LogY = N3.frac (-3095164945) (546660648943) := rfl
  have hInt4 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3095164945 : Int) * (-3095164945 : Int) * (298837865102781887017249 : Int) = (9580046036756853025 : Int) * 546660648943 * 546660648943 := rfl
  have hBridge8 : (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogY) = N3.frac (9580046036756853025) (298837865102781887017249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P06LogY ^ 2) = (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogY) := pow_two q11EdgeS000G020082P06LogY
  have hBridge10 : (q11EdgeS000G020082P06LogY ^ 2) = N3.frac (9580046036756853025) (298837865102781887017249) := hBridge9.trans hBridge8
  have hInt11 : (26687437509988484517058654135361914023067585241414412016582485721489249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7975216850548860074594893678128338920114673600653298061895671223291812158092637758642831056001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (879230587324346102349939203029077408117488366166774390625 : Int) * (9580046036756853025 : Int) * (7975216850548860074594893678128338920114673600653298061895671223291812158092637758642831056001 : Int) = (8423069503492002053798543350530223310751745043865004141148977664537062890625 : Int) * 26687437509988484517058654135361914023067585241414412016582485721489249 * 298837865102781887017249 := rfl
  have hBridge15 : (q11EdgeS000G020082P06LogP3 * (q11EdgeS000G020082P06LogY ^ 2)) = N3.frac (8423069503492002053798543350530223310751745043865004141148977664537062890625) (7975216850548860074594893678128338920114673600653298061895671223291812158092637758642831056001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7975216850548860074594893678128338920114673600653298061895671223291812158092637758642831056001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7975216850548860074594893678128338920114673600653298061895671223291812158092637758642831056001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8423069503492002053798543350530223310751745043865004141148977664537062890625 : Int) * 7975216850548860074594893678128338920114673600653298061895671223291812158092637758642831056001 = (8423069503492002053798543350530223310751745043865004141148977664537062890625 : Int) * 7975216850548860074594893678128338920114673600653298061895671223291812158092637758642831056001 := rfl
  have hBridge19 : (q11EdgeS000G020082P06LogP3 * (q11EdgeS000G020082P06LogY ^ 2)) = q11EdgeS000G020082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P06LogY ^ 2) 3 q11EdgeS000G020082P06LogP3 q11EdgeS000G020082P06LogP4 q11EdgeS000G020082P06LogP3_exact hBridge19
theorem q11EdgeS000G020082P06LogP5_exact : (q11EdgeS000G020082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G020082P06LogP5 := by
  have hBridge1 : q11EdgeS000G020082P06LogP5 = N3.frac (80693393614256068066699763785544864601804486154229552302015834036466957841477044085884775390625) (2383296777349753260146852106294811219112563237430058325122828653623212041036615578200073027886734921521815646771961249) := rfl
  have hBridge2 : q11EdgeS000G020082P06LogP4 = N3.frac (8423069503492002053798543350530223310751745043865004141148977664537062890625) (7975216850548860074594893678128338920114673600653298061895671223291812158092637758642831056001) := rfl
  have hBridge3 : q11EdgeS000G020082P06LogY = N3.frac (-3095164945) (546660648943) := rfl
  have hInt4 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3095164945 : Int) * (-3095164945 : Int) * (298837865102781887017249 : Int) = (9580046036756853025 : Int) * 546660648943 * 546660648943 := rfl
  have hBridge8 : (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogY) = N3.frac (9580046036756853025) (298837865102781887017249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P06LogY ^ 2) = (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogY) := pow_two q11EdgeS000G020082P06LogY
  have hBridge10 : (q11EdgeS000G020082P06LogY ^ 2) = N3.frac (9580046036756853025) (298837865102781887017249) := hBridge9.trans hBridge8
  have hInt11 : (7975216850548860074594893678128338920114673600653298061895671223291812158092637758642831056001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2383296777349753260146852106294811219112563237430058325122828653623212041036615578200073027886734921521815646771961249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8423069503492002053798543350530223310751745043865004141148977664537062890625 : Int) * (9580046036756853025 : Int) * (2383296777349753260146852106294811219112563237430058325122828653623212041036615578200073027886734921521815646771961249 : Int) = (80693393614256068066699763785544864601804486154229552302015834036466957841477044085884775390625 : Int) * 7975216850548860074594893678128338920114673600653298061895671223291812158092637758642831056001 * 298837865102781887017249 := rfl
  have hBridge15 : (q11EdgeS000G020082P06LogP4 * (q11EdgeS000G020082P06LogY ^ 2)) = N3.frac (80693393614256068066699763785544864601804486154229552302015834036466957841477044085884775390625) (2383296777349753260146852106294811219112563237430058325122828653623212041036615578200073027886734921521815646771961249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2383296777349753260146852106294811219112563237430058325122828653623212041036615578200073027886734921521815646771961249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2383296777349753260146852106294811219112563237430058325122828653623212041036615578200073027886734921521815646771961249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80693393614256068066699763785544864601804486154229552302015834036466957841477044085884775390625 : Int) * 2383296777349753260146852106294811219112563237430058325122828653623212041036615578200073027886734921521815646771961249 = (80693393614256068066699763785544864601804486154229552302015834036466957841477044085884775390625 : Int) * 2383296777349753260146852106294811219112563237430058325122828653623212041036615578200073027886734921521815646771961249 := rfl
  have hBridge19 : (q11EdgeS000G020082P06LogP4 * (q11EdgeS000G020082P06LogY ^ 2)) = q11EdgeS000G020082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P06LogY ^ 2) 4 q11EdgeS000G020082P06LogP4 q11EdgeS000G020082P06LogP5 q11EdgeS000G020082P06LogP4_exact hBridge19
theorem q11EdgeS000G020082P06LogP6_exact : (q11EdgeS000G020082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G020082P06LogP6 := by
  have hBridge1 : q11EdgeS000G020082P06LogP6 = N3.frac (773046425686714597025798643896733052216548868075934852969380718874465556502619249934847057318167634868340087890625) (712219320849540362637210855090695695876823919941725630373545006068200112632781378240261936214597477220897235965754456016570818954266422584001) := rfl
  have hBridge2 : q11EdgeS000G020082P06LogP5 = N3.frac (80693393614256068066699763785544864601804486154229552302015834036466957841477044085884775390625) (2383296777349753260146852106294811219112563237430058325122828653623212041036615578200073027886734921521815646771961249) := rfl
  have hBridge3 : q11EdgeS000G020082P06LogY = N3.frac (-3095164945) (546660648943) := rfl
  have hInt4 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3095164945 : Int) * (-3095164945 : Int) * (298837865102781887017249 : Int) = (9580046036756853025 : Int) * 546660648943 * 546660648943 := rfl
  have hBridge8 : (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogY) = N3.frac (9580046036756853025) (298837865102781887017249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P06LogY ^ 2) = (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogY) := pow_two q11EdgeS000G020082P06LogY
  have hBridge10 : (q11EdgeS000G020082P06LogY ^ 2) = N3.frac (9580046036756853025) (298837865102781887017249) := hBridge9.trans hBridge8
  have hInt11 : (2383296777349753260146852106294811219112563237430058325122828653623212041036615578200073027886734921521815646771961249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (712219320849540362637210855090695695876823919941725630373545006068200112632781378240261936214597477220897235965754456016570818954266422584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80693393614256068066699763785544864601804486154229552302015834036466957841477044085884775390625 : Int) * (9580046036756853025 : Int) * (712219320849540362637210855090695695876823919941725630373545006068200112632781378240261936214597477220897235965754456016570818954266422584001 : Int) = (773046425686714597025798643896733052216548868075934852969380718874465556502619249934847057318167634868340087890625 : Int) * 2383296777349753260146852106294811219112563237430058325122828653623212041036615578200073027886734921521815646771961249 * 298837865102781887017249 := rfl
  have hBridge15 : (q11EdgeS000G020082P06LogP5 * (q11EdgeS000G020082P06LogY ^ 2)) = N3.frac (773046425686714597025798643896733052216548868075934852969380718874465556502619249934847057318167634868340087890625) (712219320849540362637210855090695695876823919941725630373545006068200112632781378240261936214597477220897235965754456016570818954266422584001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (712219320849540362637210855090695695876823919941725630373545006068200112632781378240261936214597477220897235965754456016570818954266422584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (712219320849540362637210855090695695876823919941725630373545006068200112632781378240261936214597477220897235965754456016570818954266422584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (773046425686714597025798643896733052216548868075934852969380718874465556502619249934847057318167634868340087890625 : Int) * 712219320849540362637210855090695695876823919941725630373545006068200112632781378240261936214597477220897235965754456016570818954266422584001 = (773046425686714597025798643896733052216548868075934852969380718874465556502619249934847057318167634868340087890625 : Int) * 712219320849540362637210855090695695876823919941725630373545006068200112632781378240261936214597477220897235965754456016570818954266422584001 := rfl
  have hBridge19 : (q11EdgeS000G020082P06LogP5 * (q11EdgeS000G020082P06LogY ^ 2)) = q11EdgeS000G020082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P06LogY ^ 2) 5 q11EdgeS000G020082P06LogP5 q11EdgeS000G020082P06LogP6 q11EdgeS000G020082P06LogP5_exact hBridge19
def q11EdgeS000G020082P06LogPositive : QI := ⟨((374836246643 : Rat) / 549755813888), ((93709061661 : Rat) / 137438953472)⟩
theorem q11EdgeS000G020082P06LogPositive_exact : logPos q11EdgeS000G020082P06LogArgument q11EdgeS000G020082P06LogK = q11EdgeS000G020082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G020082P06LogArgument q11EdgeS000G020082P06LogK q11EdgeS000G020082P06LogDown q11EdgeS000G020082P06LogUp q11EdgeS000G020082P06LogY q11EdgeS000G020082P06LogH0 q11EdgeS000G020082P06LogP6 q11EdgeS000G020082P06LogPositive
    q11EdgeS000G020082P06LogDown_exact q11EdgeS000G020082P06LogUp_exact q11EdgeS000G020082P06LogY_exact q11EdgeS000G020082P06LogH0_exact q11EdgeS000G020082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P06LogDown = N3.frac (271782741999) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G020082P06LogUp = N3.frac (1087130967997) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G020082P06LogY = N3.frac (-3095164945) (546660648943) := rfl
  have hBridge7 : q11EdgeS000G020082P06LogH0 = N3.frac (1651642316123058127474447834288832337379984595456554655219624371196233040174319705027365472973563522175717549082342958332) (1651624666703379009281768509662304174845006323539030419310120256960885944438374595692650608325507300614618243212969145557) := rfl
  have hBridge8 : q11EdgeS000G020082P06LogP6 = N3.frac (773046425686714597025798643896733052216548868075934852969380718874465556502619249934847057318167634868340087890625) (712219320849540362637210855090695695876823919941725630373545006068200112632781378240261936214597477220897235965754456016570818954266422584001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (271782741999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271782741998 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G020082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (546660648943 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 546660648942 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-3095164945 : Int) * 1 < (0 : Int) * 546660648943 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3095164944 rfl
  have hBridge16 : q11EdgeS000G020082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G020082P06LogY) = N3.frac (3095164945) (546660648943) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-3095164945) (546660648943))
  have hInt18 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1651624666703379009281768509662304174845006323539030419310120256960885944438374595692650608325507300614618243212969145557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (902878212110335253704855993830697166005429293268784985409087738037607823354889298153469634122985539533671391587008318464025845196251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-3095164945 : Int) * (1651642316123058127474447834288832337379984595456554655219624371196233040174319705027365472973563522175717549082342958332 : Int) * (902878212110335253704855993830697166005429293268784985409087738037607823354889298153469634122985539533671391587008318464025845196251 : Int) = (-5112105398542697822356252319921962855640941464497134239312342629794248221998331040223441877651118725569011088140984843096802071740 : Int) * 546660648943 * 1651624666703379009281768509662304174845006323539030419310120256960885944438374595692650608325507300614618243212969145557 := rfl
  have hBridge22 : (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogH0) = N3.frac (-5112105398542697822356252319921962855640941464497134239312342629794248221998331040223441877651118725569011088140984843096802071740) (902878212110335253704855993830697166005429293268784985409087738037607823354889298153469634122985539533671391587008318464025845196251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (902878212110335253704855993830697166005429293268784985409087738037607823354889298153469634122985539533671391587008318464025845196251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (902878212110335253704855993830697166005429293268784985409087738037607823354889298153469634122985539533671391587008318464025845196251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5112105398542697822356252319921962855640941464497134239312342629794248221998331040223441877651118725569011088140984843096802071740 : Int) * (902878212110335253704855993830697166005429293268784985409087738037607823354889298153469634122985539533671391587008318464025845196251 : Int) = (-10224210797085395644712504639843925711281882928994268478624685259588496443996662080446883755302237451138022176281969686193604143480 : Int) * 1 * 902878212110335253704855993830697166005429293268784985409087738037607823354889298153469634122985539533671391587008318464025845196251 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogH0)) = N3.frac (-10224210797085395644712504639843925711281882928994268478624685259588496443996662080446883755302237451138022176281969686193604143480) (902878212110335253704855993830697166005429293268784985409087738037607823354889298153469634122985539533671391587008318464025845196251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (712219320849540362637210855090695695876823919941725630373545006068200112632781378240261936214597477220897235965754456016570818954266422584001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (389342276125352464702529236923403644229361533469088811843257864516659146487821960483867529421373529807106343173754330250612554651056247208285057589360943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3095164945 : Int) * (773046425686714597025798643896733052216548868075934852969380718874465556502619249934847057318167634868340087890625 : Int) * (389342276125352464702529236923403644229361533469088811843257864516659146487821960483867529421373529807106343173754330250612554651056247208285057589360943 : Int) = (2392706197643066572934053223217706343243516605348063155014556359419145646096823903080532145747598175078045930377281494140625 : Int) * 546660648943 * 712219320849540362637210855090695695876823919941725630373545006068200112632781378240261936214597477220897235965754456016570818954266422584001 := rfl
  have hBridge32 : ((-q11EdgeS000G020082P06LogY) * q11EdgeS000G020082P06LogP6) = N3.frac (2392706197643066572934053223217706343243516605348063155014556359419145646096823903080532145747598175078045930377281494140625) (389342276125352464702529236923403644229361533469088811843257864516659146487821960483867529421373529807106343173754330250612554651056247208285057589360943) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (546660648943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-3095164945 : Int) * (-3095164945 : Int) * (298837865102781887017249 : Int) = (9580046036756853025 : Int) * 546660648943 * 546660648943 := rfl
  have hBridge37 : (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogY) = N3.frac (9580046036756853025) (298837865102781887017249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G020082P06LogY ^ 2) = (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogY) := pow_two q11EdgeS000G020082P06LogY
  have hBridge39 : (q11EdgeS000G020082P06LogY ^ 2) = N3.frac (9580046036756853025) (298837865102781887017249) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 298837865102781887017249 - (9580046036756853025 : Int) * 1) * (298837865102781887017249 : Int) = (298828285056745130164224 : Int) * 1 * 298837865102781887017249 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G020082P06LogY ^ 2)) = N3.frac (298828285056745130164224) (298837865102781887017249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (389342276125352464702529236923403644229361533469088811843257864516659146487821960483867529421373529807106343173754330250612554651056247208285057589360943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (298837865102781887017249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (389329794718660398713282586766335564469539849643196448147140925496633973558292266737133238248932153388114530050044190223090940072119156940825857011744768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (298828285056745130164224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2392706197643066572934053223217706343243516605348063155014556359419145646096823903080532145747598175078045930377281494140625 : Int) * 298837865102781887017249 * (389329794718660398713282586766335564469539849643196448147140925496633973558292266737133238248932153388114530050044190223090940072119156940825857011744768 : Int) = (2392706197643066572934053223217706343243516605348063155014556359419145646096823903080532145747598175078045930377281494140625 : Int) * 389342276125352464702529236923403644229361533469088811843257864516659146487821960483867529421373529807106343173754330250612554651056247208285057589360943 * (298828285056745130164224 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G020082P06LogY) * q11EdgeS000G020082P06LogP6) / ((1 : Rat) - (q11EdgeS000G020082P06LogY ^ 2))) = N3.frac (2392706197643066572934053223217706343243516605348063155014556359419145646096823903080532145747598175078045930377281494140625) (389329794718660398713282586766335564469539849643196448147140925496633973558292266737133238248932153388114530050044190223090940072119156940825857011744768) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (389329794718660398713282586766335564469539849643196448147140925496633973558292266737133238248932153388114530050044190223090940072119156940825857011744768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (194664897359330199356641293383167782234769924821598224073570462748316986779146133368566619124466076694057265025022095111545470036059578470412928505872384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2392706197643066572934053223217706343243516605348063155014556359419145646096823903080532145747598175078045930377281494140625 : Int) * (194664897359330199356641293383167782234769924821598224073570462748316986779146133368566619124466076694057265025022095111545470036059578470412928505872384 : Int) = (2392706197643066572934053223217706343243516605348063155014556359419145646096823903080532145747598175078045930377281494140625 : Int) * 1 * 389329794718660398713282586766335564469539849643196448147140925496633973558292266737133238248932153388114530050044190223090940072119156940825857011744768 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G020082P06LogY) * q11EdgeS000G020082P06LogP6) / ((1 : Rat) - (q11EdgeS000G020082P06LogY ^ 2)))) = N3.frac (2392706197643066572934053223217706343243516605348063155014556359419145646096823903080532145747598175078045930377281494140625) (194664897359330199356641293383167782234769924821598224073570462748316986779146133368566619124466076694057265025022095111545470036059578470412928505872384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G020082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G020082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G020082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G020082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1087130967997 : Int) * 274877906944 - (271782741999 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G020082P06LogUp - q11EdgeS000G020082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1087130967996 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (271782741999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1087130967996 : Int) = (1 : Int) * 1099511627776 * (271782741999 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G020082P06LogUp - q11EdgeS000G020082P06LogDown) / q11EdgeS000G020082P06LogDown) = N3.frac (1) (1087130967996) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (902878212110335253704855993830697166005429293268784985409087738037607823354889298153469634122985539533671391587008318464025845196251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (194664897359330199356641293383167782234769924821598224073570462748316986779146133368566619124466076694057265025022095111545470036059578470412928505872384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (44967591290005276051384138771511757696231852633789189760994776894861223945982756808138889017751663716327228220780103970767003578329762626665386484856520704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-10224210797085395644712504639843925711281882928994268478624685259588496443996662080446883755302237451138022176281969686193604143480 : Int) * 194664897359330199356641293383167782234769924821598224073570462748316986779146133368566619124466076694057265025022095111545470036059578470412928505872384 - (2392706197643066572934053223217706343243516605348063155014556359419145646096823903080532145747598175078045930377281494140625 : Int) * 902878212110335253704855993830697166005429293268784985409087738037607823354889298153469634122985539533671391587008318464025845196251) * (44967591290005276051384138771511757696231852633789189760994776894861223945982756808138889017751663716327228220780103970767003578329762626665386484856520704 : Int) = (-509213896425280991927163712299431780112312267249915593522805220454789824333104982894073161614366641660894514364396098544181302533339908889780308356294295 : Int) * 902878212110335253704855993830697166005429293268784985409087738037607823354889298153469634122985539533671391587008318464025845196251 * 194664897359330199356641293383167782234769924821598224073570462748316986779146133368566619124466076694057265025022095111545470036059578470412928505872384 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082P06LogY) * q11EdgeS000G020082P06LogP6) / ((1 : Rat) - (q11EdgeS000G020082P06LogY ^ 2))))) = N3.frac (-509213896425280991927163712299431780112312267249915593522805220454789824333104982894073161614366641660894514364396098544181302533339908889780308356294295) (44967591290005276051384138771511757696231852633789189760994776894861223945982756808138889017751663716327228220780103970767003578329762626665386484856520704) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G020082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (44967591290005276051384138771511757696231852633789189760994776894861223945982756808138889017751663716327228220780103970767003578329762626665386484856520704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (21442218441965711618129796396022681091419149701017947082993877837591754887572649387425846585155326707996000395193149552711011685528641999561970941952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-509213896425280991927163712299431780112312267249915593522805220454789824333104982894073161614366641660894514364396098544181302533339908889780308356294295 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 44967591290005276051384138771511757696231852633789189760994776894861223945982756808138889017751663716327228220780103970767003578329762626665386484856520704) * (21442218441965711618129796396022681091419149701017947082993877837591754887572649387425846585155326707996000395193149552711011685528641999561970941952000000000000000000000 : Int) = (14619801150710024884619944406536769380290179462483744536301533045204817138332016824246331817843037852561579813666883606818418203289224771182313092842306244743389697290109 : Int) * 44967591290005276051384138771511757696231852633789189760994776894861223945982756808138889017751663716327228220780103970767003578329762626665386484856520704 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082P06LogY) * q11EdgeS000G020082P06LogP6) / ((1 : Rat) - (q11EdgeS000G020082P06LogY ^ 2))))) + ((q11EdgeS000G020082P06LogK : Rat) * L2.lo)) = N3.frac (14619801150710024884619944406536769380290179462483744536301533045204817138332016824246331817843037852561579813666883606818418203289224771182313092842306244743389697290109) (21442218441965711618129796396022681091419149701017947082993877837591754887572649387425846585155326707996000395193149552711011685528641999561970941952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (902878212110335253704855993830697166005429293268784985409087738037607823354889298153469634122985539533671391587008318464025845196251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (194664897359330199356641293383167782234769924821598224073570462748316986779146133368566619124466076694057265025022095111545470036059578470412928505872384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (44967591290005276051384138771511757696231852633789189760994776894861223945982756808138889017751663716327228220780103970767003578329762626665386484856520704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-10224210797085395644712504639843925711281882928994268478624685259588496443996662080446883755302237451138022176281969686193604143480 : Int) * 194664897359330199356641293383167782234769924821598224073570462748316986779146133368566619124466076694057265025022095111545470036059578470412928505872384 + (2392706197643066572934053223217706343243516605348063155014556359419145646096823903080532145747598175078045930377281494140625 : Int) * 902878212110335253704855993830697166005429293268784985409087738037607823354889298153469634122985539533671391587008318464025845196251) * (44967591290005276051384138771511757696231852633789189760994776894861223945982756808138889017751663716327228220780103970767003578329762626665386484856520704 : Int) = (-509213896425280991927163711194001516801215510554383004396224889876285152662299805277348123562721353164161871141190247208790945647282689055476258063325545 : Int) * 902878212110335253704855993830697166005429293268784985409087738037607823354889298153469634122985539533671391587008318464025845196251 * 194664897359330199356641293383167782234769924821598224073570462748316986779146133368566619124466076694057265025022095111545470036059578470412928505872384 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082P06LogY) * q11EdgeS000G020082P06LogP6) / ((1 : Rat) - (q11EdgeS000G020082P06LogY ^ 2))))) = N3.frac (-509213896425280991927163711194001516801215510554383004396224889876285152662299805277348123562721353164161871141190247208790945647282689055476258063325545) (44967591290005276051384138771511757696231852633789189760994776894861223945982756808138889017751663716327228220780103970767003578329762626665386484856520704) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (44967591290005276051384138771511757696231852633789189760994776894861223945982756808138889017751663716327228220780103970767003578329762626665386484856520704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1087130967996 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (44967591290005276051384138771511757696231852633789189760994776894861223945982756808138889017751663716327228220780103970767003578329762626665386484856520704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-509213896425280991927163711194001516801215510554383004396224889876285152662299805277348123562721353164161871141190247208790945647282689055476258063325545 : Int) * 1087130967996 + (1 : Int) * 44967591290005276051384138771511757696231852633789189760994776894861223945982756808138889017751663716327228220780103970767003578329762626665386484856520704) * (44967591290005276051384138771511757696231852633789189760994776894861223945982756808138889017751663716327228220780103970767003578329762626665386484856520704 : Int) = (-509213896383917446398792073239247177282363008273068852150573429076414549824260969870596181831846203644297246776624554220236169473597953507565252764047721 : Int) * 44967591290005276051384138771511757696231852633789189760994776894861223945982756808138889017751663716327228220780103970767003578329762626665386484856520704 * 1087130967996 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082P06LogY) * q11EdgeS000G020082P06LogP6) / ((1 : Rat) - (q11EdgeS000G020082P06LogY ^ 2))))) + ((q11EdgeS000G020082P06LogUp - q11EdgeS000G020082P06LogDown) / q11EdgeS000G020082P06LogDown)) = N3.frac (-509213896383917446398792073239247177282363008273068852150573429076414549824260969870596181831846203644297246776624554220236169473597953507565252764047721) (44967591290005276051384138771511757696231852633789189760994776894861223945982756808138889017751663716327228220780103970767003578329762626665386484856520704) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G020082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (44967591290005276051384138771511757696231852633789189760994776894861223945982756808138889017751663716327228220780103970767003578329762626665386484856520704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (21442218441965711618129796396022681091419149701017947082993877837591754887572649387425846585155326707996000395193149552711011685528641999561970941952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-509213896383917446398792073239247177282363008273068852150573429076414549824260969870596181831846203644297246776624554220236169473597953507565252764047721 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 44967591290005276051384138771511757696231852633789189760994776894861223945982756808138889017751663716327228220780103970767003578329762626665386484856520704) * (21442218441965711618129796396022681091419149701017947082993877837591754887572649387425846585155326707996000395193149552711011685528641999561970941952000000000000000000000 : Int) = (14619801150729748560144340935901445798061201018264326248580120216765183036593010204753962263193924767208079522131278752253881327221358474105602420068266183091523445575811 : Int) * 44967591290005276051384138771511757696231852633789189760994776894861223945982756808138889017751663716327228220780103970767003578329762626665386484856520704 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082P06LogY) * q11EdgeS000G020082P06LogP6) / ((1 : Rat) - (q11EdgeS000G020082P06LogY ^ 2))))) + ((q11EdgeS000G020082P06LogUp - q11EdgeS000G020082P06LogDown) / q11EdgeS000G020082P06LogDown)) + ((q11EdgeS000G020082P06LogK : Rat) * L2.hi)) = N3.frac (14619801150729748560144340935901445798061201018264326248580120216765183036593010204753962263193924767208079522131278752253881327221358474105602420068266183091523445575811) (21442218441965711618129796396022681091419149701017947082993877837591754887572649387425846585155326707996000395193149552711011685528641999561970941952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (21442218441965711618129796396022681091419149701017947082993877837591754887572649387425846585155326707996000395193149552711011685528641999561970941952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749672493286 : Int) * 21442218441965711618129796396022681091419149701017947082993877837591754887572649387425846585155326707996000395193149552711011685528641999561970941952000000000000000000000 ≤ (14619801150710024884619944406536769380290179462483744536301533045204817138332016824246331817843037852561579813666883606818418203289224771182313092842306244743389697290109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7132035365319676972009208508528335574460837107413753316293618721093301231867414500896981771498023422728211230109160238306392706486928850483337901422249483355642694467584 rfl
  have hInt115 : (14619801150710024884619944406536769380290179462483744536301533045204817138332016824246331817843037852561579813666883606818418203289224771182313092842306244743389697290109 : Int) * 1099511627776 < ((749672493286 : Int)+1) * 21442218441965711618129796396022681091419149701017947082993877837591754887572649387425846585155326707996000395193149552711011685528641999561970941952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14310183076646034646120587887494345516958312593604193766700259116498453655705234886528864813657303285267789165083989314404618979041713149078633040529750516644357305532415 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082P06LogY) * q11EdgeS000G020082P06LogP6) / ((1 : Rat) - (q11EdgeS000G020082P06LogY ^ 2))))) + ((q11EdgeS000G020082P06LogK : Rat) * L2.lo))) = N3.frac (749672493286) 1099511627776 := root129_rdn_cert (749672493286 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (21442218441965711618129796396022681091419149701017947082993877837591754887572649387425846585155326707996000395193149552711011685528641999561970941952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749672493288 : Int)-1) * 21442218441965711618129796396022681091419149701017947082993877837591754887572649387425846585155326707996000395193149552711011685528641999561970941952000000000000000000000 < (14619801150729748560144340935901445798061201018264326248580120216765183036593010204753962263193924767208079522131278752253881327221358474105602420068266183091523445575811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7376227504908843755719763331442178921733068166002473225149423526606785833000465269880618194613966789128762531934326436637730475014544689344493336791391632728098221326335 rfl
  have hInt119 : (14619801150729748560144340935901445798061201018264326248580120216765183036593010204753962263193924767208079522131278752253881327221358474105602420068266183091523445575811 : Int) * 1099511627776 ≤ (749672493288 : Int) * 21442218441965711618129796396022681091419149701017947082993877837591754887572649387425846585155326707996000395193149552711011685528641999561970941952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14065990937056867862410033064580502169686081535015473857844454310984969054572184117545228390541359918867237863258823116073281210514097310217477605160608367271901778673664 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082P06LogY) * q11EdgeS000G020082P06LogP6) / ((1 : Rat) - (q11EdgeS000G020082P06LogY ^ 2))))) + ((q11EdgeS000G020082P06LogUp - q11EdgeS000G020082P06LogDown) / q11EdgeS000G020082P06LogDown)) + ((q11EdgeS000G020082P06LogK : Rat) * L2.hi))) = N3.frac (749672493288) 1099511627776 := root129_rup_cert (749672493288 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G020082P06LogPositive.lo = N3.frac (374836246643) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G020082P06LogPositive.hi = N3.frac (93709061661) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749672493286 : Int) * 549755813888 = (374836246643 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G020082P06LogY) * q11EdgeS000G020082P06LogP6) / ((1 : Rat) - (q11EdgeS000G020082P06LogY ^ 2))))) + ((q11EdgeS000G020082P06LogK : Rat) * L2.lo))) = q11EdgeS000G020082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749672493288 : Int) * 137438953472 = (93709061661 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G020082P06LogY * q11EdgeS000G020082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G020082P06LogY) * q11EdgeS000G020082P06LogP6) / ((1 : Rat) - (q11EdgeS000G020082P06LogY ^ 2))))) + ((q11EdgeS000G020082P06LogUp - q11EdgeS000G020082P06LogDown) / q11EdgeS000G020082P06LogDown)) + ((q11EdgeS000G020082P06LogK : Rat) * L2.hi))) = q11EdgeS000G020082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G020082P06LogValue : QI := ⟨((374836246643 : Rat) / 549755813888), ((93709061661 : Rat) / 137438953472)⟩
theorem q11EdgeS000G020082P06LogValue_exact : logI q11EdgeS000G020082P06LogArgument = q11EdgeS000G020082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G020082P06LogArgument q11EdgeS000G020082P06LogK q11EdgeS000G020082P06LogPositive q11EdgeS000G020082P06LogValue q11EdgeS000G020082P06LogK_exact q11EdgeS000G020082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P06LogArgument = N3.frac (49461443678466509719855109130970085455535601) (25012364679160488783694082801601540025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25012364679160488783694082801601540025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25012364679160488783694082801601540024999999 rfl
  have hInt7 : (0 : Int) * 25012364679160488783694082801601540025000000 < (49461443678466509719855109130970085455535601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49461443678466509719855109130970085455535600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G020082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082P06LogPositive.lo = N3.frac (374836246643) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G020082P06LogPositive.hi = N3.frac (93709061661) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G020082P06LogValue.lo = N3.frac (374836246643) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G020082P06LogValue.hi = N3.frac (93709061661) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (374836246643 : Int) * 549755813888 = (374836246643 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G020082P06LogPositive.lo = q11EdgeS000G020082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (93709061661 : Int) * 137438953472 = (93709061661 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G020082P06LogPositive.hi = q11EdgeS000G020082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G020082P06AtanMagnitude : Rat := ((2343525996802716394483 : Rat) / 60015552850000000000)
def q11EdgeS000G020082P06AtanReduced : Rat := ((60015552850000000000 : Rat) / 2343525996802716394483)
def q11EdgeS000G020082P06AtanRatio : Rat := ((60015552850000000000 : Rat) / 2343525996802716394483)
def q11EdgeS000G020082P06AtanDown : Rat := ((7039371261 : Rat) / 274877906944)
def q11EdgeS000G020082P06AtanUp : Rat := ((28157485045 : Rat) / 1099511627776)
def q11EdgeS000G020082P06AtanIndex : Nat := 0
theorem q11EdgeS000G020082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G020082P06AtanArgument = q11EdgeS000G020082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G020082P06AtanArgument = N3.frac (2343525996802716394483) (60015552850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (60015552850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60015552849999999999 rfl
  have hInt5 : (0 : Int) * 60015552850000000000 ≤ (2343525996802716394483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2343525996802716394483 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G020082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G020082P06AtanMagnitude = N3.frac (2343525996802716394483) (60015552850000000000) := rfl
  have hInt8 : (60015552850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60015552850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2343525996802716394483 : Int) * 60015552850000000000 = (2343525996802716394483 : Int) * 60015552850000000000 := rfl
  have hBridge11 : q11EdgeS000G020082P06AtanArgument = q11EdgeS000G020082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G020082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G020082P06AtanMagnitude = q11EdgeS000G020082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G020082P06AtanMagnitude = N3.frac (2343525996802716394483) (60015552850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (60015552850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60015552849999999999 rfl
  have hInt5 : (1 : Int) * 60015552850000000000 < (2343525996802716394483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2283510443952716394482 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G020082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (60015552850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2343525996802716394483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2343525996802716394483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 60015552850000000000 * (2343525996802716394483 : Int) = (60015552850000000000 : Int) * 1 * (2343525996802716394483 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G020082P06AtanMagnitude) = N3.frac (60015552850000000000) (2343525996802716394483) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G020082P06AtanReduced = N3.frac (60015552850000000000) (2343525996802716394483) := rfl
  have hInt14 : (2343525996802716394483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2343525996802716394483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (60015552850000000000 : Int) * 2343525996802716394483 = (60015552850000000000 : Int) * 2343525996802716394483 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G020082P06AtanMagnitude) = q11EdgeS000G020082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G020082P06AtanIndex_exact : atIdx q11EdgeS000G020082P06AtanReduced = q11EdgeS000G020082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G020082P06AtanReduced = N3.frac (60015552850000000000) (2343525996802716394483) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2343525996802716394483 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2343525996802716394482 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (60015552850000000000 : Int) * 8 < (1 : Int) * 2343525996802716394483 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1863401574002716394482 rfl
  have hBridge13 : q11EdgeS000G020082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G020082P06AtanIndex]
theorem q11EdgeS000G020082P06AtanRatio_exact : (q11EdgeS000G020082P06AtanReduced - (q11EdgeS000G020082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G020082P06AtanReduced * ((q11EdgeS000G020082P06AtanIndex : Rat) / 4)) = q11EdgeS000G020082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G020082P06AtanReduced = N3.frac (60015552850000000000) (2343525996802716394483) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G020082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G020082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G020082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G020082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2343525996802716394483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2343525996802716394483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((60015552850000000000 : Int) * 1 - (0 : Int) * 2343525996802716394483) * (2343525996802716394483 : Int) = (60015552850000000000 : Int) * 2343525996802716394483 * 1 := rfl
  have hBridge16 : (q11EdgeS000G020082P06AtanReduced - ((q11EdgeS000G020082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (60015552850000000000) (2343525996802716394483) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2343525996802716394483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60015552850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2343525996802716394483 * 1 := rfl
  have hBridge22 : (q11EdgeS000G020082P06AtanReduced * ((q11EdgeS000G020082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G020082P06AtanReduced * ((q11EdgeS000G020082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2343525996802716394483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2343525996802716394483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (60015552850000000000 : Int) * 1 * (2343525996802716394483 : Int) = (60015552850000000000 : Int) * 2343525996802716394483 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082P06AtanReduced - ((q11EdgeS000G020082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082P06AtanReduced * ((q11EdgeS000G020082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (60015552850000000000) (2343525996802716394483) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G020082P06AtanRatio = N3.frac (60015552850000000000) (2343525996802716394483) := rfl
  have hInt35 : (2343525996802716394483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2343525996802716394483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (60015552850000000000 : Int) * 2343525996802716394483 = (60015552850000000000 : Int) * 2343525996802716394483 := rfl
  have hBridge38 : ((q11EdgeS000G020082P06AtanReduced - ((q11EdgeS000G020082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082P06AtanReduced * ((q11EdgeS000G020082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G020082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G020082P06AtanDown_exact : rdn q11EdgeS000G020082P06AtanRatio = q11EdgeS000G020082P06AtanDown := by
  have hBridge1 : q11EdgeS000G020082P06AtanRatio = N3.frac (60015552850000000000) (2343525996802716394483) := rfl
  have hInt2 : 0 < (2343525996802716394483 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (28157485044 : Int) * 2343525996802716394483 ≤ (60015552850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 782377265371323387748 rfl
  have hInt4 : (60015552850000000000 : Int) * 1099511627776 < ((28157485044 : Int)+1) * 2343525996802716394483 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1561148731431393006734 rfl
  have hBridge5 : (rdn q11EdgeS000G020082P06AtanRatio) = N3.frac (28157485044) 1099511627776 := root129_rdn_cert (28157485044 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082P06AtanDown = N3.frac (7039371261) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28157485044 : Int) * 274877906944 = (7039371261 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G020082P06AtanRatio) = q11EdgeS000G020082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G020082P06AtanUp_exact : rup q11EdgeS000G020082P06AtanRatio = q11EdgeS000G020082P06AtanUp := by
  have hBridge1 : q11EdgeS000G020082P06AtanRatio = N3.frac (60015552850000000000) (2343525996802716394483) := rfl
  have hInt2 : 0 < (2343525996802716394483 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((28157485045 : Int)-1) * 2343525996802716394483 < (60015552850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782377265371323387747 rfl
  have hInt4 : (60015552850000000000 : Int) * 1099511627776 ≤ (28157485045 : Int) * 2343525996802716394483 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1561148731431393006735 rfl
  have hBridge5 : (rup q11EdgeS000G020082P06AtanRatio) = N3.frac (28157485045) 1099511627776 := root129_rup_cert (28157485045 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082P06AtanUp = N3.frac (28157485045) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28157485045 : Int) * 1099511627776 = (28157485045 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G020082P06AtanRatio) = q11EdgeS000G020082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G020082P06AtanH0 : Rat := ((947903590654922063637986720931586627793829225216715825909339470880011541266191381370404064324631110228626724019619557 : Rat) / (385 * 2 ^ 380))
def q11EdgeS000G020082P06AtanH1 : Rat := ((12543206293900417838409234233943989565030277643097250681122920191945893223575675983149077349129 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS000G020082P06AtanH2 : Rat := ((33199102936373880518147117804712796756642361504895252595050987626417237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS000G020082P06AtanH3 : Rat := ((62766882813868676083849391957439868836786168375 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G020082P06AtanH4 : Rat := ((830690526255305823039407 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G020082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082P06AtanP1 : Rat := ((49552747750192730121 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G020082P06AtanP2 : Rat := ((2455474809594230676639517100399540674641 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G020082P06AtanP3 : Rat := ((121675523846775436531995356597120509270491867430317981561561 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G020082P06AtanP4 : Rat := ((6029356540551823395799828124971050257680621209204271161948544472892585420478881 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G020082P06AtanP5 : Rat := ((298771183749939189150229986899889061237725196480659094415640728239662151758352143603359480613074601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G020082P06AtanP6 : Rat := ((14804933103387217924196322409003572867050343478684211046204144862512757013150000931156555966787985903989952772032756721 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G020082P06AtanH6_exact : hsum (-q11EdgeS000G020082P06AtanDown ^ 2) 6 0 = q11EdgeS000G020082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G020082P06AtanDown = N3.frac (7039371261) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7039371261 : Int) * (7039371261 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (49552747750192730121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanDown) = N3.frac (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P06AtanDown ^ 2) = (q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanDown) := pow_two q11EdgeS000G020082P06AtanDown
  have hBridge8 : (q11EdgeS000G020082P06AtanDown ^ 2) = N3.frac (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P06AtanDown ^ 2)) = N3.frac (-49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G020082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G020082P06AtanH5_exact : hsum (-q11EdgeS000G020082P06AtanDown ^ 2) 5 1 = q11EdgeS000G020082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G020082P06AtanDown = N3.frac (7039371261) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7039371261 : Int) * (7039371261 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (49552747750192730121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanDown) = N3.frac (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P06AtanDown ^ 2) = (q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanDown) := pow_two q11EdgeS000G020082P06AtanDown
  have hBridge8 : (q11EdgeS000G020082P06AtanDown ^ 2) = N3.frac (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P06AtanDown ^ 2)) = N3.frac (-49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-49552747750192730121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P06AtanDown ^ 2)) * q11EdgeS000G020082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082P06AtanDown ^ 2)) * q11EdgeS000G020082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082P06AtanDown ^ 2)) * q11EdgeS000G020082P06AtanH6)) = q11EdgeS000G020082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P06AtanDown ^ 2) 5 0 q11EdgeS000G020082P06AtanH6 q11EdgeS000G020082P06AtanH5 q11EdgeS000G020082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c0ca08fe747d3995 : q11EdgeS000G020082P06AtanH4 = N3.frac (830690526255305823039407) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G020082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P06AtanH4_exact : hsum (-q11EdgeS000G020082P06AtanDown ^ 2) 4 2 = q11EdgeS000G020082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G020082P06AtanDown = N3.frac (7039371261) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7039371261 : Int) * (7039371261 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (49552747750192730121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanDown) = N3.frac (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P06AtanDown ^ 2) = (q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanDown) := pow_two q11EdgeS000G020082P06AtanDown
  have hBridge8 : (q11EdgeS000G020082P06AtanDown ^ 2) = N3.frac (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P06AtanDown ^ 2)) = N3.frac (-49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P06AtanH4 = N3.frac (830690526255305823039407) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c0ca08fe747d3995
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-49552747750192730121 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-49552747750192730121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P06AtanDown ^ 2)) * q11EdgeS000G020082P06AtanH5) = N3.frac (-49552747750192730121) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-49552747750192730121 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830690526255305823039407 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082P06AtanDown ^ 2)) * q11EdgeS000G020082P06AtanH5)) = N3.frac (830690526255305823039407) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830690526255305823039407 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830690526255305823039407 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082P06AtanDown ^ 2)) * q11EdgeS000G020082P06AtanH5)) = q11EdgeS000G020082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P06AtanDown ^ 2) 4 1 q11EdgeS000G020082P06AtanH5 q11EdgeS000G020082P06AtanH4 q11EdgeS000G020082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5448c12f0fdfa372 : q11EdgeS000G020082P06AtanH3 = N3.frac (62766882813868676083849391957439868836786168375) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G020082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P06AtanH3_exact : hsum (-q11EdgeS000G020082P06AtanDown ^ 2) 3 3 = q11EdgeS000G020082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G020082P06AtanDown = N3.frac (7039371261) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7039371261 : Int) * (7039371261 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (49552747750192730121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanDown) = N3.frac (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P06AtanDown ^ 2) = (q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanDown) := pow_two q11EdgeS000G020082P06AtanDown
  have hBridge8 : (q11EdgeS000G020082P06AtanDown ^ 2) = N3.frac (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P06AtanDown ^ 2)) = N3.frac (-49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P06AtanH3 = N3.frac (62766882813868676083849391957439868836786168375) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5448c12f0fdfa372
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P06AtanH4 = N3.frac (830690526255305823039407) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c0ca08fe747d3995
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-49552747750192730121 : Int) * (830690526255305823039407 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-4573666456222668959312956905416737722097583 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P06AtanDown ^ 2)) * q11EdgeS000G020082P06AtanH4) = N3.frac (-4573666456222668959312956905416737722097583) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-4573666456222668959312956905416737722097583 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62766882813868676083849391957439868836786168375 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082P06AtanDown ^ 2)) * q11EdgeS000G020082P06AtanH4)) = N3.frac (62766882813868676083849391957439868836786168375) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62766882813868676083849391957439868836786168375 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62766882813868676083849391957439868836786168375 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082P06AtanDown ^ 2)) * q11EdgeS000G020082P06AtanH4)) = q11EdgeS000G020082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P06AtanDown ^ 2) 3 2 q11EdgeS000G020082P06AtanH4 q11EdgeS000G020082P06AtanH3 q11EdgeS000G020082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d1fc674a3b315af1 : q11EdgeS000G020082P06AtanH2 = N3.frac (33199102936373880518147117804712796756642361504895252595050987626417237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G020082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P06AtanH2_exact : hsum (-q11EdgeS000G020082P06AtanDown ^ 2) 2 4 = q11EdgeS000G020082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G020082P06AtanDown = N3.frac (7039371261) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7039371261 : Int) * (7039371261 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (49552747750192730121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanDown) = N3.frac (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P06AtanDown ^ 2) = (q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanDown) := pow_two q11EdgeS000G020082P06AtanDown
  have hBridge8 : (q11EdgeS000G020082P06AtanDown ^ 2) = N3.frac (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P06AtanDown ^ 2)) = N3.frac (-49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P06AtanH2 = N3.frac (33199102936373880518147117804712796756642361504895252595050987626417237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d1fc674a3b315af1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P06AtanH3 = N3.frac (62766882813868676083849391957439868836786168375) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5448c12f0fdfa372
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-49552747750192730121 : Int) * (62766882813868676083849391957439868836786168375 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-3110271511141541776528956499077646655720084734946540333732040123375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P06AtanDown ^ 2)) * q11EdgeS000G020082P06AtanH3) = N3.frac (-3110271511141541776528956499077646655720084734946540333732040123375) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-3110271511141541776528956499077646655720084734946540333732040123375 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33199102936373880518147117804712796756642361504895252595050987626417237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082P06AtanDown ^ 2)) * q11EdgeS000G020082P06AtanH3)) = N3.frac (33199102936373880518147117804712796756642361504895252595050987626417237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33199102936373880518147117804712796756642361504895252595050987626417237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33199102936373880518147117804712796756642361504895252595050987626417237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082P06AtanDown ^ 2)) * q11EdgeS000G020082P06AtanH3)) = q11EdgeS000G020082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P06AtanDown ^ 2) 2 3 q11EdgeS000G020082P06AtanH3 q11EdgeS000G020082P06AtanH2 q11EdgeS000G020082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f332c0065a9a5ed9 : q11EdgeS000G020082P06AtanH1 = N3.frac (12543206293900417838409234233943989565030277643097250681122920191945893223575675983149077349129) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G020082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P06AtanH1_exact : hsum (-q11EdgeS000G020082P06AtanDown ^ 2) 1 5 = q11EdgeS000G020082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G020082P06AtanDown = N3.frac (7039371261) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7039371261 : Int) * (7039371261 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (49552747750192730121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanDown) = N3.frac (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P06AtanDown ^ 2) = (q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanDown) := pow_two q11EdgeS000G020082P06AtanDown
  have hBridge8 : (q11EdgeS000G020082P06AtanDown ^ 2) = N3.frac (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P06AtanDown ^ 2)) = N3.frac (-49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P06AtanH1 = N3.frac (12543206293900417838409234233943989565030277643097250681122920191945893223575675983149077349129) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f332c0065a9a5ed9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P06AtanH2 = N3.frac (33199102936373880518147117804712796756642361504895252595050987626417237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d1fc674a3b315af1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-49552747750192730121 : Int) * (33199102936373880518147117804712796756642361504895252595050987626417237 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-1645106773338817668130402219259969015589220628305540931901658692365194322159375646883495677 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P06AtanDown ^ 2)) * q11EdgeS000G020082P06AtanH2) = N3.frac (-1645106773338817668130402219259969015589220628305540931901658692365194322159375646883495677) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-1645106773338817668130402219259969015589220628305540931901658692365194322159375646883495677 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12543206293900417838409234233943989565030277643097250681122920191945893223575675983149077349129 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082P06AtanDown ^ 2)) * q11EdgeS000G020082P06AtanH2)) = N3.frac (12543206293900417838409234233943989565030277643097250681122920191945893223575675983149077349129) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12543206293900417838409234233943989565030277643097250681122920191945893223575675983149077349129 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12543206293900417838409234233943989565030277643097250681122920191945893223575675983149077349129 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082P06AtanDown ^ 2)) * q11EdgeS000G020082P06AtanH2)) = q11EdgeS000G020082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P06AtanDown ^ 2) 1 4 q11EdgeS000G020082P06AtanH2 q11EdgeS000G020082P06AtanH1 q11EdgeS000G020082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d3832589d0edc165 : q11EdgeS000G020082P06AtanH0 = N3.frac (947903590654922063637986720931586627793829225216715825909339470880011541266191381370404064324631110228626724019619557) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G020082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P06AtanH0_exact : hsum (-q11EdgeS000G020082P06AtanDown ^ 2) 0 6 = q11EdgeS000G020082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G020082P06AtanDown = N3.frac (7039371261) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7039371261 : Int) * (7039371261 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (49552747750192730121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanDown) = N3.frac (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082P06AtanDown ^ 2) = (q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanDown) := pow_two q11EdgeS000G020082P06AtanDown
  have hBridge8 : (q11EdgeS000G020082P06AtanDown ^ 2) = N3.frac (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082P06AtanDown ^ 2)) = N3.frac (-49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082P06AtanH0 = N3.frac (947903590654922063637986720931586627793829225216715825909339470880011541266191381370404064324631110228626724019619557) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d3832589d0edc165
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082P06AtanH1 = N3.frac (12543206293900417838409234233943989565030277643097250681122920191945893223575675983149077349129) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f332c0065a9a5ed9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-49552747750192730121 : Int) * (12543206293900417838409234233943989565030277643097250681122920191945893223575675983149077349129 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-207183445820092407477681478119079390902000978858984538166339159651138860460248966751717433537172378282761997138203 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082P06AtanDown ^ 2)) * q11EdgeS000G020082P06AtanH1) = N3.frac (-207183445820092407477681478119079390902000978858984538166339159651138860460248966751717433537172378282761997138203) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-207183445820092407477681478119079390902000978858984538166339159651138860460248966751717433537172378282761997138203 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947903590654922063637986720931586627793829225216715825909339470880011541266191381370404064324631110228626724019619557 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082P06AtanDown ^ 2)) * q11EdgeS000G020082P06AtanH1)) = N3.frac (947903590654922063637986720931586627793829225216715825909339470880011541266191381370404064324631110228626724019619557) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947903590654922063637986720931586627793829225216715825909339470880011541266191381370404064324631110228626724019619557 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947903590654922063637986720931586627793829225216715825909339470880011541266191381370404064324631110228626724019619557 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082P06AtanDown ^ 2)) * q11EdgeS000G020082P06AtanH1)) = q11EdgeS000G020082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082P06AtanDown ^ 2) 0 5 q11EdgeS000G020082P06AtanH1 q11EdgeS000G020082P06AtanH0 q11EdgeS000G020082P06AtanH1_exact hBridge33
theorem q11EdgeS000G020082P06AtanP0_exact : (q11EdgeS000G020082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G020082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G020082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ad1e43df01428383 : q11EdgeS000G020082P06AtanP1 = N3.frac (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G020082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P06AtanP1_exact : (q11EdgeS000G020082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G020082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G020082P06AtanP1 = N3.frac (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ad1e43df01428383
  have hBridge2 : q11EdgeS000G020082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082P06AtanDown = N3.frac (7039371261) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7039371261 : Int) * (7039371261 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (49552747750192730121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanDown) = N3.frac (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P06AtanDown ^ 2) = (q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanDown) := pow_two q11EdgeS000G020082P06AtanDown
  have hBridge10 : (q11EdgeS000G020082P06AtanDown ^ 2) = N3.frac (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (49552747750192730121 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (49552747750192730121 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P06AtanP0 * (q11EdgeS000G020082P06AtanDown ^ 2)) = N3.frac (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49552747750192730121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (49552747750192730121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P06AtanP0 * (q11EdgeS000G020082P06AtanDown ^ 2)) = q11EdgeS000G020082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P06AtanDown ^ 2) 0 q11EdgeS000G020082P06AtanP0 q11EdgeS000G020082P06AtanP1 q11EdgeS000G020082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c0eb5536c8573660 : q11EdgeS000G020082P06AtanP2 = N3.frac (2455474809594230676639517100399540674641) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G020082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P06AtanP2_exact : (q11EdgeS000G020082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G020082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G020082P06AtanP2 = N3.frac (2455474809594230676639517100399540674641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c0eb5536c8573660
  have hBridge2 : q11EdgeS000G020082P06AtanP1 = N3.frac (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ad1e43df01428383
  have hBridge3 : q11EdgeS000G020082P06AtanDown = N3.frac (7039371261) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7039371261 : Int) * (7039371261 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (49552747750192730121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanDown) = N3.frac (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P06AtanDown ^ 2) = (q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanDown) := pow_two q11EdgeS000G020082P06AtanDown
  have hBridge10 : (q11EdgeS000G020082P06AtanDown ^ 2) = N3.frac (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49552747750192730121 : Int) * (49552747750192730121 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (2455474809594230676639517100399540674641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P06AtanP1 * (q11EdgeS000G020082P06AtanDown ^ 2)) = N3.frac (2455474809594230676639517100399540674641) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2455474809594230676639517100399540674641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (2455474809594230676639517100399540674641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P06AtanP1 * (q11EdgeS000G020082P06AtanDown ^ 2)) = q11EdgeS000G020082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P06AtanDown ^ 2) 1 q11EdgeS000G020082P06AtanP1 q11EdgeS000G020082P06AtanP2 q11EdgeS000G020082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_230d972774426a86 : q11EdgeS000G020082P06AtanP3 = N3.frac (121675523846775436531995356597120509270491867430317981561561) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G020082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P06AtanP3_exact : (q11EdgeS000G020082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G020082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G020082P06AtanP3 = N3.frac (121675523846775436531995356597120509270491867430317981561561) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_230d972774426a86
  have hBridge2 : q11EdgeS000G020082P06AtanP2 = N3.frac (2455474809594230676639517100399540674641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c0eb5536c8573660
  have hBridge3 : q11EdgeS000G020082P06AtanDown = N3.frac (7039371261) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7039371261 : Int) * (7039371261 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (49552747750192730121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanDown) = N3.frac (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P06AtanDown ^ 2) = (q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanDown) := pow_two q11EdgeS000G020082P06AtanDown
  have hBridge10 : (q11EdgeS000G020082P06AtanDown ^ 2) = N3.frac (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2455474809594230676639517100399540674641 : Int) * (49552747750192730121 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (121675523846775436531995356597120509270491867430317981561561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P06AtanP2 * (q11EdgeS000G020082P06AtanDown ^ 2)) = N3.frac (121675523846775436531995356597120509270491867430317981561561) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (121675523846775436531995356597120509270491867430317981561561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (121675523846775436531995356597120509270491867430317981561561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P06AtanP2 * (q11EdgeS000G020082P06AtanDown ^ 2)) = q11EdgeS000G020082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P06AtanDown ^ 2) 2 q11EdgeS000G020082P06AtanP2 q11EdgeS000G020082P06AtanP3 q11EdgeS000G020082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e151dc48c94c0a94 : q11EdgeS000G020082P06AtanP4 = N3.frac (6029356540551823395799828124971050257680621209204271161948544472892585420478881) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G020082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P06AtanP4_exact : (q11EdgeS000G020082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G020082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G020082P06AtanP4 = N3.frac (6029356540551823395799828124971050257680621209204271161948544472892585420478881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e151dc48c94c0a94
  have hBridge2 : q11EdgeS000G020082P06AtanP3 = N3.frac (121675523846775436531995356597120509270491867430317981561561) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_230d972774426a86
  have hBridge3 : q11EdgeS000G020082P06AtanDown = N3.frac (7039371261) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7039371261 : Int) * (7039371261 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (49552747750192730121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanDown) = N3.frac (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P06AtanDown ^ 2) = (q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanDown) := pow_two q11EdgeS000G020082P06AtanDown
  have hBridge10 : (q11EdgeS000G020082P06AtanDown ^ 2) = N3.frac (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (121675523846775436531995356597120509270491867430317981561561 : Int) * (49552747750192730121 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (6029356540551823395799828124971050257680621209204271161948544472892585420478881 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P06AtanP3 * (q11EdgeS000G020082P06AtanDown ^ 2)) = N3.frac (6029356540551823395799828124971050257680621209204271161948544472892585420478881) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6029356540551823395799828124971050257680621209204271161948544472892585420478881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (6029356540551823395799828124971050257680621209204271161948544472892585420478881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P06AtanP3 * (q11EdgeS000G020082P06AtanDown ^ 2)) = q11EdgeS000G020082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P06AtanDown ^ 2) 3 q11EdgeS000G020082P06AtanP3 q11EdgeS000G020082P06AtanP4 q11EdgeS000G020082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9cc4160c2217c019 : q11EdgeS000G020082P06AtanP5 = N3.frac (298771183749939189150229986899889061237725196480659094415640728239662151758352143603359480613074601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G020082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P06AtanP5_exact : (q11EdgeS000G020082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G020082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G020082P06AtanP5 = N3.frac (298771183749939189150229986899889061237725196480659094415640728239662151758352143603359480613074601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9cc4160c2217c019
  have hBridge2 : q11EdgeS000G020082P06AtanP4 = N3.frac (6029356540551823395799828124971050257680621209204271161948544472892585420478881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e151dc48c94c0a94
  have hBridge3 : q11EdgeS000G020082P06AtanDown = N3.frac (7039371261) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7039371261 : Int) * (7039371261 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (49552747750192730121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanDown) = N3.frac (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P06AtanDown ^ 2) = (q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanDown) := pow_two q11EdgeS000G020082P06AtanDown
  have hBridge10 : (q11EdgeS000G020082P06AtanDown ^ 2) = N3.frac (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6029356540551823395799828124971050257680621209204271161948544472892585420478881 : Int) * (49552747750192730121 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (298771183749939189150229986899889061237725196480659094415640728239662151758352143603359480613074601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P06AtanP4 * (q11EdgeS000G020082P06AtanDown ^ 2)) = N3.frac (298771183749939189150229986899889061237725196480659094415640728239662151758352143603359480613074601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (298771183749939189150229986899889061237725196480659094415640728239662151758352143603359480613074601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (298771183749939189150229986899889061237725196480659094415640728239662151758352143603359480613074601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P06AtanP4 * (q11EdgeS000G020082P06AtanDown ^ 2)) = q11EdgeS000G020082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P06AtanDown ^ 2) 4 q11EdgeS000G020082P06AtanP4 q11EdgeS000G020082P06AtanP5 q11EdgeS000G020082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0a9ad5f8b75e6444 : q11EdgeS000G020082P06AtanP6 = N3.frac (14804933103387217924196322409003572867050343478684211046204144862512757013150000931156555966787985903989952772032756721) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G020082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P06AtanP6_exact : (q11EdgeS000G020082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G020082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G020082P06AtanP6 = N3.frac (14804933103387217924196322409003572867050343478684211046204144862512757013150000931156555966787985903989952772032756721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0a9ad5f8b75e6444
  have hBridge2 : q11EdgeS000G020082P06AtanP5 = N3.frac (298771183749939189150229986899889061237725196480659094415640728239662151758352143603359480613074601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9cc4160c2217c019
  have hBridge3 : q11EdgeS000G020082P06AtanDown = N3.frac (7039371261) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7039371261 : Int) * (7039371261 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (49552747750192730121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanDown) = N3.frac (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082P06AtanDown ^ 2) = (q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanDown) := pow_two q11EdgeS000G020082P06AtanDown
  have hBridge10 : (q11EdgeS000G020082P06AtanDown ^ 2) = N3.frac (49552747750192730121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (298771183749939189150229986899889061237725196480659094415640728239662151758352143603359480613074601 : Int) * (49552747750192730121 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (14804933103387217924196322409003572867050343478684211046204144862512757013150000931156555966787985903989952772032756721 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082P06AtanP5 * (q11EdgeS000G020082P06AtanDown ^ 2)) = N3.frac (14804933103387217924196322409003572867050343478684211046204144862512757013150000931156555966787985903989952772032756721) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14804933103387217924196322409003572867050343478684211046204144862512757013150000931156555966787985903989952772032756721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (14804933103387217924196322409003572867050343478684211046204144862512757013150000931156555966787985903989952772032756721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082P06AtanP5 * (q11EdgeS000G020082P06AtanDown ^ 2)) = q11EdgeS000G020082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082P06AtanDown ^ 2) 5 q11EdgeS000G020082P06AtanP5 q11EdgeS000G020082P06AtanP6 q11EdgeS000G020082P06AtanP5_exact hBridge19
def q11EdgeS000G020082P06AtanSeries : QI := ⟨((504170823834680243315053297914143625449362367343278583919537506590930732095964850058728647601836015723433985479512936523978495946665267363467908354527 : Rat) / (385 * 2 ^ 494)), ((504170823852589549487869929687197338935719367126339163172619780713766794375044518608063917465860141908437901170664430610858231775383705917101376269857 : Rat) / (385 * 2 ^ 494))⟩
def q11EdgeS000G020082P06AtanShifted : QI := ⟨((504170823834680243315053297914143625449362367343278583919537506590930732095964850058728647601836015723433985479512936523978495946665267363467908354527 : Rat) / (385 * 2 ^ 494)), ((504170823852589549487869929687197338935719367126339163172619780713766794375044518608063917465860141908437901170664430610858231775383705917101376269857 : Rat) / (385 * 2 ^ 494))⟩
def q11EdgeS000G020082P06AtanPositive : QI := ⟨((580351828142100875074956448274688463168632427643194254456017889397626977154247483562070276143750861089087921472728241426537652594063138768621445247957493060253749539 : Rat) / (7343292236328125 * 2 ^ 494)), ((580351828142442467983267797831633879727286210890816805611172088247571570972916932256878316652192947843526365113187141497942753404586032794699814020652542519480970973 : Rat) / (7343292236328125 * 2 ^ 494))⟩
def q11EdgeS000G020082P06AtanValue : QI := ⟨((1698957494175 : Rat) / 1099511627776), ((1698957494177 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2cc64fd22689332c : q11EdgeS000G020082P06AtanSeries.lo = N3.frac (504170823834680243315053297914143625449362367343278583919537506590930732095964850058728647601836015723433985479512936523978495946665267363467908354527) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G020082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_31ad4c893b6fd6dc : q11EdgeS000G020082P06AtanSeries.hi = N3.frac (504170823852589549487869929687197338935719367126339163172619780713766794375044518608063917465860141908437901170664430610858231775383705917101376269857) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G020082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P06AtanSeries_exact : atser q11EdgeS000G020082P06AtanRatio = q11EdgeS000G020082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G020082P06AtanRatio q11EdgeS000G020082P06AtanDown q11EdgeS000G020082P06AtanUp q11EdgeS000G020082P06AtanH0 q11EdgeS000G020082P06AtanP6 q11EdgeS000G020082P06AtanSeries
    q11EdgeS000G020082P06AtanDown_exact q11EdgeS000G020082P06AtanUp_exact q11EdgeS000G020082P06AtanH0_exact q11EdgeS000G020082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P06AtanDown = N3.frac (7039371261) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G020082P06AtanUp = N3.frac (28157485045) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G020082P06AtanH0 = N3.frac (947903590654922063637986720931586627793829225216715825909339470880011541266191381370404064324631110228626724019619557) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d3832589d0edc165
  have hBridge7 : q11EdgeS000G020082P06AtanP6 = N3.frac (14804933103387217924196322409003572867050343478684211046204144862512757013150000931156555966787985903989952772032756721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0a9ad5f8b75e6444
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (7039371261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7039371261 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G020082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (7039371261 : Int) * (947903590654922063637986720931586627793829225216715825909339470880011541266191381370404064324631110228626724019619557 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (6672645294254966542968056831225438054823785281132445881710083462805699622937543160944713166364403611769918100560288309699351377 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanH0) = N3.frac (6672645294254966542968056831225438054823785281132445881710083462805699622937543160944713166364403611769918100560288309699351377) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7039371261 : Int) * (14804933103387217924196322409003572867050343478684211046204144862512757013150000931156555966787985903989952772032756721 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (104217420609011523610331668487830038486633561724028401333108200484253097964244315636906699564345418452619978776194672212411995181 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanP6) = N3.frac (104217420609011523610331668487830038486633561724028401333108200484253097964244315636906699564345418452619978776194672212411995181) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (104217420609011523610331668487830038486633561724028401333108200484253097964244315636906699564345418452619978776194672212411995181 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (8016724662231655662333205268294618345125658594156030871777553883404084458788024279762053812641955265586152213553436324031691937 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanP6) / (13 : Rat)) = N3.frac (8016724662231655662333205268294618345125658594156030871777553883404084458788024279762053812641955265586152213553436324031691937) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((6672645294254966542968056831225438054823785281132445881710083462805699622937543160944713166364403611769918100560288309699351377 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (8016724662231655662333205268294618345125658594156030871777553883404084458788024279762053812641955265586152213553436324031691937 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (504170823834680243315053297914143625449362367343278583919537506590930732095964850058728647601836015723433985479512936523978495946665267363467908354527 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanH0) - ((q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanP6) / (13 : Rat))) = N3.frac (504170823834680243315053297914143625449362367343278583919537506590930732095964850058728647601836015723433985479512936523978495946665267363467908354527) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((6672645294254966542968056831225438054823785281132445881710083462805699622937543160944713166364403611769918100560288309699351377 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (8016724662231655662333205268294618345125658594156030871777553883404084458788024279762053812641955265586152213553436324031691937 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (504170823834680243321226175904062000309358935399865440045284263708430875867233566548949792635102794418850766915247242078479833151101413332972311146017 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanH0) + ((q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanP6) / (13 : Rat))) = N3.frac (504170823834680243321226175904062000309358935399865440045284263708430875867233566548949792635102794418850766915247242078479833151101413332972311146017) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((28157485045 : Int) * 274877906944 - (7039371261 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G020082P06AtanUp - q11EdgeS000G020082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((504170823834680243321226175904062000309358935399865440045284263708430875867233566548949792635102794418850766915247242078479833151101413332972311146017 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 494 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (504170823852589549487869929687197338935719367126339163172619780713766794375044518608063917465860141908437901170664430610858231775383705917101376269857 : Int) * ((385 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanH0) + ((q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G020082P06AtanUp - q11EdgeS000G020082P06AtanDown)) = N3.frac (504170823852589549487869929687197338935719367126339163172619780713766794375044518608063917465860141908437901170664430610858231775383705917101376269857) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G020082P06AtanSeries.lo = N3.frac (504170823834680243315053297914143625449362367343278583919537506590930732095964850058728647601836015723433985479512936523978495946665267363467908354527) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2cc64fd22689332c
  have hBridge52 : q11EdgeS000G020082P06AtanSeries.hi = N3.frac (504170823852589549487869929687197338935719367126339163172619780713766794375044518608063917465860141908437901170664430610858231775383705917101376269857) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_31ad4c893b6fd6dc
  have hInt53 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (504170823834680243315053297914143625449362367343278583919537506590930732095964850058728647601836015723433985479512936523978495946665267363467908354527 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (504170823834680243315053297914143625449362367343278583919537506590930732095964850058728647601836015723433985479512936523978495946665267363467908354527 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanH0) - ((q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanP6) / (13 : Rat))) = q11EdgeS000G020082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (504170823852589549487869929687197338935719367126339163172619780713766794375044518608063917465860141908437901170664430610858231775383705917101376269857 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (504170823852589549487869929687197338935719367126339163172619780713766794375044518608063917465860141908437901170664430610858231775383705917101376269857 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanH0) + ((q11EdgeS000G020082P06AtanDown * q11EdgeS000G020082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G020082P06AtanUp - q11EdgeS000G020082P06AtanDown)) = q11EdgeS000G020082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5886460a528addd0 : q11EdgeS000G020082P06AtanShifted.lo = N3.frac (504170823834680243315053297914143625449362367343278583919537506590930732095964850058728647601836015723433985479512936523978495946665267363467908354527) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G020082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_32ba805ca57bdf9d : q11EdgeS000G020082P06AtanShifted.hi = N3.frac (504170823852589549487869929687197338935719367126339163172619780713766794375044518608063917465860141908437901170664430610858231775383705917101376269857) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G020082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P06AtanShifted_exact : atanS q11EdgeS000G020082P06AtanReduced = q11EdgeS000G020082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G020082P06AtanReduced q11EdgeS000G020082P06AtanRatio q11EdgeS000G020082P06AtanIndex q11EdgeS000G020082P06AtanSeries q11EdgeS000G020082P06AtanShifted
    q11EdgeS000G020082P06AtanIndex_exact q11EdgeS000G020082P06AtanRatio_exact q11EdgeS000G020082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P06AtanSeries.lo = N3.frac (504170823834680243315053297914143625449362367343278583919537506590930732095964850058728647601836015723433985479512936523978495946665267363467908354527) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2cc64fd22689332c
  have hBridge5 : q11EdgeS000G020082P06AtanSeries.hi = N3.frac (504170823852589549487869929687197338935719367126339163172619780713766794375044518608063917465860141908437901170664430610858231775383705917101376269857) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_31ad4c893b6fd6dc
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 494 : Nat) : Int) + (504170823834680243315053297914143625449362367343278583919537506590930732095964850058728647601836015723433985479512936523978495946665267363467908354527 : Int) * 1) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (504170823834680243315053297914143625449362367343278583919537506590930732095964850058728647601836015723433985479512936523978495946665267363467908354527 : Int) * 1 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G020082P06AtanSeries.lo) = N3.frac (504170823834680243315053297914143625449362367343278583919537506590930732095964850058728647601836015723433985479512936523978495946665267363467908354527) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 494 : Nat) : Int) + (504170823852589549487869929687197338935719367126339163172619780713766794375044518608063917465860141908437901170664430610858231775383705917101376269857 : Int) * 1) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (504170823852589549487869929687197338935719367126339163172619780713766794375044518608063917465860141908437901170664430610858231775383705917101376269857 : Int) * 1 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G020082P06AtanSeries.hi) = N3.frac (504170823852589549487869929687197338935719367126339163172619780713766794375044518608063917465860141908437901170664430610858231775383705917101376269857) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G020082P06AtanShifted.lo = N3.frac (504170823834680243315053297914143625449362367343278583919537506590930732095964850058728647601836015723433985479512936523978495946665267363467908354527) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5886460a528addd0
  have hBridge17 : q11EdgeS000G020082P06AtanShifted.hi = N3.frac (504170823852589549487869929687197338935719367126339163172619780713766794375044518608063917465860141908437901170664430610858231775383705917101376269857) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_32ba805ca57bdf9d
  have hInt18 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (504170823834680243315053297914143625449362367343278583919537506590930732095964850058728647601836015723433985479512936523978495946665267363467908354527 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (504170823834680243315053297914143625449362367343278583919537506590930732095964850058728647601836015723433985479512936523978495946665267363467908354527 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G020082P06AtanSeries.lo) = q11EdgeS000G020082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (504170823852589549487869929687197338935719367126339163172619780713766794375044518608063917465860141908437901170664430610858231775383705917101376269857 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (504170823852589549487869929687197338935719367126339163172619780713766794375044518608063917465860141908437901170664430610858231775383705917101376269857 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G020082P06AtanSeries.hi) = q11EdgeS000G020082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G020082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b71818dc88989495 : q11EdgeS000G020082P06AtanPositive.lo = N3.frac (580351828142100875074956448274688463168632427643194254456017889397626977154247483562070276143750861089087921472728241426537652594063138768621445247957493060253749539) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G020082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d570ecc76d8d01b5 : q11EdgeS000G020082P06AtanPositive.hi = N3.frac (580351828142442467983267797831633879727286210890816805611172088247571570972916932256878316652192947843526365113187141497942753404586032794699814020652542519480970973) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G020082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082P06AtanPositive_exact : atanP q11EdgeS000G020082P06AtanMagnitude = q11EdgeS000G020082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G020082P06AtanMagnitude q11EdgeS000G020082P06AtanReduced q11EdgeS000G020082P06AtanShifted q11EdgeS000G020082P06AtanPositive
    q11EdgeS000G020082P06AtanReduced_exact q11EdgeS000G020082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P06AtanMagnitude = N3.frac (2343525996802716394483) (60015552850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (60015552850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60015552849999999999 rfl
  have hInt7 : (1 : Int) * 60015552850000000000 < (2343525996802716394483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2283510443952716394482 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G020082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G020082P06AtanShifted.lo = N3.frac (504170823834680243315053297914143625449362367343278583919537506590930732095964850058728647601836015723433985479512936523978495946665267363467908354527) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5886460a528addd0
  have hBridge24 : q11EdgeS000G020082P06AtanShifted.hi = N3.frac (504170823852589549487869929687197338935719367126339163172619780713766794375044518608063917465860141908437901170664430610858231775383705917101376269857) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_32ba805ca57bdf9d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 494 : Nat) : Int) - (504170823852589549487869929687197338935719367126339163172619780713766794375044518608063917465860141908437901170664430610858231775383705917101376269857 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) = (580351828142100875074956448274688463168632427643194254456017889397626977154247483562070276143750861089087921472728241426537652594063138768621445247957493060253749539 : Int) * 100000000000000000000 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082P06AtanShifted.hi) = N3.frac (580351828142100875074956448274688463168632427643194254456017889397626977154247483562070276143750861089087921472728241426537652594063138768621445247957493060253749539) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 494 : Nat) : Int) - (504170823834680243315053297914143625449362367343278583919537506590930732095964850058728647601836015723433985479512936523978495946665267363467908354527 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) = (580351828142442467983267797831633879727286210890816805611172088247571570972916932256878316652192947843526365113187141497942753404586032794699814020652542519480970973 : Int) * 200000000000000000000 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082P06AtanShifted.lo) = N3.frac (580351828142442467983267797831633879727286210890816805611172088247571570972916932256878316652192947843526365113187141497942753404586032794699814020652542519480970973) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G020082P06AtanPositive.lo = N3.frac (580351828142100875074956448274688463168632427643194254456017889397626977154247483562070276143750861089087921472728241426537652594063138768621445247957493060253749539) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b71818dc88989495
  have hBridge46 : q11EdgeS000G020082P06AtanPositive.hi = N3.frac (580351828142442467983267797831633879727286210890816805611172088247571570972916932256878316652192947843526365113187141497942753404586032794699814020652542519480970973) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d570ecc76d8d01b5
  have hInt47 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (580351828142100875074956448274688463168632427643194254456017889397626977154247483562070276143750861089087921472728241426537652594063138768621445247957493060253749539 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) = (580351828142100875074956448274688463168632427643194254456017889397626977154247483562070276143750861089087921472728241426537652594063138768621445247957493060253749539 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082P06AtanShifted.hi) = q11EdgeS000G020082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (580351828142442467983267797831633879727286210890816805611172088247571570972916932256878316652192947843526365113187141497942753404586032794699814020652542519480970973 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) = (580351828142442467983267797831633879727286210890816805611172088247571570972916932256878316652192947843526365113187141497942753404586032794699814020652542519480970973 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082P06AtanShifted.lo) = q11EdgeS000G020082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G020082P06AtanValue_exact : atanI q11EdgeS000G020082P06AtanArgument = q11EdgeS000G020082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G020082P06AtanArgument q11EdgeS000G020082P06AtanMagnitude q11EdgeS000G020082P06AtanPositive q11EdgeS000G020082P06AtanValue
    q11EdgeS000G020082P06AtanMagnitude_exact q11EdgeS000G020082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P06AtanArgument = N3.frac (2343525996802716394483) (60015552850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (60015552850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60015552849999999999 rfl
  have hInt7 : (0 : Int) * 60015552850000000000 ≤ (2343525996802716394483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2343525996802716394483 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G020082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082P06AtanPositive.lo = N3.frac (580351828142100875074956448274688463168632427643194254456017889397626977154247483562070276143750861089087921472728241426537652594063138768621445247957493060253749539) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b71818dc88989495
  have hBridge10 : q11EdgeS000G020082P06AtanPositive.hi = N3.frac (580351828142442467983267797831633879727286210890816805611172088247571570972916932256878316652192947843526365113187141497942753404586032794699814020652542519480970973) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d570ecc76d8d01b5
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1698957494175 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) ≤ (580351828142100875074956448274688463168632427643194254456017889397626977154247483562070276143750861089087921472728241426537652594063138768621445247957493060253749539 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 55185754157698992519633937778714482181323088934910191160367195902872877634337594551579463430843014656283262189487548373729432834305162930842493935823803233299595264 rfl
  have hInt13 : (580351828142100875074956448274688463168632427643194254456017889397626977154247483562070276143750861089087921472728241426537652594063138768621445247957493060253749539 : Int) * 1099511627776 < ((1698957494175 : Int)+1) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 320399618302193822818464478930775838979055125104469150427375125802054659692415456619144864593983363123883415461056685943379151739609208895070542864176196766700404735 rfl
  have hBridge14 : (rdn q11EdgeS000G020082P06AtanPositive.lo) = N3.frac (1698957494175) 1099511627776 := root129_rdn_cert (1698957494175 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1698957494177 : Int)-1) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) < (580351828142442467983267797831633879727286210890816805611172088247571570972916932256878316652192947843526365113187141497942753404586032794699814020652542519480970973 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 55185756351956047953926887857029558835095777544953159356392391174338653216491802670960612604838596789117093676088337744025008588164234113670630507574585180236546047 rfl
  have hInt17 : (580351828142442467983267797831633879727286210890816805611172088247571570972916932256878316652192947843526365113187141497942753404586032794699814020652542519480970973 : Int) * 1099511627776 ≤ (1698957494177 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 320399616107936767384171528852460762325282436494426182231349930530588884110261248499763715419987780991049583974455896573083575985750137712242406292425414819763453952 rfl
  have hBridge18 : (rup q11EdgeS000G020082P06AtanPositive.hi) = N3.frac (1698957494177) 1099511627776 := root129_rup_cert (1698957494177 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G020082P06AtanValue.lo = N3.frac (1698957494175) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G020082P06AtanValue.hi = N3.frac (1698957494177) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1698957494175 : Int) * 1099511627776 = (1698957494175 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G020082P06AtanPositive.lo) = q11EdgeS000G020082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1698957494177 : Int) * 1099511627776 = (1698957494177 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G020082P06AtanPositive.hi) = q11EdgeS000G020082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G020082P06 : EV := ⟨⟨((-957562263257 : Rat) / 1099511627776), ((-957562263255 : Rat) / 1099511627776)⟩, ⟨((374836246643 : Rat) / 1099511627776), ((93709061661 : Rat) / 274877906944)⟩, ⟨((1698957494175 : Rat) / 1099511627776), ((1698957494177 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G020082P06AtU_exact : edge q11EdgeS000G020082P06U q11EdgeS000G020082Y = q11EdgeS000G020082P06 := by
  refine q11Edge082_exact q11EdgeS000G020082P06U q11EdgeS000G020082Y q11EdgeS000G020082P06LogArgument q11EdgeS000G020082P06AtanArgument q11EdgeS000G020082P06LogValue q11EdgeS000G020082P06AtanValue q11EdgeS000G020082P06
    q11EdgeS000G020082P06LogArgument_exact q11EdgeS000G020082P06AtanArgument_exact q11EdgeS000G020082P06LogValue_exact q11EdgeS000G020082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082P06U = N3.frac (7030577990408149183449) (5001236315068554005000) := rfl
  have hBridge5 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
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
  have hInt17 : 0 < (5001236315068554005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5001236315068554004999 rfl
  have hInt18 : (0 : Int) * 5001236315068554005000 ≤ (7030577990408149183449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7030577990408149183449 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G020082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000247263013710801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000247263013710800 rfl
  have hInt22 : (0 : Int) * 1000247263013710801 ≤ (36009331710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36009331710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G020082P06LogValue.lo = N3.frac (374836246643) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G020082P06LogValue.hi = N3.frac (93709061661) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (374836246643 : Int) * (1099511627776 : Int) = (374836246643 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P06LogValue.lo) = N3.frac (374836246643) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (93709061661 : Int) * (274877906944 : Int) = (93709061661 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P06LogValue.hi) = N3.frac (93709061661) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G020082P06AtanValue.lo = N3.frac (1698957494175) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G020082P06AtanValue.hi = N3.frac (1698957494177) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((374836246643 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-724675381133 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P06LogValue.lo) - (1 : Rat)) = N3.frac (-724675381133) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5498917481673469811068114042880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7030577990408149183449 : Int) * (-724675381133 : Int) * (5498917481673469811068114042880000 : Int) = (-5094886784784306727745026810467717 : Int) * 5001236315068554005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P06LogValue.lo) - (1 : Rat))) = N3.frac (-5094886784784306727745026810467717) (5498917481673469811068114042880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36009331710000000 : Int) * (1698957494175 : Int) * (8592058565114796579793928192 : Int) = (477955656007327873353515625 : Int) * 1000247263013710801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G020082Y * q11EdgeS000G020082P06AtanValue.lo) = N3.frac (477955656007327873353515625) (8592058565114796579793928192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5498917481673469811068114042880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5498917481673469811068114042880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5094886784784306727745026810467717 : Int) * 8592058565114796579793928192 + (477955656007327873353515625 : Int) * 5498917481673469811068114042880000) * (5498917481673469811068114042880000 : Int) = (-4788995164939616888798776810467717 : Int) * 5498917481673469811068114042880000 * 8592058565114796579793928192 := rfl
  have hBridge57 : ((q11EdgeS000G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P06AtanValue.lo)) = N3.frac (-4788995164939616888798776810467717) (5498917481673469811068114042880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((93709061661 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-181168845283 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P06LogValue.hi) - (1 : Rat)) = N3.frac (-181168845283) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1374729370418367452767028510720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7030577990408149183449 : Int) * (-181168845283 : Int) * (1374729370418367452767028510720000 : Int) = (-1273721696194319037438654665321067 : Int) * 5001236315068554005000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P06LogValue.hi) - (1 : Rat))) = N3.frac (-1273721696194319037438654665321067) (1374729370418367452767028510720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36009331710000000 : Int) * (1698957494177 : Int) * (8592058565114796579793928192 : Int) = (477955656007890519161484375 : Int) * 1000247263013710801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G020082Y * q11EdgeS000G020082P06AtanValue.hi) = N3.frac (477955656007890519161484375) (8592058565114796579793928192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374729370418367452767028510720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374729370418367452767028510720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1273721696194319037438654665321067 : Int) * 8592058565114796579793928192 + (477955656007890519161484375 : Int) * 1374729370418367452767028510720000) * (1374729370418367452767028510720000 : Int) = (-1197248791233056554372817165321067 : Int) * 1374729370418367452767028510720000 * 8592058565114796579793928192 := rfl
  have hBridge77 : ((q11EdgeS000G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P06AtanValue.hi)) = N3.frac (-1197248791233056554372817165321067) (1374729370418367452767028510720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5498917481673469811068114042880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-957562263257 : Int) * 5498917481673469811068114042880000 ≤ (-4788995164939616888798776810467717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 578801985683599291676191891652608 rfl
  have hInt80 : (-4788995164939616888798776810467717 : Int) * 1099511627776 < ((-957562263257 : Int)+1) * 5498917481673469811068114042880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4920115495989870519391922151227391 rfl
  have hBridge81 : (rdn ((q11EdgeS000G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P06AtanValue.lo))) = N3.frac (-957562263257) 1099511627776 := root129_rdn_cert (-957562263257 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374729370418367452767028510720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-957562263255 : Int)-1) * 1374729370418367452767028510720000 < (-1197248791233056554372817165321067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 801503385921448209921783269163007 rfl
  have hInt84 : (-1197248791233056554372817165321067 : Int) * 1099511627776 ≤ (-957562263255 : Int) * 1374729370418367452767028510720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 573225984496919242845245241556992 rfl
  have hBridge85 : (rup ((q11EdgeS000G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P06AtanValue.hi))) = N3.frac (-957562263255) 1099511627776 := root129_rup_cert (-957562263255 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G020082P06.g.lo = N3.frac (-957562263257) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-957562263257 : Int) * 1099511627776 = (-957562263257 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P06AtanValue.lo))) = q11EdgeS000G020082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G020082P06.g.hi = N3.frac (-957562263255) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-957562263255 : Int) * 1099511627776 = (-957562263255 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082P06AtanValue.hi))) = q11EdgeS000G020082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G020082P06.l.lo = N3.frac (374836246643) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (374836246643 : Int) * 1099511627776 = (374836246643 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P06LogValue.lo) = q11EdgeS000G020082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G020082P06.l.hi = N3.frac (93709061661) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (93709061661 : Int) * 274877906944 = (93709061661 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082P06LogValue.hi) = q11EdgeS000G020082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G020082P06.a.lo = N3.frac (1698957494175) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1698957494175 : Int) * 1099511627776 = (1698957494175 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G020082P06AtanValue.lo = q11EdgeS000G020082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G020082P06.a.hi = N3.frac (1698957494177) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1698957494177 : Int) * 1099511627776 = (1698957494177 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G020082P06AtanValue.hi = q11EdgeS000G020082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G020082P06_exact : edge (q11EdgeS000G020082X - pinnedEdge 6) q11EdgeS000G020082Y = q11EdgeS000G020082P06 := by
  rw [q11EdgeS000G020082P06U_exact]
  exact q11EdgeS000G020082P06AtU_exact

end Li2Lean.P0.Q11Data
end
