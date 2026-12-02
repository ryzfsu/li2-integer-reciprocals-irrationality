/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G001.Coordinates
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
def q11EdgeS004G001082P07U : Rat := ((746877042924494322763 : Rat) / 667344696577404075625)
def q11EdgeS004G001082P07LogArgument : Rat := ((696612706823614880732399229413018019954169 : Rat) / 445348944049987510967648736548360719140625)
def q11EdgeS004G001082P07AtanArgument : Rat := ((746877042924494322763 : Rat) / 372541795743750000000)
theorem q11EdgeS004G001082P07U_exact : q11EdgeS004G001082X - pinnedEdge 7 = q11EdgeS004G001082P07U := by
  have hBridge1 : q11EdgeS004G001082X = N3.frac (11981118612592591262729) (5338757572619232605000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (667344696577404075625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11981118612592591262729 : Int) * 32 - (36 : Int) * 5338757572619232605000) * (667344696577404075625 : Int) = (746877042924494322763 : Int) * 5338757572619232605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G001082X - pinnedEdge 7) = N3.frac (746877042924494322763) (667344696577404075625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G001082P07U = N3.frac (746877042924494322763) (667344696577404075625) := rfl
  have hInt9 : (667344696577404075625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (667344696577404075625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (746877042924494322763 : Int) * 667344696577404075625 = (746877042924494322763 : Int) * 667344696577404075625 := rfl
  have hBridge12 : (q11EdgeS004G001082X - pinnedEdge 7) = q11EdgeS004G001082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G001082P07LogArgument_exact : q11EdgeS004G001082P07U ^ 2 + q11EdgeS004G001082Y ^ 2 = q11EdgeS004G001082P07LogArgument := by
  have hBridge1 : q11EdgeS004G001082P07U = N3.frac (746877042924494322763) (667344696577404075625) := rfl
  have hInt2 : (667344696577404075625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (667344696577404075625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (445348944049987510967648736548360719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (746877042924494322763 : Int) * (746877042924494322763 : Int) * (445348944049987510967648736548360719140625 : Int) = (557825317247636935116735166913018019954169 : Int) * 667344696577404075625 * 667344696577404075625 := rfl
  have hBridge6 : (q11EdgeS004G001082P07U * q11EdgeS004G001082P07U) = N3.frac (557825317247636935116735166913018019954169) (445348944049987510967648736548360719140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P07U ^ 2) = (q11EdgeS004G001082P07U * q11EdgeS004G001082P07U) := pow_two q11EdgeS004G001082P07U
  have hBridge8 : (q11EdgeS004G001082P07U ^ 2) = N3.frac (557825317247636935116735166913018019954169) (445348944049987510967648736548360719140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
  have hInt10 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1140093296767968028077180765563803441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (596066873190000000 : Int) * (596066873190000000 : Int) * (1140093296767968028077180765563803441 : Int) = (355295717314503540776100000000000000 : Int) * 1067751514523846521 * 1067751514523846521 := rfl
  have hBridge14 : (q11EdgeS004G001082Y * q11EdgeS004G001082Y) = N3.frac (355295717314503540776100000000000000) (1140093296767968028077180765563803441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G001082Y ^ 2) = (q11EdgeS004G001082Y * q11EdgeS004G001082Y) := pow_two q11EdgeS004G001082Y
  have hBridge16 : (q11EdgeS004G001082Y ^ 2) = N3.frac (355295717314503540776100000000000000) (1140093296767968028077180765563803441) := hBridge15.trans hBridge14
  have hInt17 : (445348944049987510967648736548360719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1140093296767968028077180765563803441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (445348944049987510967648736548360719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((557825317247636935116735166913018019954169 : Int) * 1140093296767968028077180765563803441 + (355295717314503540776100000000000000 : Int) * 445348944049987510967648736548360719140625) * (445348944049987510967648736548360719140625 : Int) = (696612706823614880732399229413018019954169 : Int) * 445348944049987510967648736548360719140625 * 1140093296767968028077180765563803441 := rfl
  have hBridge21 : ((q11EdgeS004G001082P07U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = N3.frac (696612706823614880732399229413018019954169) (445348944049987510967648736548360719140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G001082P07LogArgument = N3.frac (696612706823614880732399229413018019954169) (445348944049987510967648736548360719140625) := rfl
  have hInt23 : (445348944049987510967648736548360719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (445348944049987510967648736548360719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (696612706823614880732399229413018019954169 : Int) * 445348944049987510967648736548360719140625 = (696612706823614880732399229413018019954169 : Int) * 445348944049987510967648736548360719140625 := rfl
  have hBridge26 : ((q11EdgeS004G001082P07U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = q11EdgeS004G001082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G001082P07AtanArgument_exact : q11EdgeS004G001082P07U / q11EdgeS004G001082Y = q11EdgeS004G001082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G001082P07U = N3.frac (746877042924494322763) (667344696577404075625) := rfl
  have hBridge2 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
  have hInt3 : (667344696577404075625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (372541795743750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (596066873190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (746877042924494322763 : Int) * 1067751514523846521 * (372541795743750000000 : Int) = (746877042924494322763 : Int) * 667344696577404075625 * (596066873190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G001082P07U / q11EdgeS004G001082Y) = N3.frac (746877042924494322763) (372541795743750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G001082P07AtanArgument = N3.frac (746877042924494322763) (372541795743750000000) := rfl
  have hInt10 : (372541795743750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (372541795743750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (746877042924494322763 : Int) * 372541795743750000000 = (746877042924494322763 : Int) * 372541795743750000000 := rfl
  have hBridge13 : (q11EdgeS004G001082P07U / q11EdgeS004G001082Y) = q11EdgeS004G001082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G001082P07LogK : Int := 1
def q11EdgeS004G001082P07LogDown : Rat := ((859925437617 : Rat) / 1099511627776)
def q11EdgeS004G001082P07LogUp : Rat := ((429962718809 : Rat) / 549755813888)
def q11EdgeS004G001082P07LogY : Rat := ((-239586190159 : Rat) / 1959437065393)
theorem q11EdgeS004G001082P07LogK_exact : logRed q11EdgeS004G001082P07LogArgument = q11EdgeS004G001082P07LogK := by
  have hBridge1 : q11EdgeS004G001082P07LogArgument = N3.frac (696612706823614880732399229413018019954169) (445348944049987510967648736548360719140625) := rfl
  have hInt2 : (445348944049987510967648736548360719140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (140044061479255714931897074998667654330804 : Int) * 696612706823614880732399229413018019954169 + (-219056256998078752350129892867643349532899 : Int) * 445348944049987510967648736548360719140625 = 1 := rfl
  have hBridge4 : q11EdgeS004G001082P07LogArgument.num = (696612706823614880732399229413018019954169 : Int) ∧ q11EdgeS004G001082P07LogArgument.den = (445348944049987510967648736548360719140625 : Nat) := N3.canonical hInt2 (140044061479255714931897074998667654330804) (-219056256998078752350129892867643349532899) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 696612706823614880732399229413018019954169 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (696612706823614880732399229413018019954169 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 696612706823614880732399229413018019954169 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 445348944049987510967648736548360719140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (445348944049987510967648736548360719140625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 445348944049987510967648736548360719140625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (445348944049987510967648736548360719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (445348944049987510967648736548360719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (696612706823614880732399229413018019954169 : Int) * 1 * (445348944049987510967648736548360719140625 : Int) = (696612706823614880732399229413018019954169 : Int) * 445348944049987510967648736548360719140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G001082P07LogArgument / pow2z (0 : Int)) = N3.frac (696612706823614880732399229413018019954169) (445348944049987510967648736548360719140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (445348944049987510967648736548360719140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 445348944049987510967648736548360719140624 rfl
  have hInt41 : (4 : Int) * 445348944049987510967648736548360719140625 < (696612706823614880732399229413018019954169 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 308442344270894598326602742045611183300006 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G001082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G001082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G001082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 696612706823614880732399229413018019954169 : Int) - (Nat.log2 445348944049987510967648736548360719140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G001082P07LogArgument (0) he hBridge42
theorem q11EdgeS004G001082P07LogDown_exact : rdn (q11EdgeS004G001082P07LogArgument / pow2z q11EdgeS004G001082P07LogK) = q11EdgeS004G001082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G001082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G001082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G001082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P07LogArgument = N3.frac (696612706823614880732399229413018019954169) (445348944049987510967648736548360719140625) := rfl
  have hInt10 : (445348944049987510967648736548360719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890697888099975021935297473096721438281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (696612706823614880732399229413018019954169 : Int) * 1 * (890697888099975021935297473096721438281250 : Int) = (696612706823614880732399229413018019954169 : Int) * 445348944049987510967648736548360719140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P07LogArgument / pow2z q11EdgeS004G001082P07LogK) = N3.frac (696612706823614880732399229413018019954169) (890697888099975021935297473096721438281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (890697888099975021935297473096721438281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (859925437617 : Int) * 890697888099975021935297473096721438281250 ≤ (696612706823614880732399229413018019954169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169542646136521982023033142679243531616894 rfl
  have hInt18 : (696612706823614880732399229413018019954169 : Int) * 1099511627776 < ((859925437617 : Int)+1) * 890697888099975021935297473096721438281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 721155241963453039912264330417477906664355 rfl
  have hBridge19 : (rdn (q11EdgeS004G001082P07LogArgument / pow2z q11EdgeS004G001082P07LogK)) = N3.frac (859925437617) 1099511627776 := root129_rdn_cert (859925437617 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G001082P07LogDown = N3.frac (859925437617) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (859925437617 : Int) * 1099511627776 = (859925437617 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G001082P07LogArgument / pow2z q11EdgeS004G001082P07LogK)) = q11EdgeS004G001082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G001082P07LogUp_exact : rup (q11EdgeS004G001082P07LogArgument / pow2z q11EdgeS004G001082P07LogK) = q11EdgeS004G001082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G001082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G001082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G001082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P07LogArgument = N3.frac (696612706823614880732399229413018019954169) (445348944049987510967648736548360719140625) := rfl
  have hInt10 : (445348944049987510967648736548360719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890697888099975021935297473096721438281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (696612706823614880732399229413018019954169 : Int) * 1 * (890697888099975021935297473096721438281250 : Int) = (696612706823614880732399229413018019954169 : Int) * 445348944049987510967648736548360719140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P07LogArgument / pow2z q11EdgeS004G001082P07LogK) = N3.frac (696612706823614880732399229413018019954169) (890697888099975021935297473096721438281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (890697888099975021935297473096721438281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((859925437618 : Int)-1) * 890697888099975021935297473096721438281250 < (696612706823614880732399229413018019954169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 169542646136521982023033142679243531616893 rfl
  have hInt18 : (696612706823614880732399229413018019954169 : Int) * 1099511627776 ≤ (859925437618 : Int) * 890697888099975021935297473096721438281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 721155241963453039912264330417477906664356 rfl
  have hBridge19 : (rup (q11EdgeS004G001082P07LogArgument / pow2z q11EdgeS004G001082P07LogK)) = N3.frac (859925437618) 1099511627776 := root129_rup_cert (859925437618 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G001082P07LogUp = N3.frac (429962718809) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (859925437618 : Int) * 549755813888 = (429962718809 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G001082P07LogArgument / pow2z q11EdgeS004G001082P07LogK)) = q11EdgeS004G001082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G001082P07LogY_exact : logCoordinate q11EdgeS004G001082P07LogDown = q11EdgeS004G001082P07LogY := by
  have hBridge1 : q11EdgeS004G001082P07LogDown = N3.frac (859925437617) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((859925437617 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-239586190159 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G001082P07LogDown - (1 : Rat)) = N3.frac (-239586190159) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((859925437617 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1959437065393 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G001082P07LogDown + (1 : Rat)) = N3.frac (1959437065393) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-239586190159 : Int) * 1099511627776 * (1959437065393 : Int) = (-239586190159 : Int) * 1099511627776 * (1959437065393 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G001082P07LogDown - (1 : Rat)) / (q11EdgeS004G001082P07LogDown + (1 : Rat))) = N3.frac (-239586190159) (1959437065393) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G001082P07LogDown = ((q11EdgeS004G001082P07LogDown - (1 : Rat)) / (q11EdgeS004G001082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G001082P07LogDown = N3.frac (-239586190159) (1959437065393) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G001082P07LogY = N3.frac (-239586190159) (1959437065393) := rfl
  have hInt23 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-239586190159 : Int) * 1959437065393 = (-239586190159 : Int) * 1959437065393 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G001082P07LogDown = q11EdgeS004G001082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G001082P07LogH0 : Rat := ((2905326288543699033786870418933808512862133017968583850751174742010610478817337405031713336126639024570012730589804987778931692 : Rat) / 2890789239838430868138815468523706259500545008519750365890051173201469316528890075312007902117554688255314960421203597040967785)
def q11EdgeS004G001082P07LogH1 : Rat := ((253251882586492703140534205926721896331606834118216029276908758193421191673241346500702369187749019747 : Rat) / 752928595253354426213181404583709154545289719519597313198172509696182023188414814105293566941729651465)
def q11EdgeS004G001082P07LogH2 : Rat := ((39645000273590298752270932478606085074667293180027977602023306042771159585632 : Rat) / 196106122763164258008356044516267052134296486257690226166190210789458082191785)
def q11EdgeS004G001082P07LogH3 : Rat := ((1476530777365128553452876924843026481426181339819055 : Rat) / 10215473718928306433546305260081656252176930444325493)
def q11EdgeS004G001082P07LogH4 : Rat := ((42749943628229389916696468 : Rat) / 380099967710357244066200451)
def q11EdgeS004G001082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082P07LogP1 : Rat := ((57401542514904508445281 : Rat) / 3839393613235931758244449)
def q11EdgeS004G001082P07LogP2 : Rat := ((3294937083090389800148956863880452651771168961 : Rat) / 14740943317356863540470858961156791128682439313601)
def q11EdgeS004G001082P07LogP3 : Rat := ((189134471058948459036407112547710907179369234287018781681894074123041 : Rat) / 56596283625732830594042148489543160789118755052724451996014490848328450849)
def q11EdgeS004G001082P07LogP4 : Rat := ((10856610381524206297879684105105141804584771305218192442132921916557941999757432788409819521 : Rat) / 217295409885527972933097086459944921946692559745915530504523090821408953301129816480604204023587201)
def q11EdgeS004G001082P07LogP5 : Rat := ((623186182382815383705061259301645503572575489802153353724378250600653782005714050820557389300317034285213514130401 : Rat) / 834282608899980048524910669126610753102610392069192024787893556479500524250761926496971977523103806134290031867591225697249)
def q11EdgeS004G001082P07LogP6 : Rat := ((35771848142748212235706978767464496744579926236594113769987531190333551526435051235867522677064955943710945158005271990161333533207087681 : Rat) / 3203139320244394116924510382916664317641145760656415410216309940249958303402983592612310992152656195712004038173295647242977167374764539864208820801)
theorem q11EdgeS004G001082P07LogH6_exact : hsum (q11EdgeS004G001082P07LogY ^ 2) 6 0 = q11EdgeS004G001082P07LogH6 := by
  have hBridge1 : q11EdgeS004G001082P07LogY = N3.frac (-239586190159) (1959437065393) := rfl
  have hInt2 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-239586190159 : Int) * (-239586190159 : Int) * (3839393613235931758244449 : Int) = (57401542514904508445281 : Int) * 1959437065393 * 1959437065393 := rfl
  have hBridge6 : (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogY) = N3.frac (57401542514904508445281) (3839393613235931758244449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P07LogY ^ 2) = (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogY) := pow_two q11EdgeS004G001082P07LogY
  have hBridge8 : (q11EdgeS004G001082P07LogY ^ 2) = N3.frac (57401542514904508445281) (3839393613235931758244449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G001082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G001082P07LogH5_exact : hsum (q11EdgeS004G001082P07LogY ^ 2) 5 1 = q11EdgeS004G001082P07LogH5 := by
  have hBridge1 : q11EdgeS004G001082P07LogY = N3.frac (-239586190159) (1959437065393) := rfl
  have hInt2 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-239586190159 : Int) * (-239586190159 : Int) * (3839393613235931758244449 : Int) = (57401542514904508445281 : Int) * 1959437065393 * 1959437065393 := rfl
  have hBridge6 : (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogY) = N3.frac (57401542514904508445281) (3839393613235931758244449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P07LogY ^ 2) = (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogY) := pow_two q11EdgeS004G001082P07LogY
  have hBridge8 : (q11EdgeS004G001082P07LogY ^ 2) = N3.frac (57401542514904508445281) (3839393613235931758244449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57401542514904508445281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3839393613235931758244449 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G001082P07LogY ^ 2) * q11EdgeS004G001082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082P07LogY ^ 2) * q11EdgeS004G001082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082P07LogY ^ 2) * q11EdgeS004G001082P07LogH6)) = q11EdgeS004G001082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P07LogY ^ 2) 5 0 q11EdgeS004G001082P07LogH6 q11EdgeS004G001082P07LogH5 q11EdgeS004G001082P07LogH6_exact hBridge32
theorem q11EdgeS004G001082P07LogH4_exact : hsum (q11EdgeS004G001082P07LogY ^ 2) 4 2 = q11EdgeS004G001082P07LogH4 := by
  have hBridge1 : q11EdgeS004G001082P07LogY = N3.frac (-239586190159) (1959437065393) := rfl
  have hInt2 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-239586190159 : Int) * (-239586190159 : Int) * (3839393613235931758244449 : Int) = (57401542514904508445281 : Int) * 1959437065393 * 1959437065393 := rfl
  have hBridge6 : (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogY) = N3.frac (57401542514904508445281) (3839393613235931758244449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P07LogY ^ 2) = (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogY) := pow_two q11EdgeS004G001082P07LogY
  have hBridge8 : (q11EdgeS004G001082P07LogY ^ 2) = N3.frac (57401542514904508445281) (3839393613235931758244449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P07LogH4 = N3.frac (42749943628229389916696468) (380099967710357244066200451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42233329745595249340688939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57401542514904508445281 : Int) * (1 : Int) * (42233329745595249340688939 : Int) = (57401542514904508445281 : Int) * 3839393613235931758244449 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G001082P07LogY ^ 2) * q11EdgeS004G001082P07LogH5) = N3.frac (57401542514904508445281) (42233329745595249340688939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42233329745595249340688939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (380099967710357244066200451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42233329745595249340688939 + (57401542514904508445281 : Int) * 9) * (380099967710357244066200451 : Int) = (42749943628229389916696468 : Int) * 9 * 42233329745595249340688939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082P07LogY ^ 2) * q11EdgeS004G001082P07LogH5)) = N3.frac (42749943628229389916696468) (380099967710357244066200451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (380099967710357244066200451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (380099967710357244066200451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42749943628229389916696468 : Int) * 380099967710357244066200451 = (42749943628229389916696468 : Int) * 380099967710357244066200451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082P07LogY ^ 2) * q11EdgeS004G001082P07LogH5)) = q11EdgeS004G001082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P07LogY ^ 2) 4 1 q11EdgeS004G001082P07LogH5 q11EdgeS004G001082P07LogH4 q11EdgeS004G001082P07LogH5_exact hBridge32
theorem q11EdgeS004G001082P07LogH3_exact : hsum (q11EdgeS004G001082P07LogY ^ 2) 3 3 = q11EdgeS004G001082P07LogH3 := by
  have hBridge1 : q11EdgeS004G001082P07LogY = N3.frac (-239586190159) (1959437065393) := rfl
  have hInt2 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-239586190159 : Int) * (-239586190159 : Int) * (3839393613235931758244449 : Int) = (57401542514904508445281 : Int) * 1959437065393 * 1959437065393 := rfl
  have hBridge6 : (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogY) = N3.frac (57401542514904508445281) (3839393613235931758244449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P07LogY ^ 2) = (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogY) := pow_two q11EdgeS004G001082P07LogY
  have hBridge8 : (q11EdgeS004G001082P07LogY ^ 2) = N3.frac (57401542514904508445281) (3839393613235931758244449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P07LogH3 = N3.frac (1476530777365128553452876924843026481426181339819055) (10215473718928306433546305260081656252176930444325493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P07LogH4 = N3.frac (42749943628229389916696468) (380099967710357244066200451) := rfl
  have hInt19 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (380099967710357244066200451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1459353388418329490506615037154522321739561492046499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57401542514904508445281 : Int) * (42749943628229389916696468 : Int) * (1459353388418329490506615037154522321739561492046499 : Int) = (2453912706685580420894555384072022812374263967508 : Int) * 3839393613235931758244449 * 380099967710357244066200451 := rfl
  have hBridge23 : ((q11EdgeS004G001082P07LogY ^ 2) * q11EdgeS004G001082P07LogH4) = N3.frac (2453912706685580420894555384072022812374263967508) (1459353388418329490506615037154522321739561492046499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1459353388418329490506615037154522321739561492046499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10215473718928306433546305260081656252176930444325493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1459353388418329490506615037154522321739561492046499 + (2453912706685580420894555384072022812374263967508 : Int) * 7) * (10215473718928306433546305260081656252176930444325493 : Int) = (1476530777365128553452876924843026481426181339819055 : Int) * 7 * 1459353388418329490506615037154522321739561492046499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082P07LogY ^ 2) * q11EdgeS004G001082P07LogH4)) = N3.frac (1476530777365128553452876924843026481426181339819055) (10215473718928306433546305260081656252176930444325493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10215473718928306433546305260081656252176930444325493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10215473718928306433546305260081656252176930444325493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1476530777365128553452876924843026481426181339819055 : Int) * 10215473718928306433546305260081656252176930444325493 = (1476530777365128553452876924843026481426181339819055 : Int) * 10215473718928306433546305260081656252176930444325493 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082P07LogY ^ 2) * q11EdgeS004G001082P07LogH4)) = q11EdgeS004G001082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P07LogY ^ 2) 3 2 q11EdgeS004G001082P07LogH4 q11EdgeS004G001082P07LogH3 q11EdgeS004G001082P07LogH4_exact hBridge32
theorem q11EdgeS004G001082P07LogH2_exact : hsum (q11EdgeS004G001082P07LogY ^ 2) 2 4 = q11EdgeS004G001082P07LogH2 := by
  have hBridge1 : q11EdgeS004G001082P07LogY = N3.frac (-239586190159) (1959437065393) := rfl
  have hInt2 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-239586190159 : Int) * (-239586190159 : Int) * (3839393613235931758244449 : Int) = (57401542514904508445281 : Int) * 1959437065393 * 1959437065393 := rfl
  have hBridge6 : (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogY) = N3.frac (57401542514904508445281) (3839393613235931758244449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P07LogY ^ 2) = (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogY) := pow_two q11EdgeS004G001082P07LogY
  have hBridge8 : (q11EdgeS004G001082P07LogY ^ 2) = N3.frac (57401542514904508445281) (3839393613235931758244449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P07LogH2 = N3.frac (39645000273590298752270932478606085074667293180027977602023306042771159585632) (196106122763164258008356044516267052134296486257690226166190210789458082191785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P07LogH3 = N3.frac (1476530777365128553452876924843026481426181339819055) (10215473718928306433546305260081656252176930444325493) := rfl
  have hInt19 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10215473718928306433546305260081656252176930444325493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39221224552632851601671208903253410426859297251538045233238042157891616438357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57401542514904508445281 : Int) * (1476530777365128553452876924843026481426181339819055 : Int) * (39221224552632851601671208903253410426859297251538045233238042157891616438357 : Int) = (84755144191489430119944715070534929561599185697986473757052776975908629455 : Int) * 3839393613235931758244449 * 10215473718928306433546305260081656252176930444325493 := rfl
  have hBridge23 : ((q11EdgeS004G001082P07LogY ^ 2) * q11EdgeS004G001082P07LogH3) = N3.frac (84755144191489430119944715070534929561599185697986473757052776975908629455) (39221224552632851601671208903253410426859297251538045233238042157891616438357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39221224552632851601671208903253410426859297251538045233238042157891616438357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (196106122763164258008356044516267052134296486257690226166190210789458082191785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39221224552632851601671208903253410426859297251538045233238042157891616438357 + (84755144191489430119944715070534929561599185697986473757052776975908629455 : Int) * 5) * (196106122763164258008356044516267052134296486257690226166190210789458082191785 : Int) = (39645000273590298752270932478606085074667293180027977602023306042771159585632 : Int) * 5 * 39221224552632851601671208903253410426859297251538045233238042157891616438357 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082P07LogY ^ 2) * q11EdgeS004G001082P07LogH3)) = N3.frac (39645000273590298752270932478606085074667293180027977602023306042771159585632) (196106122763164258008356044516267052134296486257690226166190210789458082191785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (196106122763164258008356044516267052134296486257690226166190210789458082191785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (196106122763164258008356044516267052134296486257690226166190210789458082191785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39645000273590298752270932478606085074667293180027977602023306042771159585632 : Int) * 196106122763164258008356044516267052134296486257690226166190210789458082191785 = (39645000273590298752270932478606085074667293180027977602023306042771159585632 : Int) * 196106122763164258008356044516267052134296486257690226166190210789458082191785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082P07LogY ^ 2) * q11EdgeS004G001082P07LogH3)) = q11EdgeS004G001082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P07LogY ^ 2) 2 3 q11EdgeS004G001082P07LogH3 q11EdgeS004G001082P07LogH2 q11EdgeS004G001082P07LogH3_exact hBridge32
theorem q11EdgeS004G001082P07LogH1_exact : hsum (q11EdgeS004G001082P07LogY ^ 2) 1 5 = q11EdgeS004G001082P07LogH1 := by
  have hBridge1 : q11EdgeS004G001082P07LogY = N3.frac (-239586190159) (1959437065393) := rfl
  have hInt2 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-239586190159 : Int) * (-239586190159 : Int) * (3839393613235931758244449 : Int) = (57401542514904508445281 : Int) * 1959437065393 * 1959437065393 := rfl
  have hBridge6 : (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogY) = N3.frac (57401542514904508445281) (3839393613235931758244449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P07LogY ^ 2) = (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogY) := pow_two q11EdgeS004G001082P07LogY
  have hBridge8 : (q11EdgeS004G001082P07LogY ^ 2) = N3.frac (57401542514904508445281) (3839393613235931758244449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P07LogH1 = N3.frac (253251882586492703140534205926721896331606834118216029276908758193421191673241346500702369187749019747) (752928595253354426213181404583709154545289719519597313198172509696182023188414814105293566941729651465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P07LogH2 = N3.frac (39645000273590298752270932478606085074667293180027977602023306042771159585632) (196106122763164258008356044516267052134296486257690226166190210789458082191785) := rfl
  have hInt19 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (196106122763164258008356044516267052134296486257690226166190210789458082191785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (752928595253354426213181404583709154545289719519597313198172509696182023188414814105293566941729651465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57401542514904508445281 : Int) * (39645000273590298752270932478606085074667293180027977602023306042771159585632 : Int) * (752928595253354426213181404583709154545289719519597313198172509696182023188414814105293566941729651465 : Int) = (2275684168707894402807071065485511483176927611683591544184588294693850610436408465604513540505802592 : Int) * 3839393613235931758244449 * 196106122763164258008356044516267052134296486257690226166190210789458082191785 := rfl
  have hBridge23 : ((q11EdgeS004G001082P07LogY ^ 2) * q11EdgeS004G001082P07LogH2) = N3.frac (2275684168707894402807071065485511483176927611683591544184588294693850610436408465604513540505802592) (752928595253354426213181404583709154545289719519597313198172509696182023188414814105293566941729651465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (752928595253354426213181404583709154545289719519597313198172509696182023188414814105293566941729651465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (752928595253354426213181404583709154545289719519597313198172509696182023188414814105293566941729651465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 752928595253354426213181404583709154545289719519597313198172509696182023188414814105293566941729651465 + (2275684168707894402807071065485511483176927611683591544184588294693850610436408465604513540505802592 : Int) * 3) * (752928595253354426213181404583709154545289719519597313198172509696182023188414814105293566941729651465 : Int) = (253251882586492703140534205926721896331606834118216029276908758193421191673241346500702369187749019747 : Int) * 3 * 752928595253354426213181404583709154545289719519597313198172509696182023188414814105293566941729651465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082P07LogY ^ 2) * q11EdgeS004G001082P07LogH2)) = N3.frac (253251882586492703140534205926721896331606834118216029276908758193421191673241346500702369187749019747) (752928595253354426213181404583709154545289719519597313198172509696182023188414814105293566941729651465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (752928595253354426213181404583709154545289719519597313198172509696182023188414814105293566941729651465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (752928595253354426213181404583709154545289719519597313198172509696182023188414814105293566941729651465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (253251882586492703140534205926721896331606834118216029276908758193421191673241346500702369187749019747 : Int) * 752928595253354426213181404583709154545289719519597313198172509696182023188414814105293566941729651465 = (253251882586492703140534205926721896331606834118216029276908758193421191673241346500702369187749019747 : Int) * 752928595253354426213181404583709154545289719519597313198172509696182023188414814105293566941729651465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082P07LogY ^ 2) * q11EdgeS004G001082P07LogH2)) = q11EdgeS004G001082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P07LogY ^ 2) 1 4 q11EdgeS004G001082P07LogH2 q11EdgeS004G001082P07LogH1 q11EdgeS004G001082P07LogH2_exact hBridge32
theorem q11EdgeS004G001082P07LogH0_exact : hsum (q11EdgeS004G001082P07LogY ^ 2) 0 6 = q11EdgeS004G001082P07LogH0 := by
  have hBridge1 : q11EdgeS004G001082P07LogY = N3.frac (-239586190159) (1959437065393) := rfl
  have hInt2 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-239586190159 : Int) * (-239586190159 : Int) * (3839393613235931758244449 : Int) = (57401542514904508445281 : Int) * 1959437065393 * 1959437065393 := rfl
  have hBridge6 : (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogY) = N3.frac (57401542514904508445281) (3839393613235931758244449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P07LogY ^ 2) = (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogY) := pow_two q11EdgeS004G001082P07LogY
  have hBridge8 : (q11EdgeS004G001082P07LogY ^ 2) = N3.frac (57401542514904508445281) (3839393613235931758244449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082P07LogH0 = N3.frac (2905326288543699033786870418933808512862133017968583850751174742010610478817337405031713336126639024570012730589804987778931692) (2890789239838430868138815468523706259500545008519750365890051173201469316528890075312007902117554688255314960421203597040967785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082P07LogH1 = N3.frac (253251882586492703140534205926721896331606834118216029276908758193421191673241346500702369187749019747) (752928595253354426213181404583709154545289719519597313198172509696182023188414814105293566941729651465) := rfl
  have hInt19 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (752928595253354426213181404583709154545289719519597313198172509696182023188414814105293566941729651465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2890789239838430868138815468523706259500545008519750365890051173201469316528890075312007902117554688255314960421203597040967785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57401542514904508445281 : Int) * (253251882586492703140534205926721896331606834118216029276908758193421191673241346500702369187749019747 : Int) * (2890789239838430868138815468523706259500545008519750365890051173201469316528890075312007902117554688255314960421203597040967785 : Int) = (14537048705268165648054950410102253361588009448833484861123568809141162288447329719705434009084336314697770168601390737963907 : Int) * 3839393613235931758244449 * 752928595253354426213181404583709154545289719519597313198172509696182023188414814105293566941729651465 := rfl
  have hBridge23 : ((q11EdgeS004G001082P07LogY ^ 2) * q11EdgeS004G001082P07LogH1) = N3.frac (14537048705268165648054950410102253361588009448833484861123568809141162288447329719705434009084336314697770168601390737963907) (2890789239838430868138815468523706259500545008519750365890051173201469316528890075312007902117554688255314960421203597040967785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2890789239838430868138815468523706259500545008519750365890051173201469316528890075312007902117554688255314960421203597040967785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2890789239838430868138815468523706259500545008519750365890051173201469316528890075312007902117554688255314960421203597040967785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2890789239838430868138815468523706259500545008519750365890051173201469316528890075312007902117554688255314960421203597040967785 + (14537048705268165648054950410102253361588009448833484861123568809141162288447329719705434009084336314697770168601390737963907 : Int) * 1) * (2890789239838430868138815468523706259500545008519750365890051173201469316528890075312007902117554688255314960421203597040967785 : Int) = (2905326288543699033786870418933808512862133017968583850751174742010610478817337405031713336126639024570012730589804987778931692 : Int) * 1 * 2890789239838430868138815468523706259500545008519750365890051173201469316528890075312007902117554688255314960421203597040967785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082P07LogY ^ 2) * q11EdgeS004G001082P07LogH1)) = N3.frac (2905326288543699033786870418933808512862133017968583850751174742010610478817337405031713336126639024570012730589804987778931692) (2890789239838430868138815468523706259500545008519750365890051173201469316528890075312007902117554688255314960421203597040967785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2890789239838430868138815468523706259500545008519750365890051173201469316528890075312007902117554688255314960421203597040967785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2890789239838430868138815468523706259500545008519750365890051173201469316528890075312007902117554688255314960421203597040967785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2905326288543699033786870418933808512862133017968583850751174742010610478817337405031713336126639024570012730589804987778931692 : Int) * 2890789239838430868138815468523706259500545008519750365890051173201469316528890075312007902117554688255314960421203597040967785 = (2905326288543699033786870418933808512862133017968583850751174742010610478817337405031713336126639024570012730589804987778931692 : Int) * 2890789239838430868138815468523706259500545008519750365890051173201469316528890075312007902117554688255314960421203597040967785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082P07LogY ^ 2) * q11EdgeS004G001082P07LogH1)) = q11EdgeS004G001082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082P07LogY ^ 2) 0 5 q11EdgeS004G001082P07LogH1 q11EdgeS004G001082P07LogH0 q11EdgeS004G001082P07LogH1_exact hBridge32
theorem q11EdgeS004G001082P07LogP0_exact : (q11EdgeS004G001082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G001082P07LogP0 := by
  have hBridge1 : q11EdgeS004G001082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G001082P07LogP1_exact : (q11EdgeS004G001082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G001082P07LogP1 := by
  have hBridge1 : q11EdgeS004G001082P07LogP1 = N3.frac (57401542514904508445281) (3839393613235931758244449) := rfl
  have hBridge2 : q11EdgeS004G001082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082P07LogY = N3.frac (-239586190159) (1959437065393) := rfl
  have hInt4 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-239586190159 : Int) * (-239586190159 : Int) * (3839393613235931758244449 : Int) = (57401542514904508445281 : Int) * 1959437065393 * 1959437065393 := rfl
  have hBridge8 : (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogY) = N3.frac (57401542514904508445281) (3839393613235931758244449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P07LogY ^ 2) = (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogY) := pow_two q11EdgeS004G001082P07LogY
  have hBridge10 : (q11EdgeS004G001082P07LogY ^ 2) = N3.frac (57401542514904508445281) (3839393613235931758244449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (57401542514904508445281 : Int) * (3839393613235931758244449 : Int) = (57401542514904508445281 : Int) * 1 * 3839393613235931758244449 := rfl
  have hBridge15 : (q11EdgeS004G001082P07LogP0 * (q11EdgeS004G001082P07LogY ^ 2)) = N3.frac (57401542514904508445281) (3839393613235931758244449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57401542514904508445281 : Int) * 3839393613235931758244449 = (57401542514904508445281 : Int) * 3839393613235931758244449 := rfl
  have hBridge19 : (q11EdgeS004G001082P07LogP0 * (q11EdgeS004G001082P07LogY ^ 2)) = q11EdgeS004G001082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P07LogY ^ 2) 0 q11EdgeS004G001082P07LogP0 q11EdgeS004G001082P07LogP1 q11EdgeS004G001082P07LogP0_exact hBridge19
theorem q11EdgeS004G001082P07LogP2_exact : (q11EdgeS004G001082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G001082P07LogP2 := by
  have hBridge1 : q11EdgeS004G001082P07LogP2 = N3.frac (3294937083090389800148956863880452651771168961) (14740943317356863540470858961156791128682439313601) := rfl
  have hBridge2 : q11EdgeS004G001082P07LogP1 = N3.frac (57401542514904508445281) (3839393613235931758244449) := rfl
  have hBridge3 : q11EdgeS004G001082P07LogY = N3.frac (-239586190159) (1959437065393) := rfl
  have hInt4 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-239586190159 : Int) * (-239586190159 : Int) * (3839393613235931758244449 : Int) = (57401542514904508445281 : Int) * 1959437065393 * 1959437065393 := rfl
  have hBridge8 : (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogY) = N3.frac (57401542514904508445281) (3839393613235931758244449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P07LogY ^ 2) = (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogY) := pow_two q11EdgeS004G001082P07LogY
  have hBridge10 : (q11EdgeS004G001082P07LogY ^ 2) = N3.frac (57401542514904508445281) (3839393613235931758244449) := hBridge9.trans hBridge8
  have hInt11 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14740943317356863540470858961156791128682439313601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57401542514904508445281 : Int) * (57401542514904508445281 : Int) * (14740943317356863540470858961156791128682439313601 : Int) = (3294937083090389800148956863880452651771168961 : Int) * 3839393613235931758244449 * 3839393613235931758244449 := rfl
  have hBridge15 : (q11EdgeS004G001082P07LogP1 * (q11EdgeS004G001082P07LogY ^ 2)) = N3.frac (3294937083090389800148956863880452651771168961) (14740943317356863540470858961156791128682439313601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14740943317356863540470858961156791128682439313601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14740943317356863540470858961156791128682439313601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3294937083090389800148956863880452651771168961 : Int) * 14740943317356863540470858961156791128682439313601 = (3294937083090389800148956863880452651771168961 : Int) * 14740943317356863540470858961156791128682439313601 := rfl
  have hBridge19 : (q11EdgeS004G001082P07LogP1 * (q11EdgeS004G001082P07LogY ^ 2)) = q11EdgeS004G001082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P07LogY ^ 2) 1 q11EdgeS004G001082P07LogP1 q11EdgeS004G001082P07LogP2 q11EdgeS004G001082P07LogP1_exact hBridge19
theorem q11EdgeS004G001082P07LogP3_exact : (q11EdgeS004G001082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G001082P07LogP3 := by
  have hBridge1 : q11EdgeS004G001082P07LogP3 = N3.frac (189134471058948459036407112547710907179369234287018781681894074123041) (56596283625732830594042148489543160789118755052724451996014490848328450849) := rfl
  have hBridge2 : q11EdgeS004G001082P07LogP2 = N3.frac (3294937083090389800148956863880452651771168961) (14740943317356863540470858961156791128682439313601) := rfl
  have hBridge3 : q11EdgeS004G001082P07LogY = N3.frac (-239586190159) (1959437065393) := rfl
  have hInt4 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-239586190159 : Int) * (-239586190159 : Int) * (3839393613235931758244449 : Int) = (57401542514904508445281 : Int) * 1959437065393 * 1959437065393 := rfl
  have hBridge8 : (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogY) = N3.frac (57401542514904508445281) (3839393613235931758244449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P07LogY ^ 2) = (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogY) := pow_two q11EdgeS004G001082P07LogY
  have hBridge10 : (q11EdgeS004G001082P07LogY ^ 2) = N3.frac (57401542514904508445281) (3839393613235931758244449) := hBridge9.trans hBridge8
  have hInt11 : (14740943317356863540470858961156791128682439313601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56596283625732830594042148489543160789118755052724451996014490848328450849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3294937083090389800148956863880452651771168961 : Int) * (57401542514904508445281 : Int) * (56596283625732830594042148489543160789118755052724451996014490848328450849 : Int) = (189134471058948459036407112547710907179369234287018781681894074123041 : Int) * 14740943317356863540470858961156791128682439313601 * 3839393613235931758244449 := rfl
  have hBridge15 : (q11EdgeS004G001082P07LogP2 * (q11EdgeS004G001082P07LogY ^ 2)) = N3.frac (189134471058948459036407112547710907179369234287018781681894074123041) (56596283625732830594042148489543160789118755052724451996014490848328450849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56596283625732830594042148489543160789118755052724451996014490848328450849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (56596283625732830594042148489543160789118755052724451996014490848328450849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189134471058948459036407112547710907179369234287018781681894074123041 : Int) * 56596283625732830594042148489543160789118755052724451996014490848328450849 = (189134471058948459036407112547710907179369234287018781681894074123041 : Int) * 56596283625732830594042148489543160789118755052724451996014490848328450849 := rfl
  have hBridge19 : (q11EdgeS004G001082P07LogP2 * (q11EdgeS004G001082P07LogY ^ 2)) = q11EdgeS004G001082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P07LogY ^ 2) 2 q11EdgeS004G001082P07LogP2 q11EdgeS004G001082P07LogP3 q11EdgeS004G001082P07LogP2_exact hBridge19
theorem q11EdgeS004G001082P07LogP4_exact : (q11EdgeS004G001082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G001082P07LogP4 := by
  have hBridge1 : q11EdgeS004G001082P07LogP4 = N3.frac (10856610381524206297879684105105141804584771305218192442132921916557941999757432788409819521) (217295409885527972933097086459944921946692559745915530504523090821408953301129816480604204023587201) := rfl
  have hBridge2 : q11EdgeS004G001082P07LogP3 = N3.frac (189134471058948459036407112547710907179369234287018781681894074123041) (56596283625732830594042148489543160789118755052724451996014490848328450849) := rfl
  have hBridge3 : q11EdgeS004G001082P07LogY = N3.frac (-239586190159) (1959437065393) := rfl
  have hInt4 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-239586190159 : Int) * (-239586190159 : Int) * (3839393613235931758244449 : Int) = (57401542514904508445281 : Int) * 1959437065393 * 1959437065393 := rfl
  have hBridge8 : (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogY) = N3.frac (57401542514904508445281) (3839393613235931758244449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P07LogY ^ 2) = (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogY) := pow_two q11EdgeS004G001082P07LogY
  have hBridge10 : (q11EdgeS004G001082P07LogY ^ 2) = N3.frac (57401542514904508445281) (3839393613235931758244449) := hBridge9.trans hBridge8
  have hInt11 : (56596283625732830594042148489543160789118755052724451996014490848328450849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (217295409885527972933097086459944921946692559745915530504523090821408953301129816480604204023587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (189134471058948459036407112547710907179369234287018781681894074123041 : Int) * (57401542514904508445281 : Int) * (217295409885527972933097086459944921946692559745915530504523090821408953301129816480604204023587201 : Int) = (10856610381524206297879684105105141804584771305218192442132921916557941999757432788409819521 : Int) * 56596283625732830594042148489543160789118755052724451996014490848328450849 * 3839393613235931758244449 := rfl
  have hBridge15 : (q11EdgeS004G001082P07LogP3 * (q11EdgeS004G001082P07LogY ^ 2)) = N3.frac (10856610381524206297879684105105141804584771305218192442132921916557941999757432788409819521) (217295409885527972933097086459944921946692559745915530504523090821408953301129816480604204023587201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (217295409885527972933097086459944921946692559745915530504523090821408953301129816480604204023587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (217295409885527972933097086459944921946692559745915530504523090821408953301129816480604204023587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10856610381524206297879684105105141804584771305218192442132921916557941999757432788409819521 : Int) * 217295409885527972933097086459944921946692559745915530504523090821408953301129816480604204023587201 = (10856610381524206297879684105105141804584771305218192442132921916557941999757432788409819521 : Int) * 217295409885527972933097086459944921946692559745915530504523090821408953301129816480604204023587201 := rfl
  have hBridge19 : (q11EdgeS004G001082P07LogP3 * (q11EdgeS004G001082P07LogY ^ 2)) = q11EdgeS004G001082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P07LogY ^ 2) 3 q11EdgeS004G001082P07LogP3 q11EdgeS004G001082P07LogP4 q11EdgeS004G001082P07LogP3_exact hBridge19
theorem q11EdgeS004G001082P07LogP5_exact : (q11EdgeS004G001082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G001082P07LogP5 := by
  have hBridge1 : q11EdgeS004G001082P07LogP5 = N3.frac (623186182382815383705061259301645503572575489802153353724378250600653782005714050820557389300317034285213514130401) (834282608899980048524910669126610753102610392069192024787893556479500524250761926496971977523103806134290031867591225697249) := rfl
  have hBridge2 : q11EdgeS004G001082P07LogP4 = N3.frac (10856610381524206297879684105105141804584771305218192442132921916557941999757432788409819521) (217295409885527972933097086459944921946692559745915530504523090821408953301129816480604204023587201) := rfl
  have hBridge3 : q11EdgeS004G001082P07LogY = N3.frac (-239586190159) (1959437065393) := rfl
  have hInt4 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-239586190159 : Int) * (-239586190159 : Int) * (3839393613235931758244449 : Int) = (57401542514904508445281 : Int) * 1959437065393 * 1959437065393 := rfl
  have hBridge8 : (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogY) = N3.frac (57401542514904508445281) (3839393613235931758244449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P07LogY ^ 2) = (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogY) := pow_two q11EdgeS004G001082P07LogY
  have hBridge10 : (q11EdgeS004G001082P07LogY ^ 2) = N3.frac (57401542514904508445281) (3839393613235931758244449) := hBridge9.trans hBridge8
  have hInt11 : (217295409885527972933097086459944921946692559745915530504523090821408953301129816480604204023587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (834282608899980048524910669126610753102610392069192024787893556479500524250761926496971977523103806134290031867591225697249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10856610381524206297879684105105141804584771305218192442132921916557941999757432788409819521 : Int) * (57401542514904508445281 : Int) * (834282608899980048524910669126610753102610392069192024787893556479500524250761926496971977523103806134290031867591225697249 : Int) = (623186182382815383705061259301645503572575489802153353724378250600653782005714050820557389300317034285213514130401 : Int) * 217295409885527972933097086459944921946692559745915530504523090821408953301129816480604204023587201 * 3839393613235931758244449 := rfl
  have hBridge15 : (q11EdgeS004G001082P07LogP4 * (q11EdgeS004G001082P07LogY ^ 2)) = N3.frac (623186182382815383705061259301645503572575489802153353724378250600653782005714050820557389300317034285213514130401) (834282608899980048524910669126610753102610392069192024787893556479500524250761926496971977523103806134290031867591225697249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (834282608899980048524910669126610753102610392069192024787893556479500524250761926496971977523103806134290031867591225697249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (834282608899980048524910669126610753102610392069192024787893556479500524250761926496971977523103806134290031867591225697249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (623186182382815383705061259301645503572575489802153353724378250600653782005714050820557389300317034285213514130401 : Int) * 834282608899980048524910669126610753102610392069192024787893556479500524250761926496971977523103806134290031867591225697249 = (623186182382815383705061259301645503572575489802153353724378250600653782005714050820557389300317034285213514130401 : Int) * 834282608899980048524910669126610753102610392069192024787893556479500524250761926496971977523103806134290031867591225697249 := rfl
  have hBridge19 : (q11EdgeS004G001082P07LogP4 * (q11EdgeS004G001082P07LogY ^ 2)) = q11EdgeS004G001082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P07LogY ^ 2) 4 q11EdgeS004G001082P07LogP4 q11EdgeS004G001082P07LogP5 q11EdgeS004G001082P07LogP4_exact hBridge19
theorem q11EdgeS004G001082P07LogP6_exact : (q11EdgeS004G001082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G001082P07LogP6 := by
  have hBridge1 : q11EdgeS004G001082P07LogP6 = N3.frac (35771848142748212235706978767464496744579926236594113769987531190333551526435051235867522677064955943710945158005271990161333533207087681) (3203139320244394116924510382916664317641145760656415410216309940249958303402983592612310992152656195712004038173295647242977167374764539864208820801) := rfl
  have hBridge2 : q11EdgeS004G001082P07LogP5 = N3.frac (623186182382815383705061259301645503572575489802153353724378250600653782005714050820557389300317034285213514130401) (834282608899980048524910669126610753102610392069192024787893556479500524250761926496971977523103806134290031867591225697249) := rfl
  have hBridge3 : q11EdgeS004G001082P07LogY = N3.frac (-239586190159) (1959437065393) := rfl
  have hInt4 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-239586190159 : Int) * (-239586190159 : Int) * (3839393613235931758244449 : Int) = (57401542514904508445281 : Int) * 1959437065393 * 1959437065393 := rfl
  have hBridge8 : (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogY) = N3.frac (57401542514904508445281) (3839393613235931758244449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P07LogY ^ 2) = (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogY) := pow_two q11EdgeS004G001082P07LogY
  have hBridge10 : (q11EdgeS004G001082P07LogY ^ 2) = N3.frac (57401542514904508445281) (3839393613235931758244449) := hBridge9.trans hBridge8
  have hInt11 : (834282608899980048524910669126610753102610392069192024787893556479500524250761926496971977523103806134290031867591225697249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3203139320244394116924510382916664317641145760656415410216309940249958303402983592612310992152656195712004038173295647242977167374764539864208820801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (623186182382815383705061259301645503572575489802153353724378250600653782005714050820557389300317034285213514130401 : Int) * (57401542514904508445281 : Int) * (3203139320244394116924510382916664317641145760656415410216309940249958303402983592612310992152656195712004038173295647242977167374764539864208820801 : Int) = (35771848142748212235706978767464496744579926236594113769987531190333551526435051235867522677064955943710945158005271990161333533207087681 : Int) * 834282608899980048524910669126610753102610392069192024787893556479500524250761926496971977523103806134290031867591225697249 * 3839393613235931758244449 := rfl
  have hBridge15 : (q11EdgeS004G001082P07LogP5 * (q11EdgeS004G001082P07LogY ^ 2)) = N3.frac (35771848142748212235706978767464496744579926236594113769987531190333551526435051235867522677064955943710945158005271990161333533207087681) (3203139320244394116924510382916664317641145760656415410216309940249958303402983592612310992152656195712004038173295647242977167374764539864208820801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3203139320244394116924510382916664317641145760656415410216309940249958303402983592612310992152656195712004038173295647242977167374764539864208820801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3203139320244394116924510382916664317641145760656415410216309940249958303402983592612310992152656195712004038173295647242977167374764539864208820801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35771848142748212235706978767464496744579926236594113769987531190333551526435051235867522677064955943710945158005271990161333533207087681 : Int) * 3203139320244394116924510382916664317641145760656415410216309940249958303402983592612310992152656195712004038173295647242977167374764539864208820801 = (35771848142748212235706978767464496744579926236594113769987531190333551526435051235867522677064955943710945158005271990161333533207087681 : Int) * 3203139320244394116924510382916664317641145760656415410216309940249958303402983592612310992152656195712004038173295647242977167374764539864208820801 := rfl
  have hBridge19 : (q11EdgeS004G001082P07LogP5 * (q11EdgeS004G001082P07LogY ^ 2)) = q11EdgeS004G001082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P07LogY ^ 2) 5 q11EdgeS004G001082P07LogP5 q11EdgeS004G001082P07LogP6 q11EdgeS004G001082P07LogP5_exact hBridge19
def q11EdgeS004G001082P07LogPositive : QI := ⟨((491890144359 : Rat) / 1099511627776), ((30743134023 : Rat) / 68719476736)⟩
theorem q11EdgeS004G001082P07LogPositive_exact : logPos q11EdgeS004G001082P07LogArgument q11EdgeS004G001082P07LogK = q11EdgeS004G001082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G001082P07LogArgument q11EdgeS004G001082P07LogK q11EdgeS004G001082P07LogDown q11EdgeS004G001082P07LogUp q11EdgeS004G001082P07LogY q11EdgeS004G001082P07LogH0 q11EdgeS004G001082P07LogP6 q11EdgeS004G001082P07LogPositive
    q11EdgeS004G001082P07LogDown_exact q11EdgeS004G001082P07LogUp_exact q11EdgeS004G001082P07LogY_exact q11EdgeS004G001082P07LogH0_exact q11EdgeS004G001082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P07LogDown = N3.frac (859925437617) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G001082P07LogUp = N3.frac (429962718809) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G001082P07LogY = N3.frac (-239586190159) (1959437065393) := rfl
  have hBridge7 : q11EdgeS004G001082P07LogH0 = N3.frac (2905326288543699033786870418933808512862133017968583850751174742010610478817337405031713336126639024570012730589804987778931692) (2890789239838430868138815468523706259500545008519750365890051173201469316528890075312007902117554688255314960421203597040967785) := rfl
  have hBridge8 : q11EdgeS004G001082P07LogP6 = N3.frac (35771848142748212235706978767464496744579926236594113769987531190333551526435051235867522677064955943710945158005271990161333533207087681) (3203139320244394116924510382916664317641145760656415410216309940249958303402983592612310992152656195712004038173295647242977167374764539864208820801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (859925437617 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 859925437616 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G001082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1959437065393 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1959437065392 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-239586190159 : Int) * 1 < (0 : Int) * 1959437065393 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239586190158 rfl
  have hBridge16 : q11EdgeS004G001082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G001082P07LogY) = N3.frac (239586190159) (1959437065393) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-239586190159) (1959437065393))
  have hInt18 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2890789239838430868138815468523706259500545008519750365890051173201469316528890075312007902117554688255314960421203597040967785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5664319584778676225727825925399245355167692837378053839820539877312483802335101798272843522579647748864183309182653119398929615037051364505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-239586190159 : Int) * (2905326288543699033786870418933808512862133017968583850751174742010610478817337405031713336126639024570012730589804987778931692 : Int) * (5664319584778676225727825925399245355167692837378053839820539877312483802335101798272843522579647748864183309182653119398929615037051364505 : Int) = (-696076056640972379890125702068167440396679998593373694354007426731991888173608640947991674774813221846181343280139854028729799413383619028 : Int) * 1959437065393 * 2890789239838430868138815468523706259500545008519750365890051173201469316528890075312007902117554688255314960421203597040967785 := rfl
  have hBridge22 : (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogH0) = N3.frac (-696076056640972379890125702068167440396679998593373694354007426731991888173608640947991674774813221846181343280139854028729799413383619028) (5664319584778676225727825925399245355167692837378053839820539877312483802335101798272843522579647748864183309182653119398929615037051364505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5664319584778676225727825925399245355167692837378053839820539877312483802335101798272843522579647748864183309182653119398929615037051364505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5664319584778676225727825925399245355167692837378053839820539877312483802335101798272843522579647748864183309182653119398929615037051364505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-696076056640972379890125702068167440396679998593373694354007426731991888173608640947991674774813221846181343280139854028729799413383619028 : Int) * (5664319584778676225727825925399245355167692837378053839820539877312483802335101798272843522579647748864183309182653119398929615037051364505 : Int) = (-1392152113281944759780251404136334880793359997186747388708014853463983776347217281895983349549626443692362686560279708057459598826767238056 : Int) * 1 * 5664319584778676225727825925399245355167692837378053839820539877312483802335101798272843522579647748864183309182653119398929615037051364505 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogH0)) = N3.frac (-1392152113281944759780251404136334880793359997186747388708014853463983776347217281895983349549626443692362686560279708057459598826767238056) (5664319584778676225727825925399245355167692837378053839820539877312483802335101798272843522579647748864183309182653119398929615037051364505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3203139320244394116924510382916664317641145760656415410216309940249958303402983592612310992152656195712004038173295647242977167374764539864208820801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6276349909704604444025876339215587450635243449330769368752988620668713470910555296188794885227476907995988662741247971413159712069312411835883294544056455639793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (239586190159 : Int) * (35771848142748212235706978767464496744579926236594113769987531190333551526435051235867522677064955943710945158005271990161333533207087681 : Int) * (6276349909704604444025876339215587450635243449330769368752988620668713470910555296188794885227476907995988662741247971413159712069312411835883294544056455639793 : Int) = (8570440811467344153561382744785124359328162659894830566196313034826197898650292900759464249439529282724887806755471396159309632975976650266652331279 : Int) * 1959437065393 * 3203139320244394116924510382916664317641145760656415410216309940249958303402983592612310992152656195712004038173295647242977167374764539864208820801 := rfl
  have hBridge32 : ((-q11EdgeS004G001082P07LogY) * q11EdgeS004G001082P07LogP6) = N3.frac (8570440811467344153561382744785124359328162659894830566196313034826197898650292900759464249439529282724887806755471396159309632975976650266652331279) (6276349909704604444025876339215587450635243449330769368752988620668713470910555296188794885227476907995988662741247971413159712069312411835883294544056455639793) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1959437065393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-239586190159 : Int) * (-239586190159 : Int) * (3839393613235931758244449 : Int) = (57401542514904508445281 : Int) * 1959437065393 * 1959437065393 := rfl
  have hBridge37 : (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogY) = N3.frac (57401542514904508445281) (3839393613235931758244449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G001082P07LogY ^ 2) = (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogY) := pow_two q11EdgeS004G001082P07LogY
  have hBridge39 : (q11EdgeS004G001082P07LogY ^ 2) = N3.frac (57401542514904508445281) (3839393613235931758244449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3839393613235931758244449 - (57401542514904508445281 : Int) * 1) * (3839393613235931758244449 : Int) = (3781992070721027249799168 : Int) * 1 * 3839393613235931758244449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G001082P07LogY ^ 2)) = N3.frac (3781992070721027249799168) (3839393613235931758244449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6276349909704604444025876339215587450635243449330769368752988620668713470910555296188794885227476907995988662741247971413159712069312411835883294544056455639793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3839393613235931758244449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6182514215198492052812900945173737370543290079486768492480429818665518529561304879000702793603247815299531715544204668786000414023850591266720760854449252990976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3781992070721027249799168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8570440811467344153561382744785124359328162659894830566196313034826197898650292900759464249439529282724887806755471396159309632975976650266652331279 : Int) * 3839393613235931758244449 * (6182514215198492052812900945173737370543290079486768492480429818665518529561304879000702793603247815299531715544204668786000414023850591266720760854449252990976 : Int) = (8570440811467344153561382744785124359328162659894830566196313034826197898650292900759464249439529282724887806755471396159309632975976650266652331279 : Int) * 6276349909704604444025876339215587450635243449330769368752988620668713470910555296188794885227476907995988662741247971413159712069312411835883294544056455639793 * (3781992070721027249799168 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G001082P07LogY) * q11EdgeS004G001082P07LogP6) / ((1 : Rat) - (q11EdgeS004G001082P07LogY ^ 2))) = N3.frac (8570440811467344153561382744785124359328162659894830566196313034826197898650292900759464249439529282724887806755471396159309632975976650266652331279) (6182514215198492052812900945173737370543290079486768492480429818665518529561304879000702793603247815299531715544204668786000414023850591266720760854449252990976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6182514215198492052812900945173737370543290079486768492480429818665518529561304879000702793603247815299531715544204668786000414023850591266720760854449252990976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3091257107599246026406450472586868685271645039743384246240214909332759264780652439500351396801623907649765857772102334393000207011925295633360380427224626495488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8570440811467344153561382744785124359328162659894830566196313034826197898650292900759464249439529282724887806755471396159309632975976650266652331279 : Int) * (3091257107599246026406450472586868685271645039743384246240214909332759264780652439500351396801623907649765857772102334393000207011925295633360380427224626495488 : Int) = (8570440811467344153561382744785124359328162659894830566196313034826197898650292900759464249439529282724887806755471396159309632975976650266652331279 : Int) * 1 * 6182514215198492052812900945173737370543290079486768492480429818665518529561304879000702793603247815299531715544204668786000414023850591266720760854449252990976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G001082P07LogY) * q11EdgeS004G001082P07LogP6) / ((1 : Rat) - (q11EdgeS004G001082P07LogY ^ 2)))) = N3.frac (8570440811467344153561382744785124359328162659894830566196313034826197898650292900759464249439529282724887806755471396159309632975976650266652331279) (3091257107599246026406450472586868685271645039743384246240214909332759264780652439500351396801623907649765857772102334393000207011925295633360380427224626495488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G001082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G001082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G001082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G001082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((429962718809 : Int) * 1099511627776 - (859925437617 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G001082P07LogUp - q11EdgeS004G001082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (859925437617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (859925437617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (859925437617 : Int) = (1 : Int) * 1099511627776 * (859925437617 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G001082P07LogUp - q11EdgeS004G001082P07LogDown) / q11EdgeS004G001082P07LogDown) = N3.frac (1) (859925437617) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5664319584778676225727825925399245355167692837378053839820539877312483802335101798272843522579647748864183309182653119398929615037051364505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3091257107599246026406450472586868685271645039743384246240214909332759264780652439500351396801623907649765857772102334393000207011925295633360380427224626495488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3570401959277129160499450295837833331488750020903608804407448220279336950821653567622905863305875613335479565726778196223915239098773716456531239393444443602288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1392152113281944759780251404136334880793359997186747388708014853463983776347217281895983349549626443692362686560279708057459598826767238056 : Int) * 3091257107599246026406450472586868685271645039743384246240214909332759264780652439500351396801623907649765857772102334393000207011925295633360380427224626495488 - (8570440811467344153561382744785124359328162659894830566196313034826197898650292900759464249439529282724887806755471396159309632975976650266652331279 : Int) * 5664319584778676225727825925399245355167692837378053839820539877312483802335101798272843522579647748864183309182653119398929615037051364505) * (3570401959277129160499450295837833331488750020903608804407448220279336950821653567622905863305875613335479565726778196223915239098773716456531239393444443602288640 : Int) = (-877518042288204920005369143269298307447186074001275145112011171372758545544742672564763409132926614694875817205031740218264762991299642669948202666730601450416813 : Int) * 5664319584778676225727825925399245355167692837378053839820539877312483802335101798272843522579647748864183309182653119398929615037051364505 * 3091257107599246026406450472586868685271645039743384246240214909332759264780652439500351396801623907649765857772102334393000207011925295633360380427224626495488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082P07LogY) * q11EdgeS004G001082P07LogP6) / ((1 : Rat) - (q11EdgeS004G001082P07LogY ^ 2))))) = N3.frac (-877518042288204920005369143269298307447186074001275145112011171372758545544742672564763409132926614694875817205031740218264762991299642669948202666730601450416813) (3570401959277129160499450295837833331488750020903608804407448220279336950821653567622905863305875613335479565726778196223915239098773716456531239393444443602288640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G001082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3570401959277129160499450295837833331488750020903608804407448220279336950821653567622905863305875613335479565726778196223915239098773716456531239393444443602288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (340500064780915180253930120071204503201365472879753952446694204357083983499684674036303125696742593129680592129400081274405979070546504636433719577164120064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-877518042288204920005369143269298307447186074001275145112011171372758545544742672564763409132926614694875817205031740218264762991299642669948202666730601450416813 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3570401959277129160499450295837833331488750020903608804407448220279336950821653567622905863305875613335479565726778196223915239098773716456531239393444443602288640) * (340500064780915180253930120071204503201365472879753952446694204357083983499684674036303125696742593129680592129400081274405979070546504636433719577164120064000000000000000000000 : Int) = (152330017972034628479107603289432502150113485028109208030282934515546484110908935915892144463462495892033983664451501258353265678040548317180672014928792456804976247436344014563 : Int) * 3570401959277129160499450295837833331488750020903608804407448220279336950821653567622905863305875613335479565726778196223915239098773716456531239393444443602288640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082P07LogY) * q11EdgeS004G001082P07LogP6) / ((1 : Rat) - (q11EdgeS004G001082P07LogY ^ 2))))) + ((q11EdgeS004G001082P07LogK : Rat) * L2.lo)) = N3.frac (152330017972034628479107603289432502150113485028109208030282934515546484110908935915892144463462495892033983664451501258353265678040548317180672014928792456804976247436344014563) (340500064780915180253930120071204503201365472879753952446694204357083983499684674036303125696742593129680592129400081274405979070546504636433719577164120064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5664319584778676225727825925399245355167692837378053839820539877312483802335101798272843522579647748864183309182653119398929615037051364505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3091257107599246026406450472586868685271645039743384246240214909332759264780652439500351396801623907649765857772102334393000207011925295633360380427224626495488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3570401959277129160499450295837833331488750020903608804407448220279336950821653567622905863305875613335479565726778196223915239098773716456531239393444443602288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1392152113281944759780251404136334880793359997186747388708014853463983776347217281895983349549626443692362686560279708057459598826767238056 : Int) * 3091257107599246026406450472586868685271645039743384246240214909332759264780652439500351396801623907649765857772102334393000207011925295633360380427224626495488 + (8570440811467344153561382744785124359328162659894830566196313034826197898650292900759464249439529282724887806755471396159309632975976650266652331279 : Int) * 5664319584778676225727825925399245355167692837378053839820539877312483802335101798272843522579647748864183309182653119398929615037051364505) * (3570401959277129160499450295837833331488750020903608804407448220279336950821653567622905863305875613335479565726778196223915239098773716456531239393444443602288640 : Int) = (-877518042268407201730879578274571513306732436731227089367654112764845062434294155418881232532172252278670504561937249384659624066171637417773696604614634565162323 : Int) * 5664319584778676225727825925399245355167692837378053839820539877312483802335101798272843522579647748864183309182653119398929615037051364505 * 3091257107599246026406450472586868685271645039743384246240214909332759264780652439500351396801623907649765857772102334393000207011925295633360380427224626495488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082P07LogY) * q11EdgeS004G001082P07LogP6) / ((1 : Rat) - (q11EdgeS004G001082P07LogY ^ 2))))) = N3.frac (-877518042268407201730879578274571513306732436731227089367654112764845062434294155418881232532172252278670504561937249384659624066171637417773696604614634565162323) (3570401959277129160499450295837833331488750020903608804407448220279336950821653567622905863305875613335479565726778196223915239098773716456531239393444443602288640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3570401959277129160499450295837833331488750020903608804407448220279336950821653567622905863305875613335479565726778196223915239098773716456531239393444443602288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (859925437617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3570401959277129160499450295837833331488750020903608804407448220279336950821653567622905863305875613335479565726778196223915239098773716456531239393444443602288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-877518042268407201730879578274571513306732436731227089367654112764845062434294155418881232532172252278670504561937249384659624066171637417773696604614634565162323 : Int) * 859925437617 + (1 : Int) * 3570401959277129160499450295837833331488750020903608804407448220279336950821653567622905863305875613335479565726778196223915239098773716456531239393444443602288640) * (3570401959277129160499450295837833331488750020903608804407448220279336950821653567622905863305875613335479565726778196223915239098773716456531239393444443602288640 : Int) = (-877518042264255211566277259121475197377683571529132131230939499409298363122145509820407164793477826300745380357295681221043444586563183295279402343055824926168403 : Int) * 3570401959277129160499450295837833331488750020903608804407448220279336950821653567622905863305875613335479565726778196223915239098773716456531239393444443602288640 * 859925437617 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082P07LogY) * q11EdgeS004G001082P07LogP6) / ((1 : Rat) - (q11EdgeS004G001082P07LogY ^ 2))))) + ((q11EdgeS004G001082P07LogUp - q11EdgeS004G001082P07LogDown) / q11EdgeS004G001082P07LogDown)) = N3.frac (-877518042264255211566277259121475197377683571529132131230939499409298363122145509820407164793477826300745380357295681221043444586563183295279402343055824926168403) (3570401959277129160499450295837833331488750020903608804407448220279336950821653567622905863305875613335479565726778196223915239098773716456531239393444443602288640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G001082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3570401959277129160499450295837833331488750020903608804407448220279336950821653567622905863305875613335479565726778196223915239098773716456531239393444443602288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (340500064780915180253930120071204503201365472879753952446694204357083983499684674036303125696742593129680592129400081274405979070546504636433719577164120064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-877518042264255211566277259121475197377683571529132131230939499409298363122145509820407164793477826300745380357295681221043444586563183295279402343055824926168403 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3570401959277129160499450295837833331488750020903608804407448220279336950821653567622905863305875613335479565726778196223915239098773716456531239393444443602288640) * (340500064780915180253930120071204503201365472879753952446694204357083983499684674036303125696742593129680592129400081274405979070546504636433719577164120064000000000000000000000 : Int) = (152330017974318650661826098287134169862325280145294881478136063138017701383381757243543700601526922501240502096214381069693292339957589864087402243617371085412243745394855790877 : Int) * 3570401959277129160499450295837833331488750020903608804407448220279336950821653567622905863305875613335479565726778196223915239098773716456531239393444443602288640 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082P07LogY) * q11EdgeS004G001082P07LogP6) / ((1 : Rat) - (q11EdgeS004G001082P07LogY ^ 2))))) + ((q11EdgeS004G001082P07LogUp - q11EdgeS004G001082P07LogDown) / q11EdgeS004G001082P07LogDown)) + ((q11EdgeS004G001082P07LogK : Rat) * L2.hi)) = N3.frac (152330017974318650661826098287134169862325280145294881478136063138017701383381757243543700601526922501240502096214381069693292339957589864087402243617371085412243745394855790877) (340500064780915180253930120071204503201365472879753952446694204357083983499684674036303125696742593129680592129400081274405979070546504636433719577164120064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (340500064780915180253930120071204503201365472879753952446694204357083983499684674036303125696742593129680592129400081274405979070546504636433719577164120064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (491890144359 : Int) * 340500064780915180253930120071204503201365472879753952446694204357083983499684674036303125696742593129680592129400081274405979070546504636433719577164120064000000000000000000000 ≤ (152330017972034628479107603289432502150113485028109208030282934515546484110908935915892144463462495892033983664451501258353265678040548317180672014928792456804976247436344014563 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 245909082462815061698996059621357725644089319465366597487841295032535905089637480619358424755410460319658348645021725923902807716653100473342908795541283019750754394478779301888 rfl
  have hInt115 : (152330017972034628479107603289432502150113485028109208030282934515546484110908935915892144463462495892033983664451501258353265678040548317180672014928792456804976247436344014563 : Int) * 1099511627776 < ((491890144359 : Int)+1) * 340500064780915180253930120071204503201365472879753952446694204357083983499684674036303125696742593129680592129400081274405979070546504636433719577164120064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94590982318100118554934060449846777557276153414387354958852909324548078410047193416944700941332132810022243484378355350503171353893404163090810781622837044249245605521220698111 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082P07LogY) * q11EdgeS004G001082P07LogP6) / ((1 : Rat) - (q11EdgeS004G001082P07LogY ^ 2))))) + ((q11EdgeS004G001082P07LogK : Rat) * L2.lo))) = N3.frac (491890144359) 1099511627776 := root129_rdn_cert (491890144359 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (340500064780915180253930120071204503201365472879753952446694204357083983499684674036303125696742593129680592129400081274405979070546504636433719577164120064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((491890144368 : Int)-1) * 340500064780915180253930120071204503201365472879753952446694204357083983499684674036303125696742593129680592129400081274405979070546504636433719577164120064000000000000000000000 < (152330017974318650661826098287134169862325280145294881478136063138017701383381757243543700601526922501240502096214381069693292339957589864087402243617371085412243745394855790877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33217512212798551371429144135574462596994021103110682181912335140622731777532017031595314230217023939564374229741574596300955065921074776956973897970769011572794483950120599551 rfl
  have hInt119 : (152330017974318650661826098287134169862325280145294881478136063138017701383381757243543700601526922501240502096214381069693292339957589864087402243617371085412243745394855790877 : Int) * 1099511627776 ≤ (491890144368 : Int) * 340500064780915180253930120071204503201365472879753952446694204357083983499684674036303125696742593129680592129400081274405979070546504636433719577164120064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 307282552568116628882500975935630040604371451776643270264781869216461251722152657004707811466525569190116217899658506678105024004625429859476745679193351052427205516049879400448 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082P07LogY) * q11EdgeS004G001082P07LogP6) / ((1 : Rat) - (q11EdgeS004G001082P07LogY ^ 2))))) + ((q11EdgeS004G001082P07LogUp - q11EdgeS004G001082P07LogDown) / q11EdgeS004G001082P07LogDown)) + ((q11EdgeS004G001082P07LogK : Rat) * L2.hi))) = N3.frac (491890144368) 1099511627776 := root129_rup_cert (491890144368 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G001082P07LogPositive.lo = N3.frac (491890144359) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G001082P07LogPositive.hi = N3.frac (30743134023) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (491890144359 : Int) * 1099511627776 = (491890144359 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082P07LogY) * q11EdgeS004G001082P07LogP6) / ((1 : Rat) - (q11EdgeS004G001082P07LogY ^ 2))))) + ((q11EdgeS004G001082P07LogK : Rat) * L2.lo))) = q11EdgeS004G001082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (491890144368 : Int) * 68719476736 = (30743134023 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G001082P07LogY * q11EdgeS004G001082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082P07LogY) * q11EdgeS004G001082P07LogP6) / ((1 : Rat) - (q11EdgeS004G001082P07LogY ^ 2))))) + ((q11EdgeS004G001082P07LogUp - q11EdgeS004G001082P07LogDown) / q11EdgeS004G001082P07LogDown)) + ((q11EdgeS004G001082P07LogK : Rat) * L2.hi))) = q11EdgeS004G001082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G001082P07LogValue : QI := ⟨((491890144359 : Rat) / 1099511627776), ((30743134023 : Rat) / 68719476736)⟩
theorem q11EdgeS004G001082P07LogValue_exact : logI q11EdgeS004G001082P07LogArgument = q11EdgeS004G001082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G001082P07LogArgument q11EdgeS004G001082P07LogK q11EdgeS004G001082P07LogPositive q11EdgeS004G001082P07LogValue q11EdgeS004G001082P07LogK_exact q11EdgeS004G001082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P07LogArgument = N3.frac (696612706823614880732399229413018019954169) (445348944049987510967648736548360719140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (445348944049987510967648736548360719140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 445348944049987510967648736548360719140624 rfl
  have hInt7 : (0 : Int) * 445348944049987510967648736548360719140625 < (696612706823614880732399229413018019954169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 696612706823614880732399229413018019954168 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G001082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082P07LogPositive.lo = N3.frac (491890144359) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G001082P07LogPositive.hi = N3.frac (30743134023) (68719476736) := rfl
  have hBridge11 : q11EdgeS004G001082P07LogValue.lo = N3.frac (491890144359) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G001082P07LogValue.hi = N3.frac (30743134023) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (491890144359 : Int) * 1099511627776 = (491890144359 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G001082P07LogPositive.lo = q11EdgeS004G001082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30743134023 : Int) * 68719476736 = (30743134023 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS004G001082P07LogPositive.hi = q11EdgeS004G001082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G001082P07AtanMagnitude : Rat := ((746877042924494322763 : Rat) / 372541795743750000000)
def q11EdgeS004G001082P07AtanReduced : Rat := ((372541795743750000000 : Rat) / 746877042924494322763)
def q11EdgeS004G001082P07AtanRatio : Rat := ((-1793451436994322763 : Rat) / 1866295881592738645526)
def q11EdgeS004G001082P07AtanDown : Rat := ((-1056595971 : Rat) / 1099511627776)
def q11EdgeS004G001082P07AtanUp : Rat := ((-528297985 : Rat) / 549755813888)
def q11EdgeS004G001082P07AtanIndex : Nat := 2
theorem q11EdgeS004G001082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G001082P07AtanArgument = q11EdgeS004G001082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G001082P07AtanArgument = N3.frac (746877042924494322763) (372541795743750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (372541795743750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372541795743749999999 rfl
  have hInt5 : (0 : Int) * 372541795743750000000 ≤ (746877042924494322763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 746877042924494322763 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G001082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G001082P07AtanMagnitude = N3.frac (746877042924494322763) (372541795743750000000) := rfl
  have hInt8 : (372541795743750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (372541795743750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (746877042924494322763 : Int) * 372541795743750000000 = (746877042924494322763 : Int) * 372541795743750000000 := rfl
  have hBridge11 : q11EdgeS004G001082P07AtanArgument = q11EdgeS004G001082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G001082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G001082P07AtanMagnitude = q11EdgeS004G001082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G001082P07AtanMagnitude = N3.frac (746877042924494322763) (372541795743750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (372541795743750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372541795743749999999 rfl
  have hInt5 : (1 : Int) * 372541795743750000000 < (746877042924494322763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374335247180744322762 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G001082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (372541795743750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (746877042924494322763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (746877042924494322763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 372541795743750000000 * (746877042924494322763 : Int) = (372541795743750000000 : Int) * 1 * (746877042924494322763 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G001082P07AtanMagnitude) = N3.frac (372541795743750000000) (746877042924494322763) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G001082P07AtanReduced = N3.frac (372541795743750000000) (746877042924494322763) := rfl
  have hInt14 : (746877042924494322763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (746877042924494322763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (372541795743750000000 : Int) * 746877042924494322763 = (372541795743750000000 : Int) * 746877042924494322763 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G001082P07AtanMagnitude) = q11EdgeS004G001082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G001082P07AtanIndex_exact : atIdx q11EdgeS004G001082P07AtanReduced = q11EdgeS004G001082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G001082P07AtanReduced = N3.frac (372541795743750000000) (746877042924494322763) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (746877042924494322763 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 746877042924494322762 rfl
  have hInt12 : (1 : Int) * 746877042924494322763 ≤ (372541795743750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2233457323025505677237 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G001082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (746877042924494322763 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 746877042924494322762 rfl
  have hInt24 : (3 : Int) * 746877042924494322763 ≤ (372541795743750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 739703237176517031711 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G001082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (746877042924494322763 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 746877042924494322762 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (372541795743750000000 : Int) * 8 < (5 : Int) * 746877042924494322763 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754050848672471613814 rfl
  have hBridge37 : q11EdgeS004G001082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G001082P07AtanIndex]
theorem q11EdgeS004G001082P07AtanRatio_exact : (q11EdgeS004G001082P07AtanReduced - (q11EdgeS004G001082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G001082P07AtanReduced * ((q11EdgeS004G001082P07AtanIndex : Rat) / 4)) = q11EdgeS004G001082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G001082P07AtanReduced = N3.frac (372541795743750000000) (746877042924494322763) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G001082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G001082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G001082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G001082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (746877042924494322763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1493754085848988645526 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((372541795743750000000 : Int) * 2 - (1 : Int) * 746877042924494322763) * (1493754085848988645526 : Int) = (-1793451436994322763 : Int) * 746877042924494322763 * 2 := rfl
  have hBridge16 : (q11EdgeS004G001082P07AtanReduced - ((q11EdgeS004G001082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1793451436994322763) (1493754085848988645526) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (746877042924494322763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (746877042924494322763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (372541795743750000000 : Int) * (1 : Int) * (746877042924494322763 : Int) = (186270897871875000000 : Int) * 746877042924494322763 * 2 := rfl
  have hBridge22 : (q11EdgeS004G001082P07AtanReduced * ((q11EdgeS004G001082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (186270897871875000000) (746877042924494322763) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (746877042924494322763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (746877042924494322763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 746877042924494322763 + (186270897871875000000 : Int) * 1) * (746877042924494322763 : Int) = (933147940796369322763 : Int) * 1 * 746877042924494322763 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G001082P07AtanReduced * ((q11EdgeS004G001082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (933147940796369322763) (746877042924494322763) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1493754085848988645526 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (746877042924494322763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1866295881592738645526 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (933147940796369322763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1793451436994322763 : Int) * 746877042924494322763 * (1866295881592738645526 : Int) = (-1793451436994322763 : Int) * 1493754085848988645526 * (933147940796369322763 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G001082P07AtanReduced - ((q11EdgeS004G001082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082P07AtanReduced * ((q11EdgeS004G001082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1793451436994322763) (1866295881592738645526) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G001082P07AtanRatio = N3.frac (-1793451436994322763) (1866295881592738645526) := rfl
  have hInt35 : (1866295881592738645526 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1866295881592738645526 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1793451436994322763 : Int) * 1866295881592738645526 = (-1793451436994322763 : Int) * 1866295881592738645526 := rfl
  have hBridge38 : ((q11EdgeS004G001082P07AtanReduced - ((q11EdgeS004G001082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082P07AtanReduced * ((q11EdgeS004G001082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G001082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G001082P07AtanDown_exact : rdn q11EdgeS004G001082P07AtanRatio = q11EdgeS004G001082P07AtanDown := by
  have hBridge1 : q11EdgeS004G001082P07AtanRatio = N3.frac (-1793451436994322763) (1866295881592738645526) := rfl
  have hInt2 : 0 < (1866295881592738645526 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-1056595971 : Int) * 1866295881592738645526 ≤ (-1793451436994322763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 357946589701908910658 rfl
  have hInt4 : (-1793451436994322763 : Int) * 1099511627776 < ((-1056595971 : Int)+1) * 1866295881592738645526 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1508349291890829734867 rfl
  have hBridge5 : (rdn q11EdgeS004G001082P07AtanRatio) = N3.frac (-1056595971) 1099511627776 := root129_rdn_cert (-1056595971 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082P07AtanDown = N3.frac (-1056595971) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-1056595971 : Int) * 1099511627776 = (-1056595971 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G001082P07AtanRatio) = q11EdgeS004G001082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G001082P07AtanUp_exact : rup q11EdgeS004G001082P07AtanRatio = q11EdgeS004G001082P07AtanUp := by
  have hBridge1 : q11EdgeS004G001082P07AtanRatio = N3.frac (-1793451436994322763) (1866295881592738645526) := rfl
  have hInt2 : 0 < (1866295881592738645526 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-1056595970 : Int)-1) * 1866295881592738645526 < (-1793451436994322763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 357946589701908910657 rfl
  have hInt4 : (-1793451436994322763 : Int) * 1099511627776 ≤ (-1056595970 : Int) * 1866295881592738645526 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1508349291890829734868 rfl
  have hBridge5 : (rup q11EdgeS004G001082P07AtanRatio) = N3.frac (-1056595970) 1099511627776 := root129_rup_cert (-1056595970 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082P07AtanUp = N3.frac (-528297985) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-1056595970 : Int) * 549755813888 = (-528297985 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G001082P07AtanRatio) = q11EdgeS004G001082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G001082P07AtanH0 : Rat := ((994165897039276749098781616194252322308475959399949589625409546090874077309591525726849189368859221290191761579697317263077 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G001082P07AtanH1 : Rat := ((822354553182510313729173285691089624702319838419681446052806176031927454574817234328787157449409289 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G001082P07AtanH2 : Rat := ((136047134249274733202993700355670963265038394709494771061585523745575099477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G001082P07AtanH3 : Rat := ((16076506463738958049242853508191771779112225702455 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G001082P07AtanH4 : Rat := ((13298173968205507520872367 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G001082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082P07AtanP1 : Rat := ((1116395045933432841 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G001082P07AtanP2 : Rat := ((1246337898584711622936642558657331281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G001082P07AtanP3 : Rat := ((1391405455539057294122273350784637521560924528101999321 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G001082P07AtanP4 : Rat := ((1553358157448554914475935029465842406393190589697847833410598008981100961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G001082P07AtanP5 : Rat := ((1734161351535852066929062563801379519933954285937177823579704502439515830537310830334060201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G001082P07AtanP6 : Rat := ((1936009141703851544489123920912173474614610737087945585014732512473866249063522190972697107986894837484461041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G001082P07AtanH6_exact : hsum (-q11EdgeS004G001082P07AtanDown ^ 2) 6 0 = q11EdgeS004G001082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G001082P07AtanDown = N3.frac (-1056595971) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1056595971 : Int) * (-1056595971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1116395045933432841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanDown) = N3.frac (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P07AtanDown ^ 2) = (q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanDown) := pow_two q11EdgeS004G001082P07AtanDown
  have hBridge8 : (q11EdgeS004G001082P07AtanDown ^ 2) = N3.frac (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P07AtanDown ^ 2)) = N3.frac (-1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G001082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G001082P07AtanH5_exact : hsum (-q11EdgeS004G001082P07AtanDown ^ 2) 5 1 = q11EdgeS004G001082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G001082P07AtanDown = N3.frac (-1056595971) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1056595971 : Int) * (-1056595971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1116395045933432841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanDown) = N3.frac (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P07AtanDown ^ 2) = (q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanDown) := pow_two q11EdgeS004G001082P07AtanDown
  have hBridge8 : (q11EdgeS004G001082P07AtanDown ^ 2) = N3.frac (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P07AtanDown ^ 2)) = N3.frac (-1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1116395045933432841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P07AtanDown ^ 2)) * q11EdgeS004G001082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082P07AtanDown ^ 2)) * q11EdgeS004G001082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082P07AtanDown ^ 2)) * q11EdgeS004G001082P07AtanH6)) = q11EdgeS004G001082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P07AtanDown ^ 2) 5 0 q11EdgeS004G001082P07AtanH6 q11EdgeS004G001082P07AtanH5 q11EdgeS004G001082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_caa6ba94dc971774 : q11EdgeS004G001082P07AtanH4 = N3.frac (13298173968205507520872367) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G001082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P07AtanH4_exact : hsum (-q11EdgeS004G001082P07AtanDown ^ 2) 4 2 = q11EdgeS004G001082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G001082P07AtanDown = N3.frac (-1056595971) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1056595971 : Int) * (-1056595971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1116395045933432841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanDown) = N3.frac (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P07AtanDown ^ 2) = (q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanDown) := pow_two q11EdgeS004G001082P07AtanDown
  have hBridge8 : (q11EdgeS004G001082P07AtanDown ^ 2) = N3.frac (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P07AtanDown ^ 2)) = N3.frac (-1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P07AtanH4 = N3.frac (13298173968205507520872367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_caa6ba94dc971774
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1116395045933432841 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1116395045933432841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P07AtanDown ^ 2)) * q11EdgeS004G001082P07AtanH5) = N3.frac (-1116395045933432841) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1116395045933432841 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298173968205507520872367 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082P07AtanDown ^ 2)) * q11EdgeS004G001082P07AtanH5)) = N3.frac (13298173968205507520872367) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298173968205507520872367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298173968205507520872367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082P07AtanDown ^ 2)) * q11EdgeS004G001082P07AtanH5)) = q11EdgeS004G001082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P07AtanDown ^ 2) 4 1 q11EdgeS004G001082P07AtanH5 q11EdgeS004G001082P07AtanH4 q11EdgeS004G001082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4e8224cf5e92c6b9 : q11EdgeS004G001082P07AtanH3 = N3.frac (16076506463738958049242853508191771779112225702455) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G001082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P07AtanH3_exact : hsum (-q11EdgeS004G001082P07AtanDown ^ 2) 3 3 = q11EdgeS004G001082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G001082P07AtanDown = N3.frac (-1056595971) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1056595971 : Int) * (-1056595971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1116395045933432841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanDown) = N3.frac (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P07AtanDown ^ 2) = (q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanDown) := pow_two q11EdgeS004G001082P07AtanDown
  have hBridge8 : (q11EdgeS004G001082P07AtanDown ^ 2) = N3.frac (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P07AtanDown ^ 2)) = N3.frac (-1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P07AtanH3 = N3.frac (16076506463738958049242853508191771779112225702455) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4e8224cf5e92c6b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P07AtanH4 = N3.frac (13298173968205507520872367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_caa6ba94dc971774
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1116395045933432841 : Int) * (13298173968205507520872367 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1649557282007285382807383905919586147467183 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P07AtanDown ^ 2)) * q11EdgeS004G001082P07AtanH4) = N3.frac (-1649557282007285382807383905919586147467183) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1649557282007285382807383905919586147467183 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076506463738958049242853508191771779112225702455 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082P07AtanDown ^ 2)) * q11EdgeS004G001082P07AtanH4)) = N3.frac (16076506463738958049242853508191771779112225702455) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076506463738958049242853508191771779112225702455 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076506463738958049242853508191771779112225702455 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082P07AtanDown ^ 2)) * q11EdgeS004G001082P07AtanH4)) = q11EdgeS004G001082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P07AtanDown ^ 2) 3 2 q11EdgeS004G001082P07AtanH4 q11EdgeS004G001082P07AtanH3 q11EdgeS004G001082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0fd328cf0187e21b : q11EdgeS004G001082P07AtanH2 = N3.frac (136047134249274733202993700355670963265038394709494771061585523745575099477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G001082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P07AtanH2_exact : hsum (-q11EdgeS004G001082P07AtanDown ^ 2) 2 4 = q11EdgeS004G001082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G001082P07AtanDown = N3.frac (-1056595971) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1056595971 : Int) * (-1056595971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1116395045933432841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanDown) = N3.frac (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P07AtanDown ^ 2) = (q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanDown) := pow_two q11EdgeS004G001082P07AtanDown
  have hBridge8 : (q11EdgeS004G001082P07AtanDown ^ 2) = N3.frac (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P07AtanDown ^ 2)) = N3.frac (-1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P07AtanH2 = N3.frac (136047134249274733202993700355670963265038394709494771061585523745575099477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0fd328cf0187e21b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P07AtanH3 = N3.frac (16076506463738958049242853508191771779112225702455) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4e8224cf5e92c6b9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1116395045933432841 : Int) * (16076506463738958049242853508191771779112225702455 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-17947732172034984041440306752490735573069985577742755630750791324655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P07AtanDown ^ 2)) * q11EdgeS004G001082P07AtanH3) = N3.frac (-17947732172034984041440306752490735573069985577742755630750791324655) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-17947732172034984041440306752490735573069985577742755630750791324655 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136047134249274733202993700355670963265038394709494771061585523745575099477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082P07AtanDown ^ 2)) * q11EdgeS004G001082P07AtanH3)) = N3.frac (136047134249274733202993700355670963265038394709494771061585523745575099477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136047134249274733202993700355670963265038394709494771061585523745575099477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136047134249274733202993700355670963265038394709494771061585523745575099477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082P07AtanDown ^ 2)) * q11EdgeS004G001082P07AtanH3)) = q11EdgeS004G001082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P07AtanDown ^ 2) 2 3 q11EdgeS004G001082P07AtanH3 q11EdgeS004G001082P07AtanH2 q11EdgeS004G001082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_70c802f4b3718e9d : q11EdgeS004G001082P07AtanH1 = N3.frac (822354553182510313729173285691089624702319838419681446052806176031927454574817234328787157449409289) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G001082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P07AtanH1_exact : hsum (-q11EdgeS004G001082P07AtanDown ^ 2) 1 5 = q11EdgeS004G001082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G001082P07AtanDown = N3.frac (-1056595971) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1056595971 : Int) * (-1056595971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1116395045933432841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanDown) = N3.frac (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P07AtanDown ^ 2) = (q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanDown) := pow_two q11EdgeS004G001082P07AtanDown
  have hBridge8 : (q11EdgeS004G001082P07AtanDown ^ 2) = N3.frac (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P07AtanDown ^ 2)) = N3.frac (-1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P07AtanH1 = N3.frac (822354553182510313729173285691089624702319838419681446052806176031927454574817234328787157449409289) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_70c802f4b3718e9d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P07AtanH2 = N3.frac (136047134249274733202993700355670963265038394709494771061585523745575099477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0fd328cf0187e21b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1116395045933432841 : Int) * (136047134249274733202993700355670963265038394709494771061585523745575099477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-151882346689330970023728062646473240467562543290125601614326542379950243125810017748673724157 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P07AtanDown ^ 2)) * q11EdgeS004G001082P07AtanH2) = N3.frac (-151882346689330970023728062646473240467562543290125601614326542379950243125810017748673724157) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-151882346689330970023728062646473240467562543290125601614326542379950243125810017748673724157 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822354553182510313729173285691089624702319838419681446052806176031927454574817234328787157449409289 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082P07AtanDown ^ 2)) * q11EdgeS004G001082P07AtanH2)) = N3.frac (822354553182510313729173285691089624702319838419681446052806176031927454574817234328787157449409289) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822354553182510313729173285691089624702319838419681446052806176031927454574817234328787157449409289 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822354553182510313729173285691089624702319838419681446052806176031927454574817234328787157449409289 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082P07AtanDown ^ 2)) * q11EdgeS004G001082P07AtanH2)) = q11EdgeS004G001082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P07AtanDown ^ 2) 1 4 q11EdgeS004G001082P07AtanH2 q11EdgeS004G001082P07AtanH1 q11EdgeS004G001082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_975d9d36247bcaec : q11EdgeS004G001082P07AtanH0 = N3.frac (994165897039276749098781616194252322308475959399949589625409546090874077309591525726849189368859221290191761579697317263077) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G001082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P07AtanH0_exact : hsum (-q11EdgeS004G001082P07AtanDown ^ 2) 0 6 = q11EdgeS004G001082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G001082P07AtanDown = N3.frac (-1056595971) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1056595971 : Int) * (-1056595971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1116395045933432841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanDown) = N3.frac (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082P07AtanDown ^ 2) = (q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanDown) := pow_two q11EdgeS004G001082P07AtanDown
  have hBridge8 : (q11EdgeS004G001082P07AtanDown ^ 2) = N3.frac (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082P07AtanDown ^ 2)) = N3.frac (-1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082P07AtanH0 = N3.frac (994165897039276749098781616194252322308475959399949589625409546090874077309591525726849189368859221290191761579697317263077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_975d9d36247bcaec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082P07AtanH1 = N3.frac (822354553182510313729173285691089624702319838419681446052806176031927454574817234328787157449409289) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_70c802f4b3718e9d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1116395045933432841 : Int) * (822354553182510313729173285691089624702319838419681446052806176031927454574817234328787157449409289 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-306024183057918747265026907249308460770839301462814394306177275257166892334205564271643993843812630959629810467686683 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082P07AtanDown ^ 2)) * q11EdgeS004G001082P07AtanH1) = N3.frac (-306024183057918747265026907249308460770839301462814394306177275257166892334205564271643993843812630959629810467686683) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-306024183057918747265026907249308460770839301462814394306177275257166892334205564271643993843812630959629810467686683 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994165897039276749098781616194252322308475959399949589625409546090874077309591525726849189368859221290191761579697317263077 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082P07AtanDown ^ 2)) * q11EdgeS004G001082P07AtanH1)) = N3.frac (994165897039276749098781616194252322308475959399949589625409546090874077309591525726849189368859221290191761579697317263077) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994165897039276749098781616194252322308475959399949589625409546090874077309591525726849189368859221290191761579697317263077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994165897039276749098781616194252322308475959399949589625409546090874077309591525726849189368859221290191761579697317263077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082P07AtanDown ^ 2)) * q11EdgeS004G001082P07AtanH1)) = q11EdgeS004G001082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082P07AtanDown ^ 2) 0 5 q11EdgeS004G001082P07AtanH1 q11EdgeS004G001082P07AtanH0 q11EdgeS004G001082P07AtanH1_exact hBridge33
theorem q11EdgeS004G001082P07AtanP0_exact : (q11EdgeS004G001082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G001082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G001082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_44b4ef9b0e09879f : q11EdgeS004G001082P07AtanP1 = N3.frac (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G001082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P07AtanP1_exact : (q11EdgeS004G001082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G001082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G001082P07AtanP1 = N3.frac (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_44b4ef9b0e09879f
  have hBridge2 : q11EdgeS004G001082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082P07AtanDown = N3.frac (-1056595971) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1056595971 : Int) * (-1056595971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1116395045933432841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanDown) = N3.frac (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P07AtanDown ^ 2) = (q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanDown) := pow_two q11EdgeS004G001082P07AtanDown
  have hBridge10 : (q11EdgeS004G001082P07AtanDown ^ 2) = N3.frac (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1116395045933432841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1116395045933432841 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P07AtanP0 * (q11EdgeS004G001082P07AtanDown ^ 2)) = N3.frac (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1116395045933432841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1116395045933432841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P07AtanP0 * (q11EdgeS004G001082P07AtanDown ^ 2)) = q11EdgeS004G001082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P07AtanDown ^ 2) 0 q11EdgeS004G001082P07AtanP0 q11EdgeS004G001082P07AtanP1 q11EdgeS004G001082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cd53499a92d89887 : q11EdgeS004G001082P07AtanP2 = N3.frac (1246337898584711622936642558657331281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G001082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P07AtanP2_exact : (q11EdgeS004G001082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G001082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G001082P07AtanP2 = N3.frac (1246337898584711622936642558657331281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cd53499a92d89887
  have hBridge2 : q11EdgeS004G001082P07AtanP1 = N3.frac (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_44b4ef9b0e09879f
  have hBridge3 : q11EdgeS004G001082P07AtanDown = N3.frac (-1056595971) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1056595971 : Int) * (-1056595971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1116395045933432841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanDown) = N3.frac (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P07AtanDown ^ 2) = (q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanDown) := pow_two q11EdgeS004G001082P07AtanDown
  have hBridge10 : (q11EdgeS004G001082P07AtanDown ^ 2) = N3.frac (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1116395045933432841 : Int) * (1116395045933432841 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1246337898584711622936642558657331281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P07AtanP1 * (q11EdgeS004G001082P07AtanDown ^ 2)) = N3.frac (1246337898584711622936642558657331281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1246337898584711622936642558657331281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1246337898584711622936642558657331281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P07AtanP1 * (q11EdgeS004G001082P07AtanDown ^ 2)) = q11EdgeS004G001082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P07AtanDown ^ 2) 1 q11EdgeS004G001082P07AtanP1 q11EdgeS004G001082P07AtanP2 q11EdgeS004G001082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_321c743ba58258eb : q11EdgeS004G001082P07AtanP3 = N3.frac (1391405455539057294122273350784637521560924528101999321) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G001082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P07AtanP3_exact : (q11EdgeS004G001082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G001082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G001082P07AtanP3 = N3.frac (1391405455539057294122273350784637521560924528101999321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_321c743ba58258eb
  have hBridge2 : q11EdgeS004G001082P07AtanP2 = N3.frac (1246337898584711622936642558657331281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cd53499a92d89887
  have hBridge3 : q11EdgeS004G001082P07AtanDown = N3.frac (-1056595971) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1056595971 : Int) * (-1056595971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1116395045933432841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanDown) = N3.frac (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P07AtanDown ^ 2) = (q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanDown) := pow_two q11EdgeS004G001082P07AtanDown
  have hBridge10 : (q11EdgeS004G001082P07AtanDown ^ 2) = N3.frac (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1246337898584711622936642558657331281 : Int) * (1116395045933432841 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1391405455539057294122273350784637521560924528101999321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P07AtanP2 * (q11EdgeS004G001082P07AtanDown ^ 2)) = N3.frac (1391405455539057294122273350784637521560924528101999321) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1391405455539057294122273350784637521560924528101999321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1391405455539057294122273350784637521560924528101999321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P07AtanP2 * (q11EdgeS004G001082P07AtanDown ^ 2)) = q11EdgeS004G001082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P07AtanDown ^ 2) 2 q11EdgeS004G001082P07AtanP2 q11EdgeS004G001082P07AtanP3 q11EdgeS004G001082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5da0464c6b8b3992 : q11EdgeS004G001082P07AtanP4 = N3.frac (1553358157448554914475935029465842406393190589697847833410598008981100961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G001082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P07AtanP4_exact : (q11EdgeS004G001082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G001082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G001082P07AtanP4 = N3.frac (1553358157448554914475935029465842406393190589697847833410598008981100961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5da0464c6b8b3992
  have hBridge2 : q11EdgeS004G001082P07AtanP3 = N3.frac (1391405455539057294122273350784637521560924528101999321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_321c743ba58258eb
  have hBridge3 : q11EdgeS004G001082P07AtanDown = N3.frac (-1056595971) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1056595971 : Int) * (-1056595971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1116395045933432841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanDown) = N3.frac (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P07AtanDown ^ 2) = (q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanDown) := pow_two q11EdgeS004G001082P07AtanDown
  have hBridge10 : (q11EdgeS004G001082P07AtanDown ^ 2) = N3.frac (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1391405455539057294122273350784637521560924528101999321 : Int) * (1116395045933432841 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1553358157448554914475935029465842406393190589697847833410598008981100961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P07AtanP3 * (q11EdgeS004G001082P07AtanDown ^ 2)) = N3.frac (1553358157448554914475935029465842406393190589697847833410598008981100961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1553358157448554914475935029465842406393190589697847833410598008981100961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1553358157448554914475935029465842406393190589697847833410598008981100961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P07AtanP3 * (q11EdgeS004G001082P07AtanDown ^ 2)) = q11EdgeS004G001082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P07AtanDown ^ 2) 3 q11EdgeS004G001082P07AtanP3 q11EdgeS004G001082P07AtanP4 q11EdgeS004G001082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6ad7a2778171dd63 : q11EdgeS004G001082P07AtanP5 = N3.frac (1734161351535852066929062563801379519933954285937177823579704502439515830537310830334060201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G001082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P07AtanP5_exact : (q11EdgeS004G001082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G001082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G001082P07AtanP5 = N3.frac (1734161351535852066929062563801379519933954285937177823579704502439515830537310830334060201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6ad7a2778171dd63
  have hBridge2 : q11EdgeS004G001082P07AtanP4 = N3.frac (1553358157448554914475935029465842406393190589697847833410598008981100961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5da0464c6b8b3992
  have hBridge3 : q11EdgeS004G001082P07AtanDown = N3.frac (-1056595971) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1056595971 : Int) * (-1056595971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1116395045933432841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanDown) = N3.frac (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P07AtanDown ^ 2) = (q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanDown) := pow_two q11EdgeS004G001082P07AtanDown
  have hBridge10 : (q11EdgeS004G001082P07AtanDown ^ 2) = N3.frac (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1553358157448554914475935029465842406393190589697847833410598008981100961 : Int) * (1116395045933432841 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1734161351535852066929062563801379519933954285937177823579704502439515830537310830334060201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P07AtanP4 * (q11EdgeS004G001082P07AtanDown ^ 2)) = N3.frac (1734161351535852066929062563801379519933954285937177823579704502439515830537310830334060201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1734161351535852066929062563801379519933954285937177823579704502439515830537310830334060201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1734161351535852066929062563801379519933954285937177823579704502439515830537310830334060201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P07AtanP4 * (q11EdgeS004G001082P07AtanDown ^ 2)) = q11EdgeS004G001082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P07AtanDown ^ 2) 4 q11EdgeS004G001082P07AtanP4 q11EdgeS004G001082P07AtanP5 q11EdgeS004G001082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2b98e1196a77328d : q11EdgeS004G001082P07AtanP6 = N3.frac (1936009141703851544489123920912173474614610737087945585014732512473866249063522190972697107986894837484461041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G001082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P07AtanP6_exact : (q11EdgeS004G001082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G001082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G001082P07AtanP6 = N3.frac (1936009141703851544489123920912173474614610737087945585014732512473866249063522190972697107986894837484461041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2b98e1196a77328d
  have hBridge2 : q11EdgeS004G001082P07AtanP5 = N3.frac (1734161351535852066929062563801379519933954285937177823579704502439515830537310830334060201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6ad7a2778171dd63
  have hBridge3 : q11EdgeS004G001082P07AtanDown = N3.frac (-1056595971) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1056595971 : Int) * (-1056595971 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1116395045933432841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanDown) = N3.frac (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082P07AtanDown ^ 2) = (q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanDown) := pow_two q11EdgeS004G001082P07AtanDown
  have hBridge10 : (q11EdgeS004G001082P07AtanDown ^ 2) = N3.frac (1116395045933432841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1734161351535852066929062563801379519933954285937177823579704502439515830537310830334060201 : Int) * (1116395045933432841 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1936009141703851544489123920912173474614610737087945585014732512473866249063522190972697107986894837484461041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082P07AtanP5 * (q11EdgeS004G001082P07AtanDown ^ 2)) = N3.frac (1936009141703851544489123920912173474614610737087945585014732512473866249063522190972697107986894837484461041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1936009141703851544489123920912173474614610737087945585014732512473866249063522190972697107986894837484461041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1936009141703851544489123920912173474614610737087945585014732512473866249063522190972697107986894837484461041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082P07AtanP5 * (q11EdgeS004G001082P07AtanDown ^ 2)) = q11EdgeS004G001082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082P07AtanDown ^ 2) 5 q11EdgeS004G001082P07AtanP5 q11EdgeS004G001082P07AtanP6 q11EdgeS004G001082P07AtanP5_exact hBridge19
def q11EdgeS004G001082P07AtanSeries : QI := ⟨((-16508621756713978251010645312969973266278081768904014313079171110938996947657938864884149077307875498599783794505145417070008090275852969139798225856291074131 : Rat) / (5005 * 2 ^ 520)), ((-16508621741089626756679104194905079129588188225245818243882202098009162008372184580535065193704514104558608851254093572868217804501360996178138748407468068781 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G001082P07AtanShifted : QI := ⟨((758034329345844731595408740478196246960278866437745001966088177169475718368304585108268274558395493251509829626377017141724534147028412655067631042881243537651351938208931357 : Rat) / (477313995361328125 * 2 ^ 520)), ((151606865869466957174022366558441025228016773735649269378878450307619860942152574261395188299817984065655319052640636694565619001056219503444700625164423792721824771983951559 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G001082P07AtanPositive : QI := ⟨((363090311429655196825376936283012273814859511018393543018627823618438298039729684685462721649068401522937499302867209847883919120271160394490938752138130521577840110952626489 : Rat) / (95462799072265625 * 2 ^ 520)), ((1815451557149766038409779433725330343283810564548780126899865339181037846176788646274681850011539132765049645557207790723793250386637705912311132028137606229962927116766372323 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G001082P07AtanValue : QI := ⟨((152297435567 : Rat) / 137438953472), ((609189742269 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_d263afc263e01f10 : q11EdgeS004G001082P07AtanSeries.lo = N3.frac (-16508621756713978251010645312969973266278081768904014313079171110938996947657938864884149077307875498599783794505145417070008090275852969139798225856291074131) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0a1c248bcae231dd : q11EdgeS004G001082P07AtanSeries.hi = N3.frac (-16508621741089626756679104194905079129588188225245818243882202098009162008372184580535065193704514104558608851254093572868217804501360996178138748407468068781) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P07AtanSeries_exact : atser q11EdgeS004G001082P07AtanRatio = q11EdgeS004G001082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G001082P07AtanRatio q11EdgeS004G001082P07AtanDown q11EdgeS004G001082P07AtanUp q11EdgeS004G001082P07AtanH0 q11EdgeS004G001082P07AtanP6 q11EdgeS004G001082P07AtanSeries
    q11EdgeS004G001082P07AtanDown_exact q11EdgeS004G001082P07AtanUp_exact q11EdgeS004G001082P07AtanH0_exact q11EdgeS004G001082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P07AtanDown = N3.frac (-1056595971) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G001082P07AtanUp = N3.frac (-528297985) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G001082P07AtanH0 = N3.frac (994165897039276749098781616194252322308475959399949589625409546090874077309591525726849189368859221290191761579697317263077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_975d9d36247bcaec
  have hBridge7 : q11EdgeS004G001082P07AtanP6 = N3.frac (1936009141703851544489123920912173474614610737087945585014732512473866249063522190972697107986894837484461041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2b98e1196a77328d
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-1056595971 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1056595970 rfl
  have hBridge11 : q11EdgeS004G001082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-1056595971 : Int) * (994165897039276749098781616194252322308475959399949589625409546090874077309591525726849189368859221290191761579697317263077 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-1050431681317300641851750536679715357108529117852346314001311125624556349953656925738731700011752686081414037102500780819675905262767 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanH0) = N3.frac (-1050431681317300641851750536679715357108529117852346314001311125624556349953656925738731700011752686081414037102500780819675905262767) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G001082P07AtanDown) = N3.frac (1056595971) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-1056595971) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1056595971 : Int) * (1936009141703851544489123920912173474614610737087945585014732512473866249063522190972697107986894837484461041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2045579458943457617089335588155525138130868482540463577793804348322594321553400070050844335302305006086781311027065811 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G001082P07AtanDown) * q11EdgeS004G001082P07AtanP6) = N3.frac (2045579458943457617089335588155525138130868482540463577793804348322594321553400070050844335302305006086781311027065811) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2045579458943457617089335588155525138130868482540463577793804348322594321553400070050844335302305006086781311027065811 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2045579458943457617089335588155525138130868482540463577793804348322594321553400070050844335302305006086781311027065811 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G001082P07AtanDown) * q11EdgeS004G001082P07AtanP6) / (13 : Rat)) = N3.frac (2045579458943457617089335588155525138130868482540463577793804348322594321553400070050844335302305006086781311027065811) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-1050431681317300641851750536679715357108529117852346314001311125624556349953656925738731700011752686081414037102500780819675905262767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2045579458943457617089335588155525138130868482540463577793804348322594321553400070050844335302305006086781311027065811 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-16508621756713978251010645312969973266278081768904014313079171110938996947657938864884149077307875498599783794505145417070008090275852969139798225856291074131 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanH0) - (((-q11EdgeS004G001082P07AtanDown) * q11EdgeS004G001082P07AtanP6) / (13 : Rat))) = N3.frac (-16508621756713978251010645312969973266278081768904014313079171110938996947657938864884149077307875498599783794505145417070008090275852969139798225856291074131) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-1050431681317300641851750536679715357108529117852346314001311125624556349953656925738731700011752686081414037102500780819675905262767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2045579458943457617089335588155525138130868482540463577793804348322594321553400070050844335302305006086781311027065811 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-16508621756713978251010645312969973264702985585517551947920382708059242591297170133327992122406646150391386166909027363130857952093078114452976616365450399661 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanH0) + (((-q11EdgeS004G001082P07AtanDown) * q11EdgeS004G001082P07AtanP6) / (13 : Rat))) = N3.frac (-16508621756713978251010645312969973264702985585517551947920382708059242591297170133327992122406646150391386166909027363130857952093078114452976616365450399661) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-528297985 : Int) * 1099511627776 - (-1056595971 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G001082P07AtanUp - q11EdgeS004G001082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-16508621756713978251010645312969973264702985585517551947920382708059242591297170133327992122406646150391386166909027363130857952093078114452976616365450399661 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-16508621741089626756679104194905079129588188225245818243882202098009162008372184580535065193704514104558608851254093572868217804501360996178138748407468068781 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanH0) + (((-q11EdgeS004G001082P07AtanDown) * q11EdgeS004G001082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G001082P07AtanUp - q11EdgeS004G001082P07AtanDown)) = N3.frac (-16508621741089626756679104194905079129588188225245818243882202098009162008372184580535065193704514104558608851254093572868217804501360996178138748407468068781) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G001082P07AtanSeries.lo = N3.frac (-16508621756713978251010645312969973266278081768904014313079171110938996947657938864884149077307875498599783794505145417070008090275852969139798225856291074131) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d263afc263e01f10
  have hBridge53 : q11EdgeS004G001082P07AtanSeries.hi = N3.frac (-16508621741089626756679104194905079129588188225245818243882202098009162008372184580535065193704514104558608851254093572868217804501360996178138748407468068781) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a1c248bcae231dd
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-16508621756713978251010645312969973266278081768904014313079171110938996947657938864884149077307875498599783794505145417070008090275852969139798225856291074131 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-16508621756713978251010645312969973266278081768904014313079171110938996947657938864884149077307875498599783794505145417070008090275852969139798225856291074131 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanH0) - (((-q11EdgeS004G001082P07AtanDown) * q11EdgeS004G001082P07AtanP6) / (13 : Rat))) = q11EdgeS004G001082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-16508621741089626756679104194905079129588188225245818243882202098009162008372184580535065193704514104558608851254093572868217804501360996178138748407468068781 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-16508621741089626756679104194905079129588188225245818243882202098009162008372184580535065193704514104558608851254093572868217804501360996178138748407468068781 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G001082P07AtanDown * q11EdgeS004G001082P07AtanH0) + (((-q11EdgeS004G001082P07AtanDown) * q11EdgeS004G001082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G001082P07AtanUp - q11EdgeS004G001082P07AtanDown)) = q11EdgeS004G001082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2b5cca21549feed0 : q11EdgeS004G001082P07AtanShifted.lo = N3.frac (758034329345844731595408740478196246960278866437745001966088177169475718368304585108268274558395493251509829626377017141724534147028412655067631042881243537651351938208931357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f02a2a4b52c0e29e : q11EdgeS004G001082P07AtanShifted.hi = N3.frac (151606865869466957174022366558441025228016773735649269378878450307619860942152574261395188299817984065655319052640636694565619001056219503444700625164423792721824771983951559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P07AtanShifted_exact : atanS q11EdgeS004G001082P07AtanReduced = q11EdgeS004G001082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G001082P07AtanReduced q11EdgeS004G001082P07AtanRatio q11EdgeS004G001082P07AtanIndex q11EdgeS004G001082P07AtanSeries q11EdgeS004G001082P07AtanShifted
    q11EdgeS004G001082P07AtanIndex_exact q11EdgeS004G001082P07AtanRatio_exact q11EdgeS004G001082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G001082P07AtanSeries.lo = N3.frac (-16508621756713978251010645312969973266278081768904014313079171110938996947657938864884149077307875498599783794505145417070008090275852969139798225856291074131) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d263afc263e01f10
  have hBridge9 : q11EdgeS004G001082P07AtanSeries.hi = N3.frac (-16508621741089626756679104194905079129588188225245818243882202098009162008372184580535065193704514104558608851254093572868217804501360996178138748407468068781) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a1c248bcae231dd
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-16508621756713978251010645312969973266278081768904014313079171110938996947657938864884149077307875498599783794505145417070008090275852969139798225856291074131 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (758034329345844731595408740478196246960278866437745001966088177169475718368304585108268274558395493251509829626377017141724534147028412655067631042881243537651351938208931357 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G001082P07AtanSeries.lo) = N3.frac (758034329345844731595408740478196246960278866437745001966088177169475718368304585108268274558395493251509829626377017141724534147028412655067631042881243537651351938208931357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-16508621741089626756679104194905079129588188225245818243882202098009162008372184580535065193704514104558608851254093572868217804501360996178138748407468068781 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (151606865869466957174022366558441025228016773735649269378878450307619860942152574261395188299817984065655319052640636694565619001056219503444700625164423792721824771983951559 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G001082P07AtanSeries.hi) = N3.frac (151606865869466957174022366558441025228016773735649269378878450307619860942152574261395188299817984065655319052640636694565619001056219503444700625164423792721824771983951559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G001082P07AtanShifted.lo = N3.frac (758034329345844731595408740478196246960278866437745001966088177169475718368304585108268274558395493251509829626377017141724534147028412655067631042881243537651351938208931357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b5cca21549feed0
  have hBridge21 : q11EdgeS004G001082P07AtanShifted.hi = N3.frac (151606865869466957174022366558441025228016773735649269378878450307619860942152574261395188299817984065655319052640636694565619001056219503444700625164423792721824771983951559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f02a2a4b52c0e29e
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (758034329345844731595408740478196246960278866437745001966088177169475718368304585108268274558395493251509829626377017141724534147028412655067631042881243537651351938208931357 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (758034329345844731595408740478196246960278866437745001966088177169475718368304585108268274558395493251509829626377017141724534147028412655067631042881243537651351938208931357 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G001082P07AtanSeries.lo) = q11EdgeS004G001082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (151606865869466957174022366558441025228016773735649269378878450307619860942152574261395188299817984065655319052640636694565619001056219503444700625164423792721824771983951559 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (151606865869466957174022366558441025228016773735649269378878450307619860942152574261395188299817984065655319052640636694565619001056219503444700625164423792721824771983951559 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G001082P07AtanSeries.hi) = q11EdgeS004G001082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G001082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fe9d211f927f9ba4 : q11EdgeS004G001082P07AtanPositive.lo = N3.frac (363090311429655196825376936283012273814859511018393543018627823618438298039729684685462721649068401522937499302867209847883919120271160394490938752138130521577840110952626489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6525073d3922db2e : q11EdgeS004G001082P07AtanPositive.hi = N3.frac (1815451557149766038409779433725330343283810564548780126899865339181037846176788646274681850011539132765049645557207790723793250386637705912311132028137606229962927116766372323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082P07AtanPositive_exact : atanP q11EdgeS004G001082P07AtanMagnitude = q11EdgeS004G001082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G001082P07AtanMagnitude q11EdgeS004G001082P07AtanReduced q11EdgeS004G001082P07AtanShifted q11EdgeS004G001082P07AtanPositive
    q11EdgeS004G001082P07AtanReduced_exact q11EdgeS004G001082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P07AtanMagnitude = N3.frac (746877042924494322763) (372541795743750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (372541795743750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372541795743749999999 rfl
  have hInt7 : (1 : Int) * 372541795743750000000 < (746877042924494322763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374335247180744322762 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G001082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G001082P07AtanShifted.lo = N3.frac (758034329345844731595408740478196246960278866437745001966088177169475718368304585108268274558395493251509829626377017141724534147028412655067631042881243537651351938208931357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b5cca21549feed0
  have hBridge24 : q11EdgeS004G001082P07AtanShifted.hi = N3.frac (151606865869466957174022366558441025228016773735649269378878450307619860942152574261395188299817984065655319052640636694565619001056219503444700625164423792721824771983951559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f02a2a4b52c0e29e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (151606865869466957174022366558441025228016773735649269378878450307619860942152574261395188299817984065655319052640636694565619001056219503444700625164423792721824771983951559 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (363090311429655196825376936283012273814859511018393543018627823618438298039729684685462721649068401522937499302867209847883919120271160394490938752138130521577840110952626489 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G001082P07AtanShifted.hi) = N3.frac (363090311429655196825376936283012273814859511018393543018627823618438298039729684685462721649068401522937499302867209847883919120271160394490938752138130521577840110952626489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (758034329345844731595408740478196246960278866437745001966088177169475718368304585108268274558395493251509829626377017141724534147028412655067631042881243537651351938208931357 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1815451557149766038409779433725330343283810564548780126899865339181037846176788646274681850011539132765049645557207790723793250386637705912311132028137606229962927116766372323 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G001082P07AtanShifted.lo) = N3.frac (1815451557149766038409779433725330343283810564548780126899865339181037846176788646274681850011539132765049645557207790723793250386637705912311132028137606229962927116766372323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G001082P07AtanPositive.lo = N3.frac (363090311429655196825376936283012273814859511018393543018627823618438298039729684685462721649068401522937499302867209847883919120271160394490938752138130521577840110952626489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe9d211f927f9ba4
  have hBridge46 : q11EdgeS004G001082P07AtanPositive.hi = N3.frac (1815451557149766038409779433725330343283810564548780126899865339181037846176788646274681850011539132765049645557207790723793250386637705912311132028137606229962927116766372323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6525073d3922db2e
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (363090311429655196825376936283012273814859511018393543018627823618438298039729684685462721649068401522937499302867209847883919120271160394490938752138130521577840110952626489 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (363090311429655196825376936283012273814859511018393543018627823618438298039729684685462721649068401522937499302867209847883919120271160394490938752138130521577840110952626489 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G001082P07AtanShifted.hi) = q11EdgeS004G001082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1815451557149766038409779433725330343283810564548780126899865339181037846176788646274681850011539132765049645557207790723793250386637705912311132028137606229962927116766372323 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1815451557149766038409779433725330343283810564548780126899865339181037846176788646274681850011539132765049645557207790723793250386637705912311132028137606229962927116766372323 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G001082P07AtanShifted.lo) = q11EdgeS004G001082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G001082P07AtanValue_exact : atanI q11EdgeS004G001082P07AtanArgument = q11EdgeS004G001082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G001082P07AtanArgument q11EdgeS004G001082P07AtanMagnitude q11EdgeS004G001082P07AtanPositive q11EdgeS004G001082P07AtanValue
    q11EdgeS004G001082P07AtanMagnitude_exact q11EdgeS004G001082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P07AtanArgument = N3.frac (746877042924494322763) (372541795743750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (372541795743750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372541795743749999999 rfl
  have hInt7 : (0 : Int) * 372541795743750000000 ≤ (746877042924494322763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 746877042924494322763 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G001082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082P07AtanPositive.lo = N3.frac (363090311429655196825376936283012273814859511018393543018627823618438298039729684685462721649068401522937499302867209847883919120271160394490938752138130521577840110952626489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe9d211f927f9ba4
  have hBridge10 : q11EdgeS004G001082P07AtanPositive.hi = N3.frac (1815451557149766038409779433725330343283810564548780126899865339181037846176788646274681850011539132765049645557207790723793250386637705912311132028137606229962927116766372323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6525073d3922db2e
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1218379484536 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (363090311429655196825376936283012273814859511018393543018627823618438298039729684685462721649068401522937499302867209847883919120271160394490938752138130521577840110952626489 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 213112376607165285268823608195294136926048928482139562982171775824798488164998584650559537856717915679833615844898859668960590148493093244594756633656318683786796942925758464 rfl
  have hInt13 : (363090311429655196825376936283012273814859511018393543018627823618438298039729684685462721649068401522937499302867209847883919120271160394490938752138130521577840110952626489 : Int) * 1099511627776 < ((1218379484536 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 114554023243238515919496680457148538210836940326771222445105690121624504855109338293255798385105090450970141236269903439062057231750034600043428978040218916213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS004G001082P07AtanPositive.lo) = N3.frac (1218379484536) 1099511627776 := root129_rdn_cert (1218379484536 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1218379484538 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1815451557149766038409779433725330343283810564548780126899865339181037846176788646274681850011539132765049645557207790723793250386637705912311132028137606229962927116766372323 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1065561893844016926354693031205669201054111776260132342753187528882782571813694410572231295440749797770578182894194123580287681789269870194040063848461122289444454360204443647 rfl
  have hInt17 : (1815451557149766038409779433725330343283810564548780126899865339181037846176788646274681850011539132765049645557207790723793250386637705912311132028137606229962927116766372323 : Int) * 1099511627776 ≤ (1218379484538 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 572770105408002079586908412056544174630317567784421584383199800849332393286845204146845385768365232883440602511649691959825555111945769029150864210021565710555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS004G001082P07AtanPositive.hi) = N3.frac (1218379484538) 1099511627776 := root129_rup_cert (1218379484538 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G001082P07AtanValue.lo = N3.frac (152297435567) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G001082P07AtanValue.hi = N3.frac (609189742269) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1218379484536 : Int) * 137438953472 = (152297435567 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G001082P07AtanPositive.lo) = q11EdgeS004G001082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1218379484538 : Int) * 549755813888 = (609189742269 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G001082P07AtanPositive.hi) = q11EdgeS004G001082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G001082P07 : EV := ⟨⟨((-275138148035 : Rat) / 1099511627776), ((-68784537007 : Rat) / 274877906944)⟩, ⟨((491890144359 : Rat) / 2199023255552), ((30743134023 : Rat) / 137438953472)⟩, ⟨((152297435567 : Rat) / 137438953472), ((609189742269 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G001082P07AtU_exact : edge q11EdgeS004G001082P07U q11EdgeS004G001082Y = q11EdgeS004G001082P07 := by
  refine q11Edge082_exact q11EdgeS004G001082P07U q11EdgeS004G001082Y q11EdgeS004G001082P07LogArgument q11EdgeS004G001082P07AtanArgument q11EdgeS004G001082P07LogValue q11EdgeS004G001082P07AtanValue q11EdgeS004G001082P07
    q11EdgeS004G001082P07LogArgument_exact q11EdgeS004G001082P07AtanArgument_exact q11EdgeS004G001082P07LogValue_exact q11EdgeS004G001082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082P07U = N3.frac (746877042924494322763) (667344696577404075625) := rfl
  have hBridge5 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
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
  have hInt17 : 0 < (667344696577404075625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 667344696577404075624 rfl
  have hInt18 : (0 : Int) * 667344696577404075625 ≤ (746877042924494322763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 746877042924494322763 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G001082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1067751514523846521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1067751514523846520 rfl
  have hInt22 : (0 : Int) * 1067751514523846521 ≤ (596066873190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 596066873190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G001082P07LogValue.lo = N3.frac (491890144359) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G001082P07LogValue.hi = N3.frac (30743134023) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (491890144359 : Int) * (2199023255552 : Int) = (491890144359 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P07LogValue.lo) = N3.frac (491890144359) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (30743134023 : Int) * (137438953472 : Int) = (30743134023 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P07LogValue.hi) = N3.frac (30743134023) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G001082P07AtanValue.lo = N3.frac (152297435567) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G001082P07AtanValue.hi = N3.frac (609189742269) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((491890144359 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1707133111193 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1707133111193) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (667344696577404075625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1467506507243004742341880709120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (746877042924494322763 : Int) * (-1707133111193 : Int) * (1467506507243004742341880709120000 : Int) = (-1275018529966319800604665709986259 : Int) * 667344696577404075625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1275018529966319800604665709986259) (1467506507243004742341880709120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1146489458783597454954594304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (596066873190000000 : Int) * (152297435567 : Int) * (1146489458783597454954594304 : Int) = (709214501666228005849453125 : Int) * 1067751514523846521 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G001082Y * q11EdgeS004G001082P07AtanValue.lo) = N3.frac (709214501666228005849453125) (1146489458783597454954594304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1467506507243004742341880709120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1146489458783597454954594304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1467506507243004742341880709120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1275018529966319800604665709986259 : Int) * 1146489458783597454954594304 + (709214501666228005849453125 : Int) * 1467506507243004742341880709120000) * (1467506507243004742341880709120000 : Int) = (-367223967833547953117365709986259 : Int) * 1467506507243004742341880709120000 * 1146489458783597454954594304 := rfl
  have hBridge57 : ((q11EdgeS004G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P07AtanValue.lo)) = N3.frac (-367223967833547953117365709986259) (1467506507243004742341880709120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((30743134023 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-106695819449 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P07LogValue.hi) - (1 : Rat)) = N3.frac (-106695819449) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (667344696577404075625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (91719156702687796396367544320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (746877042924494322763 : Int) * (-106695819449 : Int) * (91719156702687796396367544320000 : Int) = (-79688658122474869201146578817587 : Int) * 667344696577404075625 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS004G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P07LogValue.hi) - (1 : Rat))) = N3.frac (-79688658122474869201146578817587) (91719156702687796396367544320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4585957835134389819818377216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (596066873190000000 : Int) * (609189742269 : Int) * (4585957835134389819818377216 : Int) = (2836858006669568795844609375 : Int) * 1067751514523846521 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G001082Y * q11EdgeS004G001082P07AtanValue.hi) = N3.frac (2836858006669568795844609375) (4585957835134389819818377216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (91719156702687796396367544320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4585957835134389819818377216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (91719156702687796396367544320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-79688658122474869201146578817587 : Int) * 4585957835134389819818377216 + (2836858006669568795844609375 : Int) * 91719156702687796396367544320000) * (91719156702687796396367544320000 : Int) = (-22951497989083493284254391317587 : Int) * 91719156702687796396367544320000 * 4585957835134389819818377216 := rfl
  have hBridge77 : ((q11EdgeS004G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P07AtanValue.hi)) = N3.frac (-22951497989083493284254391317587) (91719156702687796396367544320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1467506507243004742341880709120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-275138148035 : Int) * 1467506507243004742341880709120000 ≤ (-367223967833547953117365709986259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1125864363239701766091762896470016 rfl
  have hInt80 : (-367223967833547953117365709986259 : Int) * 1099511627776 < ((-275138148035 : Int)+1) * 1467506507243004742341880709120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341642144003302976250117812649983 rfl
  have hBridge81 : (rdn ((q11EdgeS004G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P07AtanValue.lo))) = N3.frac (-275138148035) 1099511627776 := root129_rdn_cert (-275138148035 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (91719156702687796396367544320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-275138148028 : Int)-1) * 91719156702687796396367544320000 < (-22951497989083493284254391317587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84380087732676098931214398783487 rfl
  have hInt84 : (-22951497989083493284254391317587 : Int) * 1099511627776 ≤ (-275138148028 : Int) * 91719156702687796396367544320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7339068970011697465153145536512 rfl
  have hBridge85 : (rup ((q11EdgeS004G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P07AtanValue.hi))) = N3.frac (-275138148028) 1099511627776 := root129_rup_cert (-275138148028 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G001082P07.g.lo = N3.frac (-275138148035) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-275138148035 : Int) * 1099511627776 = (-275138148035 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P07AtanValue.lo))) = q11EdgeS004G001082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G001082P07.g.hi = N3.frac (-68784537007) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-275138148028 : Int) * 274877906944 = (-68784537007 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082P07AtanValue.hi))) = q11EdgeS004G001082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G001082P07.l.lo = N3.frac (491890144359) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (491890144359 : Int) * 2199023255552 = (491890144359 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P07LogValue.lo) = q11EdgeS004G001082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G001082P07.l.hi = N3.frac (30743134023) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (30743134023 : Int) * 137438953472 = (30743134023 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082P07LogValue.hi) = q11EdgeS004G001082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G001082P07.a.lo = N3.frac (152297435567) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (152297435567 : Int) * 137438953472 = (152297435567 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G001082P07AtanValue.lo = q11EdgeS004G001082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G001082P07.a.hi = N3.frac (609189742269) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (609189742269 : Int) * 549755813888 = (609189742269 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G001082P07AtanValue.hi = q11EdgeS004G001082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G001082P07_exact : edge (q11EdgeS004G001082X - pinnedEdge 7) q11EdgeS004G001082Y = q11EdgeS004G001082P07 := by
  rw [q11EdgeS004G001082P07U_exact]
  exact q11EdgeS004G001082P07AtU_exact

end Li2Lean.P0.Q11Data
end
