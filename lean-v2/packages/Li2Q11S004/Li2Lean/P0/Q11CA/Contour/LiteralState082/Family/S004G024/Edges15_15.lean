/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G024.Coordinates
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
def q11EdgeS004G024082E2U : Rat := ((122672229925324875449 : Rat) / 5887976825446319005000)
def q11EdgeS004G024082E2LogArgument : Rat := ((23298244827610059242499678536766707362951601 : Rat) / 34668271096992912541193318904224190025000000)
def q11EdgeS004G024082E2AtanArgument : Rat := ((122672229925324875449 : Rat) / 4825266453950000000000)
theorem q11EdgeS004G024082E2U_exact : q11EdgeS004G024082X - 2 = q11EdgeS004G024082E2U := by
  have hBridge1 : q11EdgeS004G024082X = N3.frac (11898625880817962885449) (5887976825446319005000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11898625880817962885449 : Int) * 1 - (2 : Int) * 5887976825446319005000) * (5887976825446319005000 : Int) = (122672229925324875449 : Int) * 5887976825446319005000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G024082X - (2 : Rat)) = N3.frac (122672229925324875449) (5887976825446319005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G024082E2U = N3.frac (122672229925324875449) (5887976825446319005000) := rfl
  have hInt9 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (122672229925324875449 : Int) * 5887976825446319005000 = (122672229925324875449 : Int) * 5887976825446319005000 := rfl
  have hBridge12 : (q11EdgeS004G024082X - (2 : Rat)) = q11EdgeS004G024082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G024082E2LogArgument_exact : q11EdgeS004G024082E2U ^ 2 + q11EdgeS004G024082Y ^ 2 = q11EdgeS004G024082E2LogArgument := by
  have hBridge1 : q11EdgeS004G024082E2U = N3.frac (122672229925324875449) (5887976825446319005000) := rfl
  have hInt2 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122672229925324875449 : Int) * (122672229925324875449 : Int) * (34668271096992912541193318904224190025000000 : Int) = (15048475994851771897178536766707362951601 : Int) * 5887976825446319005000 * 5887976825446319005000 := rfl
  have hBridge6 : (q11EdgeS004G024082E2U * q11EdgeS004G024082E2U) = N3.frac (15048475994851771897178536766707362951601) (34668271096992912541193318904224190025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082E2U ^ 2) = (q11EdgeS004G024082E2U * q11EdgeS004G024082E2U) := pow_two q11EdgeS004G024082E2U
  have hBridge8 : (q11EdgeS004G024082E2U ^ 2) = N3.frac (15048475994851771897178536766707362951601) (34668271096992912541193318904224190025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
  have hInt10 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1386730843879716501647732756168967601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (965053290790000000 : Int) * (965053290790000000 : Int) * (1386730843879716501647732756168967601 : Int) = (931327854064608298824100000000000000 : Int) * 1177595365089263801 * 1177595365089263801 := rfl
  have hBridge14 : (q11EdgeS004G024082Y * q11EdgeS004G024082Y) = N3.frac (931327854064608298824100000000000000) (1386730843879716501647732756168967601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G024082Y ^ 2) = (q11EdgeS004G024082Y * q11EdgeS004G024082Y) := pow_two q11EdgeS004G024082Y
  have hBridge16 : (q11EdgeS004G024082Y ^ 2) = N3.frac (931327854064608298824100000000000000) (1386730843879716501647732756168967601) := hBridge15.trans hBridge14
  have hInt17 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1386730843879716501647732756168967601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((15048475994851771897178536766707362951601 : Int) * 1386730843879716501647732756168967601 + (931327854064608298824100000000000000 : Int) * 34668271096992912541193318904224190025000000) * (34668271096992912541193318904224190025000000 : Int) = (23298244827610059242499678536766707362951601 : Int) * 34668271096992912541193318904224190025000000 * 1386730843879716501647732756168967601 := rfl
  have hBridge21 : ((q11EdgeS004G024082E2U ^ 2) + (q11EdgeS004G024082Y ^ 2)) = N3.frac (23298244827610059242499678536766707362951601) (34668271096992912541193318904224190025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G024082E2LogArgument = N3.frac (23298244827610059242499678536766707362951601) (34668271096992912541193318904224190025000000) := rfl
  have hInt23 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23298244827610059242499678536766707362951601 : Int) * 34668271096992912541193318904224190025000000 = (23298244827610059242499678536766707362951601 : Int) * 34668271096992912541193318904224190025000000 := rfl
  have hBridge26 : ((q11EdgeS004G024082E2U ^ 2) + (q11EdgeS004G024082Y ^ 2)) = q11EdgeS004G024082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G024082E2AtanArgument_exact : q11EdgeS004G024082E2U / q11EdgeS004G024082Y = q11EdgeS004G024082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G024082E2U = N3.frac (122672229925324875449) (5887976825446319005000) := rfl
  have hBridge2 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (965053290790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (122672229925324875449 : Int) * 1177595365089263801 * (4825266453950000000000 : Int) = (122672229925324875449 : Int) * 5887976825446319005000 * (965053290790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G024082E2U / q11EdgeS004G024082Y) = N3.frac (122672229925324875449) (4825266453950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G024082E2AtanArgument = N3.frac (122672229925324875449) (4825266453950000000000) := rfl
  have hInt10 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (122672229925324875449 : Int) * 4825266453950000000000 = (122672229925324875449 : Int) * 4825266453950000000000 := rfl
  have hBridge13 : (q11EdgeS004G024082E2U / q11EdgeS004G024082Y) = q11EdgeS004G024082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G024082E2LogK : Int := 0
def q11EdgeS004G024082E2LogDown : Rat := ((738908814433 : Rat) / 1099511627776)
def q11EdgeS004G024082E2LogUp : Rat := ((369454407217 : Rat) / 549755813888)
def q11EdgeS004G024082E2LogY : Rat := ((-360602813343 : Rat) / 1838420442209)
theorem q11EdgeS004G024082E2LogK_exact : logRed q11EdgeS004G024082E2LogArgument = q11EdgeS004G024082E2LogK := by
  have hBridge1 : q11EdgeS004G024082E2LogArgument = N3.frac (23298244827610059242499678536766707362951601) (34668271096992912541193318904224190025000000) := rfl
  have hInt2 : (34668271096992912541193318904224190025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6979141089517231368337765312768421458608401 : Int) * 23298244827610059242499678536766707362951601 + (-4690217672957725426478834920469191186869255 : Int) * 34668271096992912541193318904224190025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G024082E2LogArgument.num = (23298244827610059242499678536766707362951601 : Int) ∧ q11EdgeS004G024082E2LogArgument.den = (34668271096992912541193318904224190025000000 : Nat) := N3.canonical hInt2 (6979141089517231368337765312768421458608401) (-4690217672957725426478834920469191186869255) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 23298244827610059242499678536766707362951601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23298244827610059242499678536766707362951601 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23298244827610059242499678536766707362951601 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 34668271096992912541193318904224190025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (34668271096992912541193318904224190025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 34668271096992912541193318904224190025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23298244827610059242499678536766707362951601 : Int) * 1 * (34668271096992912541193318904224190025000000 : Int) = (23298244827610059242499678536766707362951601 : Int) * 34668271096992912541193318904224190025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G024082E2LogArgument / pow2z (0 : Int)) = N3.frac (23298244827610059242499678536766707362951601) (34668271096992912541193318904224190025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (34668271096992912541193318904224190025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34668271096992912541193318904224190024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23298244827610059242499678536766707362951601 : Int) * 3 ≤ (4 : Int) * 34668271096992912541193318904224190025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68778349905141472437274240006596638011145197 rfl
  have hBridge42 : (q11EdgeS004G024082E2LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (34668271096992912541193318904224190025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34668271096992912541193318904224190024999999 rfl
  have hInt45 : (2 : Int) * 34668271096992912541193318904224190025000000 ≤ (23298244827610059242499678536766707362951601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 558192288844352645112397801851742038854803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G024082E2LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G024082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G024082E2LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23298244827610059242499678536766707362951601 : Int) - (Nat.log2 34668271096992912541193318904224190025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G024082E2LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G024082E2LogDown_exact : rdn (q11EdgeS004G024082E2LogArgument / pow2z q11EdgeS004G024082E2LogK) = q11EdgeS004G024082E2LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G024082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G024082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G024082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082E2LogArgument = N3.frac (23298244827610059242499678536766707362951601) (34668271096992912541193318904224190025000000) := rfl
  have hInt10 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23298244827610059242499678536766707362951601 : Int) * 1 * (34668271096992912541193318904224190025000000 : Int) = (23298244827610059242499678536766707362951601 : Int) * 34668271096992912541193318904224190025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082E2LogArgument / pow2z q11EdgeS004G024082E2LogK) = N3.frac (23298244827610059242499678536766707362951601) (34668271096992912541193318904224190025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (34668271096992912541193318904224190025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (738908814433 : Int) * 34668271096992912541193318904224190025000000 ≤ (23298244827610059242499678536766707362951601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8435388295802520536309349590304620590269376 rfl
  have hInt18 : (23298244827610059242499678536766707362951601 : Int) * 1099511627776 < ((738908814433 : Int)+1) * 34668271096992912541193318904224190025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26232882801190392004883969313919569434730623 rfl
  have hBridge19 : (rdn (q11EdgeS004G024082E2LogArgument / pow2z q11EdgeS004G024082E2LogK)) = N3.frac (738908814433) 1099511627776 := root129_rdn_cert (738908814433 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G024082E2LogDown = N3.frac (738908814433) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (738908814433 : Int) * 1099511627776 = (738908814433 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G024082E2LogArgument / pow2z q11EdgeS004G024082E2LogK)) = q11EdgeS004G024082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G024082E2LogUp_exact : rup (q11EdgeS004G024082E2LogArgument / pow2z q11EdgeS004G024082E2LogK) = q11EdgeS004G024082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G024082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G024082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G024082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082E2LogArgument = N3.frac (23298244827610059242499678536766707362951601) (34668271096992912541193318904224190025000000) := rfl
  have hInt10 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34668271096992912541193318904224190025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23298244827610059242499678536766707362951601 : Int) * 1 * (34668271096992912541193318904224190025000000 : Int) = (23298244827610059242499678536766707362951601 : Int) * 34668271096992912541193318904224190025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082E2LogArgument / pow2z q11EdgeS004G024082E2LogK) = N3.frac (23298244827610059242499678536766707362951601) (34668271096992912541193318904224190025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (34668271096992912541193318904224190025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((738908814434 : Int)-1) * 34668271096992912541193318904224190025000000 < (23298244827610059242499678536766707362951601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8435388295802520536309349590304620590269375 rfl
  have hInt18 : (23298244827610059242499678536766707362951601 : Int) * 1099511627776 ≤ (738908814434 : Int) * 34668271096992912541193318904224190025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26232882801190392004883969313919569434730624 rfl
  have hBridge19 : (rup (q11EdgeS004G024082E2LogArgument / pow2z q11EdgeS004G024082E2LogK)) = N3.frac (738908814434) 1099511627776 := root129_rup_cert (738908814434 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G024082E2LogUp = N3.frac (369454407217) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (738908814434 : Int) * 549755813888 = (369454407217 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G024082E2LogArgument / pow2z q11EdgeS004G024082E2LogK)) = q11EdgeS004G024082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G024082E2LogY_exact : logCoordinate q11EdgeS004G024082E2LogDown = q11EdgeS004G024082E2LogY := by
  have hBridge1 : q11EdgeS004G024082E2LogDown = N3.frac (738908814433) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((738908814433 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-360602813343 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G024082E2LogDown - (1 : Rat)) = N3.frac (-360602813343) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((738908814433 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1838420442209 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G024082E2LogDown + (1 : Rat)) = N3.frac (1838420442209) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-360602813343 : Int) * 1099511627776 * (1838420442209 : Int) = (-360602813343 : Int) * 1099511627776 * (1838420442209 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G024082E2LogDown - (1 : Rat)) / (q11EdgeS004G024082E2LogDown + (1 : Rat))) = N3.frac (-360602813343) (1838420442209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G024082E2LogDown = ((q11EdgeS004G024082E2LogDown - (1 : Rat)) / (q11EdgeS004G024082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G024082E2LogDown = N3.frac (-360602813343) (1838420442209) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G024082E2LogY = N3.frac (-360602813343) (1838420442209) := rfl
  have hInt23 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-360602813343 : Int) * 1838420442209 = (-360602813343 : Int) * 1838420442209 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G024082E2LogDown = q11EdgeS004G024082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G024082E2LogH0 : Rat := ((172018018810436402407869145581612592430137594763847837921139617726111305181117116187273083630411963920364687511505599627496972 : Rat) / 169788837305301655477638060268693616047333742484235681589924982535392997968263986767289297318042787315185174682033870932824385)
def q11EdgeS004G024082E2LogH1 : Rat := ((51429045557117505718118204489693294174858822853990736569806894688072282856578521291905619729880605089 : Rat) / 150709527444938239575879181451169541573562140456181757557771915314875400668439969048326232928468794755)
def q11EdgeS004G024082E2LogH2 : Rat := ((3056976999339096580966124928984355870129277191506825455123765656143601089632 : Rat) / 14863797240513334625463089250227918912408516260313322349686510559806806222785)
def q11EdgeS004G024082E2LogH3 : Rat := ((129531198462173063332548211235608329093055120183735 : Rat) / 879569349672904584716669425071463944838725099035597)
def q11EdgeS004G024082E2LogH4 : Rat := ((38347996446569264686317332 : Rat) / 334599182510861575771168419)
def q11EdgeS004G024082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G024082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G024082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G024082E2LogP1 : Rat := ((130034388990886498835649 : Rat) / 3379789722331935108799681)
def q11EdgeS004G024082E2LogP2 : Rat := ((16908942320233183888968714170394627032713251201 : Rat) / 11422978567180579022294408117811220062840585701761)
def q11EdgeS004G024082E2LogP3 : Rat := ((2198743983093664739003301566384962944185247885649764594012979750864449 : Rat) / 38607265559774895131072959091501088084177964312502135973211715739757938241)
def q11EdgeS004G024082E2LogP4 : Rat := ((285912330388972768257104919109613373886287269710278761345404189441304501773550858139727942401 : Rat) / 130484439346266874091670286970709559803949905156867322560841485121104243002978328180369032838501121)
def q11EdgeS004G024082E2LogP5 : Rat := ((37178435187090543902049021941071041726298089442144185220849357466086155119317060241539605926149102160078117037453249 : Rat) / 441009967026757546695163792905697704019048681777235536597207746845176618099386978616335837189721525493987466706581482942401)
def q11EdgeS004G024082E2LogP6 : Rat := ((4834475103190593851614322555779381272118045607595943831908088487084866576951269636110018248064368014379496598982218180969915164562772073601 : Rat) / 1490520954002980746693020150963212353657156505161885564055038775360239456216109333040918098453229181035470502446206468144698138017193820575170174081)
theorem q11EdgeS004G024082E2LogH6_exact : hsum (q11EdgeS004G024082E2LogY ^ 2) 6 0 = q11EdgeS004G024082E2LogH6 := by
  have hBridge1 : q11EdgeS004G024082E2LogY = N3.frac (-360602813343) (1838420442209) := rfl
  have hInt2 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-360602813343 : Int) * (-360602813343 : Int) * (3379789722331935108799681 : Int) = (130034388990886498835649 : Int) * 1838420442209 * 1838420442209 := rfl
  have hBridge6 : (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogY) = N3.frac (130034388990886498835649) (3379789722331935108799681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082E2LogY ^ 2) = (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogY) := pow_two q11EdgeS004G024082E2LogY
  have hBridge8 : (q11EdgeS004G024082E2LogY ^ 2) = N3.frac (130034388990886498835649) (3379789722331935108799681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G024082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G024082E2LogH5_exact : hsum (q11EdgeS004G024082E2LogY ^ 2) 5 1 = q11EdgeS004G024082E2LogH5 := by
  have hBridge1 : q11EdgeS004G024082E2LogY = N3.frac (-360602813343) (1838420442209) := rfl
  have hInt2 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-360602813343 : Int) * (-360602813343 : Int) * (3379789722331935108799681 : Int) = (130034388990886498835649 : Int) * 1838420442209 * 1838420442209 := rfl
  have hBridge6 : (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogY) = N3.frac (130034388990886498835649) (3379789722331935108799681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082E2LogY ^ 2) = (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogY) := pow_two q11EdgeS004G024082E2LogY
  have hBridge8 : (q11EdgeS004G024082E2LogY ^ 2) = N3.frac (130034388990886498835649) (3379789722331935108799681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130034388990886498835649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3379789722331935108799681 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G024082E2LogY ^ 2) * q11EdgeS004G024082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G024082E2LogY ^ 2) * q11EdgeS004G024082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G024082E2LogY ^ 2) * q11EdgeS004G024082E2LogH6)) = q11EdgeS004G024082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082E2LogY ^ 2) 5 0 q11EdgeS004G024082E2LogH6 q11EdgeS004G024082E2LogH5 q11EdgeS004G024082E2LogH6_exact hBridge32
theorem q11EdgeS004G024082E2LogH4_exact : hsum (q11EdgeS004G024082E2LogY ^ 2) 4 2 = q11EdgeS004G024082E2LogH4 := by
  have hBridge1 : q11EdgeS004G024082E2LogY = N3.frac (-360602813343) (1838420442209) := rfl
  have hInt2 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-360602813343 : Int) * (-360602813343 : Int) * (3379789722331935108799681 : Int) = (130034388990886498835649 : Int) * 1838420442209 * 1838420442209 := rfl
  have hBridge6 : (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogY) = N3.frac (130034388990886498835649) (3379789722331935108799681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082E2LogY ^ 2) = (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogY) := pow_two q11EdgeS004G024082E2LogY
  have hBridge8 : (q11EdgeS004G024082E2LogY ^ 2) = N3.frac (130034388990886498835649) (3379789722331935108799681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082E2LogH4 = N3.frac (38347996446569264686317332) (334599182510861575771168419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37177686945651286196796491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130034388990886498835649 : Int) * (1 : Int) * (37177686945651286196796491 : Int) = (130034388990886498835649 : Int) * 3379789722331935108799681 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G024082E2LogY ^ 2) * q11EdgeS004G024082E2LogH5) = N3.frac (130034388990886498835649) (37177686945651286196796491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37177686945651286196796491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (334599182510861575771168419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37177686945651286196796491 + (130034388990886498835649 : Int) * 9) * (334599182510861575771168419 : Int) = (38347996446569264686317332 : Int) * 9 * 37177686945651286196796491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G024082E2LogY ^ 2) * q11EdgeS004G024082E2LogH5)) = N3.frac (38347996446569264686317332) (334599182510861575771168419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (334599182510861575771168419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (334599182510861575771168419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38347996446569264686317332 : Int) * 334599182510861575771168419 = (38347996446569264686317332 : Int) * 334599182510861575771168419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G024082E2LogY ^ 2) * q11EdgeS004G024082E2LogH5)) = q11EdgeS004G024082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082E2LogY ^ 2) 4 1 q11EdgeS004G024082E2LogH5 q11EdgeS004G024082E2LogH4 q11EdgeS004G024082E2LogH5_exact hBridge32
theorem q11EdgeS004G024082E2LogH3_exact : hsum (q11EdgeS004G024082E2LogY ^ 2) 3 3 = q11EdgeS004G024082E2LogH3 := by
  have hBridge1 : q11EdgeS004G024082E2LogY = N3.frac (-360602813343) (1838420442209) := rfl
  have hInt2 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-360602813343 : Int) * (-360602813343 : Int) * (3379789722331935108799681 : Int) = (130034388990886498835649 : Int) * 1838420442209 * 1838420442209 := rfl
  have hBridge6 : (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogY) = N3.frac (130034388990886498835649) (3379789722331935108799681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082E2LogY ^ 2) = (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogY) := pow_two q11EdgeS004G024082E2LogY
  have hBridge8 : (q11EdgeS004G024082E2LogY ^ 2) = N3.frac (130034388990886498835649) (3379789722331935108799681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082E2LogH3 = N3.frac (129531198462173063332548211235608329093055120183735) (879569349672904584716669425071463944838725099035597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082E2LogH4 = N3.frac (38347996446569264686317332) (334599182510861575771168419) := rfl
  have hInt19 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (334599182510861575771168419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125652764238986369245238489295923420691246442719371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130034388990886498835649 : Int) * (38347996446569264686317332 : Int) * (125652764238986369245238489295923420691246442719371 : Int) = (554062031883813441044245991383558343115525352052 : Int) * 3379789722331935108799681 * 334599182510861575771168419 := rfl
  have hBridge23 : ((q11EdgeS004G024082E2LogY ^ 2) * q11EdgeS004G024082E2LogH4) = N3.frac (554062031883813441044245991383558343115525352052) (125652764238986369245238489295923420691246442719371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125652764238986369245238489295923420691246442719371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (879569349672904584716669425071463944838725099035597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 125652764238986369245238489295923420691246442719371 + (554062031883813441044245991383558343115525352052 : Int) * 7) * (879569349672904584716669425071463944838725099035597 : Int) = (129531198462173063332548211235608329093055120183735 : Int) * 7 * 125652764238986369245238489295923420691246442719371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G024082E2LogY ^ 2) * q11EdgeS004G024082E2LogH4)) = N3.frac (129531198462173063332548211235608329093055120183735) (879569349672904584716669425071463944838725099035597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (879569349672904584716669425071463944838725099035597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (879569349672904584716669425071463944838725099035597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129531198462173063332548211235608329093055120183735 : Int) * 879569349672904584716669425071463944838725099035597 = (129531198462173063332548211235608329093055120183735 : Int) * 879569349672904584716669425071463944838725099035597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G024082E2LogY ^ 2) * q11EdgeS004G024082E2LogH4)) = q11EdgeS004G024082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082E2LogY ^ 2) 3 2 q11EdgeS004G024082E2LogH4 q11EdgeS004G024082E2LogH3 q11EdgeS004G024082E2LogH4_exact hBridge32
theorem q11EdgeS004G024082E2LogH2_exact : hsum (q11EdgeS004G024082E2LogY ^ 2) 2 4 = q11EdgeS004G024082E2LogH2 := by
  have hBridge1 : q11EdgeS004G024082E2LogY = N3.frac (-360602813343) (1838420442209) := rfl
  have hInt2 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-360602813343 : Int) * (-360602813343 : Int) * (3379789722331935108799681 : Int) = (130034388990886498835649 : Int) * 1838420442209 * 1838420442209 := rfl
  have hBridge6 : (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogY) = N3.frac (130034388990886498835649) (3379789722331935108799681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082E2LogY ^ 2) = (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogY) := pow_two q11EdgeS004G024082E2LogY
  have hBridge8 : (q11EdgeS004G024082E2LogY ^ 2) = N3.frac (130034388990886498835649) (3379789722331935108799681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082E2LogH2 = N3.frac (3056976999339096580966124928984355870129277191506825455123765656143601089632) (14863797240513334625463089250227918912408516260313322349686510559806806222785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082E2LogH3 = N3.frac (129531198462173063332548211235608329093055120183735) (879569349672904584716669425071463944838725099035597) := rfl
  have hInt19 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (879569349672904584716669425071463944838725099035597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2972759448102666925092617850045583782481703252062664469937302111961361244557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130034388990886498835649 : Int) * (129531198462173063332548211235608329093055120183735 : Int) * (2972759448102666925092617850045583782481703252062664469937302111961361244557 : Int) = (16843510247285931174701415787754417529514787888832197037292708836447969015 : Int) * 3379789722331935108799681 * 879569349672904584716669425071463944838725099035597 := rfl
  have hBridge23 : ((q11EdgeS004G024082E2LogY ^ 2) * q11EdgeS004G024082E2LogH3) = N3.frac (16843510247285931174701415787754417529514787888832197037292708836447969015) (2972759448102666925092617850045583782481703252062664469937302111961361244557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2972759448102666925092617850045583782481703252062664469937302111961361244557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14863797240513334625463089250227918912408516260313322349686510559806806222785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2972759448102666925092617850045583782481703252062664469937302111961361244557 + (16843510247285931174701415787754417529514787888832197037292708836447969015 : Int) * 5) * (14863797240513334625463089250227918912408516260313322349686510559806806222785 : Int) = (3056976999339096580966124928984355870129277191506825455123765656143601089632 : Int) * 5 * 2972759448102666925092617850045583782481703252062664469937302111961361244557 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G024082E2LogY ^ 2) * q11EdgeS004G024082E2LogH3)) = N3.frac (3056976999339096580966124928984355870129277191506825455123765656143601089632) (14863797240513334625463089250227918912408516260313322349686510559806806222785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14863797240513334625463089250227918912408516260313322349686510559806806222785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14863797240513334625463089250227918912408516260313322349686510559806806222785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3056976999339096580966124928984355870129277191506825455123765656143601089632 : Int) * 14863797240513334625463089250227918912408516260313322349686510559806806222785 = (3056976999339096580966124928984355870129277191506825455123765656143601089632 : Int) * 14863797240513334625463089250227918912408516260313322349686510559806806222785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G024082E2LogY ^ 2) * q11EdgeS004G024082E2LogH3)) = q11EdgeS004G024082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082E2LogY ^ 2) 2 3 q11EdgeS004G024082E2LogH3 q11EdgeS004G024082E2LogH2 q11EdgeS004G024082E2LogH3_exact hBridge32
theorem q11EdgeS004G024082E2LogH1_exact : hsum (q11EdgeS004G024082E2LogY ^ 2) 1 5 = q11EdgeS004G024082E2LogH1 := by
  have hBridge1 : q11EdgeS004G024082E2LogY = N3.frac (-360602813343) (1838420442209) := rfl
  have hInt2 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-360602813343 : Int) * (-360602813343 : Int) * (3379789722331935108799681 : Int) = (130034388990886498835649 : Int) * 1838420442209 * 1838420442209 := rfl
  have hBridge6 : (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogY) = N3.frac (130034388990886498835649) (3379789722331935108799681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082E2LogY ^ 2) = (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogY) := pow_two q11EdgeS004G024082E2LogY
  have hBridge8 : (q11EdgeS004G024082E2LogY ^ 2) = N3.frac (130034388990886498835649) (3379789722331935108799681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082E2LogH1 = N3.frac (51429045557117505718118204489693294174858822853990736569806894688072282856578521291905619729880605089) (150709527444938239575879181451169541573562140456181757557771915314875400668439969048326232928468794755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082E2LogH2 = N3.frac (3056976999339096580966124928984355870129277191506825455123765656143601089632) (14863797240513334625463089250227918912408516260313322349686510559806806222785) := rfl
  have hInt19 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14863797240513334625463089250227918912408516260313322349686510559806806222785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50236509148312746525293060483723180524520713485393919185923971771625133556146656349442077642822931585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130034388990886498835649 : Int) * (3056976999339096580966124928984355870129277191506825455123765656143601089632 : Int) * (50236509148312746525293060483723180524520713485393919185923971771625133556146656349442077642822931585 : Int) = (397512136268253064275048001990037883446036456198939127960974305482383100143954980821180695685891168 : Int) * 3379789722331935108799681 * 14863797240513334625463089250227918912408516260313322349686510559806806222785 := rfl
  have hBridge23 : ((q11EdgeS004G024082E2LogY ^ 2) * q11EdgeS004G024082E2LogH2) = N3.frac (397512136268253064275048001990037883446036456198939127960974305482383100143954980821180695685891168) (50236509148312746525293060483723180524520713485393919185923971771625133556146656349442077642822931585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50236509148312746525293060483723180524520713485393919185923971771625133556146656349442077642822931585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (150709527444938239575879181451169541573562140456181757557771915314875400668439969048326232928468794755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50236509148312746525293060483723180524520713485393919185923971771625133556146656349442077642822931585 + (397512136268253064275048001990037883446036456198939127960974305482383100143954980821180695685891168 : Int) * 3) * (150709527444938239575879181451169541573562140456181757557771915314875400668439969048326232928468794755 : Int) = (51429045557117505718118204489693294174858822853990736569806894688072282856578521291905619729880605089 : Int) * 3 * 50236509148312746525293060483723180524520713485393919185923971771625133556146656349442077642822931585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G024082E2LogY ^ 2) * q11EdgeS004G024082E2LogH2)) = N3.frac (51429045557117505718118204489693294174858822853990736569806894688072282856578521291905619729880605089) (150709527444938239575879181451169541573562140456181757557771915314875400668439969048326232928468794755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (150709527444938239575879181451169541573562140456181757557771915314875400668439969048326232928468794755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (150709527444938239575879181451169541573562140456181757557771915314875400668439969048326232928468794755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51429045557117505718118204489693294174858822853990736569806894688072282856578521291905619729880605089 : Int) * 150709527444938239575879181451169541573562140456181757557771915314875400668439969048326232928468794755 = (51429045557117505718118204489693294174858822853990736569806894688072282856578521291905619729880605089 : Int) * 150709527444938239575879181451169541573562140456181757557771915314875400668439969048326232928468794755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G024082E2LogY ^ 2) * q11EdgeS004G024082E2LogH2)) = q11EdgeS004G024082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082E2LogY ^ 2) 1 4 q11EdgeS004G024082E2LogH2 q11EdgeS004G024082E2LogH1 q11EdgeS004G024082E2LogH2_exact hBridge32
theorem q11EdgeS004G024082E2LogH0_exact : hsum (q11EdgeS004G024082E2LogY ^ 2) 0 6 = q11EdgeS004G024082E2LogH0 := by
  have hBridge1 : q11EdgeS004G024082E2LogY = N3.frac (-360602813343) (1838420442209) := rfl
  have hInt2 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-360602813343 : Int) * (-360602813343 : Int) * (3379789722331935108799681 : Int) = (130034388990886498835649 : Int) * 1838420442209 * 1838420442209 := rfl
  have hBridge6 : (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogY) = N3.frac (130034388990886498835649) (3379789722331935108799681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082E2LogY ^ 2) = (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogY) := pow_two q11EdgeS004G024082E2LogY
  have hBridge8 : (q11EdgeS004G024082E2LogY ^ 2) = N3.frac (130034388990886498835649) (3379789722331935108799681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082E2LogH0 = N3.frac (172018018810436402407869145581612592430137594763847837921139617726111305181117116187273083630411963920364687511505599627496972) (169788837305301655477638060268693616047333742484235681589924982535392997968263986767289297318042787315185174682033870932824385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082E2LogH1 = N3.frac (51429045557117505718118204489693294174858822853990736569806894688072282856578521291905619729880605089) (150709527444938239575879181451169541573562140456181757557771915314875400668439969048326232928468794755) := rfl
  have hInt19 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (150709527444938239575879181451169541573562140456181757557771915314875400668439969048326232928468794755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (169788837305301655477638060268693616047333742484235681589924982535392997968263986767289297318042787315185174682033870932824385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130034388990886498835649 : Int) * (51429045557117505718118204489693294174858822853990736569806894688072282856578521291905619729880605089 : Int) * (169788837305301655477638060268693616047333742484235681589924982535392997968263986767289297318042787315185174682033870932824385 : Int) = (2229181505134746930231085312918976382803852279612156331214635190718307212853129419983786312369176605179512829471728694672587 : Int) * 3379789722331935108799681 * 150709527444938239575879181451169541573562140456181757557771915314875400668439969048326232928468794755 := rfl
  have hBridge23 : ((q11EdgeS004G024082E2LogY ^ 2) * q11EdgeS004G024082E2LogH1) = N3.frac (2229181505134746930231085312918976382803852279612156331214635190718307212853129419983786312369176605179512829471728694672587) (169788837305301655477638060268693616047333742484235681589924982535392997968263986767289297318042787315185174682033870932824385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (169788837305301655477638060268693616047333742484235681589924982535392997968263986767289297318042787315185174682033870932824385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (169788837305301655477638060268693616047333742484235681589924982535392997968263986767289297318042787315185174682033870932824385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 169788837305301655477638060268693616047333742484235681589924982535392997968263986767289297318042787315185174682033870932824385 + (2229181505134746930231085312918976382803852279612156331214635190718307212853129419983786312369176605179512829471728694672587 : Int) * 1) * (169788837305301655477638060268693616047333742484235681589924982535392997968263986767289297318042787315185174682033870932824385 : Int) = (172018018810436402407869145581612592430137594763847837921139617726111305181117116187273083630411963920364687511505599627496972 : Int) * 1 * 169788837305301655477638060268693616047333742484235681589924982535392997968263986767289297318042787315185174682033870932824385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G024082E2LogY ^ 2) * q11EdgeS004G024082E2LogH1)) = N3.frac (172018018810436402407869145581612592430137594763847837921139617726111305181117116187273083630411963920364687511505599627496972) (169788837305301655477638060268693616047333742484235681589924982535392997968263986767289297318042787315185174682033870932824385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (169788837305301655477638060268693616047333742484235681589924982535392997968263986767289297318042787315185174682033870932824385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (169788837305301655477638060268693616047333742484235681589924982535392997968263986767289297318042787315185174682033870932824385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (172018018810436402407869145581612592430137594763847837921139617726111305181117116187273083630411963920364687511505599627496972 : Int) * 169788837305301655477638060268693616047333742484235681589924982535392997968263986767289297318042787315185174682033870932824385 = (172018018810436402407869145581612592430137594763847837921139617726111305181117116187273083630411963920364687511505599627496972 : Int) * 169788837305301655477638060268693616047333742484235681589924982535392997968263986767289297318042787315185174682033870932824385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G024082E2LogY ^ 2) * q11EdgeS004G024082E2LogH1)) = q11EdgeS004G024082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082E2LogY ^ 2) 0 5 q11EdgeS004G024082E2LogH1 q11EdgeS004G024082E2LogH0 q11EdgeS004G024082E2LogH1_exact hBridge32
theorem q11EdgeS004G024082E2LogP0_exact : (q11EdgeS004G024082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G024082E2LogP0 := by
  have hBridge1 : q11EdgeS004G024082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G024082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G024082E2LogP1_exact : (q11EdgeS004G024082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G024082E2LogP1 := by
  have hBridge1 : q11EdgeS004G024082E2LogP1 = N3.frac (130034388990886498835649) (3379789722331935108799681) := rfl
  have hBridge2 : q11EdgeS004G024082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G024082E2LogY = N3.frac (-360602813343) (1838420442209) := rfl
  have hInt4 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-360602813343 : Int) * (-360602813343 : Int) * (3379789722331935108799681 : Int) = (130034388990886498835649 : Int) * 1838420442209 * 1838420442209 := rfl
  have hBridge8 : (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogY) = N3.frac (130034388990886498835649) (3379789722331935108799681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082E2LogY ^ 2) = (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogY) := pow_two q11EdgeS004G024082E2LogY
  have hBridge10 : (q11EdgeS004G024082E2LogY ^ 2) = N3.frac (130034388990886498835649) (3379789722331935108799681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (130034388990886498835649 : Int) * (3379789722331935108799681 : Int) = (130034388990886498835649 : Int) * 1 * 3379789722331935108799681 := rfl
  have hBridge15 : (q11EdgeS004G024082E2LogP0 * (q11EdgeS004G024082E2LogY ^ 2)) = N3.frac (130034388990886498835649) (3379789722331935108799681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (130034388990886498835649 : Int) * 3379789722331935108799681 = (130034388990886498835649 : Int) * 3379789722331935108799681 := rfl
  have hBridge19 : (q11EdgeS004G024082E2LogP0 * (q11EdgeS004G024082E2LogY ^ 2)) = q11EdgeS004G024082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082E2LogY ^ 2) 0 q11EdgeS004G024082E2LogP0 q11EdgeS004G024082E2LogP1 q11EdgeS004G024082E2LogP0_exact hBridge19
theorem q11EdgeS004G024082E2LogP2_exact : (q11EdgeS004G024082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G024082E2LogP2 := by
  have hBridge1 : q11EdgeS004G024082E2LogP2 = N3.frac (16908942320233183888968714170394627032713251201) (11422978567180579022294408117811220062840585701761) := rfl
  have hBridge2 : q11EdgeS004G024082E2LogP1 = N3.frac (130034388990886498835649) (3379789722331935108799681) := rfl
  have hBridge3 : q11EdgeS004G024082E2LogY = N3.frac (-360602813343) (1838420442209) := rfl
  have hInt4 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-360602813343 : Int) * (-360602813343 : Int) * (3379789722331935108799681 : Int) = (130034388990886498835649 : Int) * 1838420442209 * 1838420442209 := rfl
  have hBridge8 : (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogY) = N3.frac (130034388990886498835649) (3379789722331935108799681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082E2LogY ^ 2) = (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogY) := pow_two q11EdgeS004G024082E2LogY
  have hBridge10 : (q11EdgeS004G024082E2LogY ^ 2) = N3.frac (130034388990886498835649) (3379789722331935108799681) := hBridge9.trans hBridge8
  have hInt11 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11422978567180579022294408117811220062840585701761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130034388990886498835649 : Int) * (130034388990886498835649 : Int) * (11422978567180579022294408117811220062840585701761 : Int) = (16908942320233183888968714170394627032713251201 : Int) * 3379789722331935108799681 * 3379789722331935108799681 := rfl
  have hBridge15 : (q11EdgeS004G024082E2LogP1 * (q11EdgeS004G024082E2LogY ^ 2)) = N3.frac (16908942320233183888968714170394627032713251201) (11422978567180579022294408117811220062840585701761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11422978567180579022294408117811220062840585701761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11422978567180579022294408117811220062840585701761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16908942320233183888968714170394627032713251201 : Int) * 11422978567180579022294408117811220062840585701761 = (16908942320233183888968714170394627032713251201 : Int) * 11422978567180579022294408117811220062840585701761 := rfl
  have hBridge19 : (q11EdgeS004G024082E2LogP1 * (q11EdgeS004G024082E2LogY ^ 2)) = q11EdgeS004G024082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082E2LogY ^ 2) 1 q11EdgeS004G024082E2LogP1 q11EdgeS004G024082E2LogP2 q11EdgeS004G024082E2LogP1_exact hBridge19
theorem q11EdgeS004G024082E2LogP3_exact : (q11EdgeS004G024082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G024082E2LogP3 := by
  have hBridge1 : q11EdgeS004G024082E2LogP3 = N3.frac (2198743983093664739003301566384962944185247885649764594012979750864449) (38607265559774895131072959091501088084177964312502135973211715739757938241) := rfl
  have hBridge2 : q11EdgeS004G024082E2LogP2 = N3.frac (16908942320233183888968714170394627032713251201) (11422978567180579022294408117811220062840585701761) := rfl
  have hBridge3 : q11EdgeS004G024082E2LogY = N3.frac (-360602813343) (1838420442209) := rfl
  have hInt4 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-360602813343 : Int) * (-360602813343 : Int) * (3379789722331935108799681 : Int) = (130034388990886498835649 : Int) * 1838420442209 * 1838420442209 := rfl
  have hBridge8 : (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogY) = N3.frac (130034388990886498835649) (3379789722331935108799681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082E2LogY ^ 2) = (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogY) := pow_two q11EdgeS004G024082E2LogY
  have hBridge10 : (q11EdgeS004G024082E2LogY ^ 2) = N3.frac (130034388990886498835649) (3379789722331935108799681) := hBridge9.trans hBridge8
  have hInt11 : (11422978567180579022294408117811220062840585701761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38607265559774895131072959091501088084177964312502135973211715739757938241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16908942320233183888968714170394627032713251201 : Int) * (130034388990886498835649 : Int) * (38607265559774895131072959091501088084177964312502135973211715739757938241 : Int) = (2198743983093664739003301566384962944185247885649764594012979750864449 : Int) * 11422978567180579022294408117811220062840585701761 * 3379789722331935108799681 := rfl
  have hBridge15 : (q11EdgeS004G024082E2LogP2 * (q11EdgeS004G024082E2LogY ^ 2)) = N3.frac (2198743983093664739003301566384962944185247885649764594012979750864449) (38607265559774895131072959091501088084177964312502135973211715739757938241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38607265559774895131072959091501088084177964312502135973211715739757938241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38607265559774895131072959091501088084177964312502135973211715739757938241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2198743983093664739003301566384962944185247885649764594012979750864449 : Int) * 38607265559774895131072959091501088084177964312502135973211715739757938241 = (2198743983093664739003301566384962944185247885649764594012979750864449 : Int) * 38607265559774895131072959091501088084177964312502135973211715739757938241 := rfl
  have hBridge19 : (q11EdgeS004G024082E2LogP2 * (q11EdgeS004G024082E2LogY ^ 2)) = q11EdgeS004G024082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082E2LogY ^ 2) 2 q11EdgeS004G024082E2LogP2 q11EdgeS004G024082E2LogP3 q11EdgeS004G024082E2LogP2_exact hBridge19
theorem q11EdgeS004G024082E2LogP4_exact : (q11EdgeS004G024082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G024082E2LogP4 := by
  have hBridge1 : q11EdgeS004G024082E2LogP4 = N3.frac (285912330388972768257104919109613373886287269710278761345404189441304501773550858139727942401) (130484439346266874091670286970709559803949905156867322560841485121104243002978328180369032838501121) := rfl
  have hBridge2 : q11EdgeS004G024082E2LogP3 = N3.frac (2198743983093664739003301566384962944185247885649764594012979750864449) (38607265559774895131072959091501088084177964312502135973211715739757938241) := rfl
  have hBridge3 : q11EdgeS004G024082E2LogY = N3.frac (-360602813343) (1838420442209) := rfl
  have hInt4 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-360602813343 : Int) * (-360602813343 : Int) * (3379789722331935108799681 : Int) = (130034388990886498835649 : Int) * 1838420442209 * 1838420442209 := rfl
  have hBridge8 : (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogY) = N3.frac (130034388990886498835649) (3379789722331935108799681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082E2LogY ^ 2) = (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogY) := pow_two q11EdgeS004G024082E2LogY
  have hBridge10 : (q11EdgeS004G024082E2LogY ^ 2) = N3.frac (130034388990886498835649) (3379789722331935108799681) := hBridge9.trans hBridge8
  have hInt11 : (38607265559774895131072959091501088084177964312502135973211715739757938241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (130484439346266874091670286970709559803949905156867322560841485121104243002978328180369032838501121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2198743983093664739003301566384962944185247885649764594012979750864449 : Int) * (130034388990886498835649 : Int) * (130484439346266874091670286970709559803949905156867322560841485121104243002978328180369032838501121 : Int) = (285912330388972768257104919109613373886287269710278761345404189441304501773550858139727942401 : Int) * 38607265559774895131072959091501088084177964312502135973211715739757938241 * 3379789722331935108799681 := rfl
  have hBridge15 : (q11EdgeS004G024082E2LogP3 * (q11EdgeS004G024082E2LogY ^ 2)) = N3.frac (285912330388972768257104919109613373886287269710278761345404189441304501773550858139727942401) (130484439346266874091670286970709559803949905156867322560841485121104243002978328180369032838501121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (130484439346266874091670286970709559803949905156867322560841485121104243002978328180369032838501121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (130484439346266874091670286970709559803949905156867322560841485121104243002978328180369032838501121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (285912330388972768257104919109613373886287269710278761345404189441304501773550858139727942401 : Int) * 130484439346266874091670286970709559803949905156867322560841485121104243002978328180369032838501121 = (285912330388972768257104919109613373886287269710278761345404189441304501773550858139727942401 : Int) * 130484439346266874091670286970709559803949905156867322560841485121104243002978328180369032838501121 := rfl
  have hBridge19 : (q11EdgeS004G024082E2LogP3 * (q11EdgeS004G024082E2LogY ^ 2)) = q11EdgeS004G024082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082E2LogY ^ 2) 3 q11EdgeS004G024082E2LogP3 q11EdgeS004G024082E2LogP4 q11EdgeS004G024082E2LogP3_exact hBridge19
theorem q11EdgeS004G024082E2LogP5_exact : (q11EdgeS004G024082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G024082E2LogP5 := by
  have hBridge1 : q11EdgeS004G024082E2LogP5 = N3.frac (37178435187090543902049021941071041726298089442144185220849357466086155119317060241539605926149102160078117037453249) (441009967026757546695163792905697704019048681777235536597207746845176618099386978616335837189721525493987466706581482942401) := rfl
  have hBridge2 : q11EdgeS004G024082E2LogP4 = N3.frac (285912330388972768257104919109613373886287269710278761345404189441304501773550858139727942401) (130484439346266874091670286970709559803949905156867322560841485121104243002978328180369032838501121) := rfl
  have hBridge3 : q11EdgeS004G024082E2LogY = N3.frac (-360602813343) (1838420442209) := rfl
  have hInt4 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-360602813343 : Int) * (-360602813343 : Int) * (3379789722331935108799681 : Int) = (130034388990886498835649 : Int) * 1838420442209 * 1838420442209 := rfl
  have hBridge8 : (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogY) = N3.frac (130034388990886498835649) (3379789722331935108799681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082E2LogY ^ 2) = (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogY) := pow_two q11EdgeS004G024082E2LogY
  have hBridge10 : (q11EdgeS004G024082E2LogY ^ 2) = N3.frac (130034388990886498835649) (3379789722331935108799681) := hBridge9.trans hBridge8
  have hInt11 : (130484439346266874091670286970709559803949905156867322560841485121104243002978328180369032838501121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (441009967026757546695163792905697704019048681777235536597207746845176618099386978616335837189721525493987466706581482942401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (285912330388972768257104919109613373886287269710278761345404189441304501773550858139727942401 : Int) * (130034388990886498835649 : Int) * (441009967026757546695163792905697704019048681777235536597207746845176618099386978616335837189721525493987466706581482942401 : Int) = (37178435187090543902049021941071041726298089442144185220849357466086155119317060241539605926149102160078117037453249 : Int) * 130484439346266874091670286970709559803949905156867322560841485121104243002978328180369032838501121 * 3379789722331935108799681 := rfl
  have hBridge15 : (q11EdgeS004G024082E2LogP4 * (q11EdgeS004G024082E2LogY ^ 2)) = N3.frac (37178435187090543902049021941071041726298089442144185220849357466086155119317060241539605926149102160078117037453249) (441009967026757546695163792905697704019048681777235536597207746845176618099386978616335837189721525493987466706581482942401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (441009967026757546695163792905697704019048681777235536597207746845176618099386978616335837189721525493987466706581482942401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (441009967026757546695163792905697704019048681777235536597207746845176618099386978616335837189721525493987466706581482942401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37178435187090543902049021941071041726298089442144185220849357466086155119317060241539605926149102160078117037453249 : Int) * 441009967026757546695163792905697704019048681777235536597207746845176618099386978616335837189721525493987466706581482942401 = (37178435187090543902049021941071041726298089442144185220849357466086155119317060241539605926149102160078117037453249 : Int) * 441009967026757546695163792905697704019048681777235536597207746845176618099386978616335837189721525493987466706581482942401 := rfl
  have hBridge19 : (q11EdgeS004G024082E2LogP4 * (q11EdgeS004G024082E2LogY ^ 2)) = q11EdgeS004G024082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082E2LogY ^ 2) 4 q11EdgeS004G024082E2LogP4 q11EdgeS004G024082E2LogP5 q11EdgeS004G024082E2LogP4_exact hBridge19
theorem q11EdgeS004G024082E2LogP6_exact : (q11EdgeS004G024082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G024082E2LogP6 := by
  have hBridge1 : q11EdgeS004G024082E2LogP6 = N3.frac (4834475103190593851614322555779381272118045607595943831908088487084866576951269636110018248064368014379496598982218180969915164562772073601) (1490520954002980746693020150963212353657156505161885564055038775360239456216109333040918098453229181035470502446206468144698138017193820575170174081) := rfl
  have hBridge2 : q11EdgeS004G024082E2LogP5 = N3.frac (37178435187090543902049021941071041726298089442144185220849357466086155119317060241539605926149102160078117037453249) (441009967026757546695163792905697704019048681777235536597207746845176618099386978616335837189721525493987466706581482942401) := rfl
  have hBridge3 : q11EdgeS004G024082E2LogY = N3.frac (-360602813343) (1838420442209) := rfl
  have hInt4 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-360602813343 : Int) * (-360602813343 : Int) * (3379789722331935108799681 : Int) = (130034388990886498835649 : Int) * 1838420442209 * 1838420442209 := rfl
  have hBridge8 : (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogY) = N3.frac (130034388990886498835649) (3379789722331935108799681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082E2LogY ^ 2) = (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogY) := pow_two q11EdgeS004G024082E2LogY
  have hBridge10 : (q11EdgeS004G024082E2LogY ^ 2) = N3.frac (130034388990886498835649) (3379789722331935108799681) := hBridge9.trans hBridge8
  have hInt11 : (441009967026757546695163792905697704019048681777235536597207746845176618099386978616335837189721525493987466706581482942401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1490520954002980746693020150963212353657156505161885564055038775360239456216109333040918098453229181035470502446206468144698138017193820575170174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37178435187090543902049021941071041726298089442144185220849357466086155119317060241539605926149102160078117037453249 : Int) * (130034388990886498835649 : Int) * (1490520954002980746693020150963212353657156505161885564055038775360239456216109333040918098453229181035470502446206468144698138017193820575170174081 : Int) = (4834475103190593851614322555779381272118045607595943831908088487084866576951269636110018248064368014379496598982218180969915164562772073601 : Int) * 441009967026757546695163792905697704019048681777235536597207746845176618099386978616335837189721525493987466706581482942401 * 3379789722331935108799681 := rfl
  have hBridge15 : (q11EdgeS004G024082E2LogP5 * (q11EdgeS004G024082E2LogY ^ 2)) = N3.frac (4834475103190593851614322555779381272118045607595943831908088487084866576951269636110018248064368014379496598982218180969915164562772073601) (1490520954002980746693020150963212353657156505161885564055038775360239456216109333040918098453229181035470502446206468144698138017193820575170174081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1490520954002980746693020150963212353657156505161885564055038775360239456216109333040918098453229181035470502446206468144698138017193820575170174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1490520954002980746693020150963212353657156505161885564055038775360239456216109333040918098453229181035470502446206468144698138017193820575170174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4834475103190593851614322555779381272118045607595943831908088487084866576951269636110018248064368014379496598982218180969915164562772073601 : Int) * 1490520954002980746693020150963212353657156505161885564055038775360239456216109333040918098453229181035470502446206468144698138017193820575170174081 = (4834475103190593851614322555779381272118045607595943831908088487084866576951269636110018248064368014379496598982218180969915164562772073601 : Int) * 1490520954002980746693020150963212353657156505161885564055038775360239456216109333040918098453229181035470502446206468144698138017193820575170174081 := rfl
  have hBridge19 : (q11EdgeS004G024082E2LogP5 * (q11EdgeS004G024082E2LogY ^ 2)) = q11EdgeS004G024082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082E2LogY ^ 2) 5 q11EdgeS004G024082E2LogP5 q11EdgeS004G024082E2LogP6 q11EdgeS004G024082E2LogP5_exact hBridge19
def q11EdgeS004G024082E2LogPositive : QI := ⟨((-436997448195 : Rat) / 1099511627776), ((-436997445283 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G024082E2LogPositive_exact : logPos q11EdgeS004G024082E2LogArgument q11EdgeS004G024082E2LogK = q11EdgeS004G024082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G024082E2LogArgument q11EdgeS004G024082E2LogK q11EdgeS004G024082E2LogDown q11EdgeS004G024082E2LogUp q11EdgeS004G024082E2LogY q11EdgeS004G024082E2LogH0 q11EdgeS004G024082E2LogP6 q11EdgeS004G024082E2LogPositive
    q11EdgeS004G024082E2LogDown_exact q11EdgeS004G024082E2LogUp_exact q11EdgeS004G024082E2LogY_exact q11EdgeS004G024082E2LogH0_exact q11EdgeS004G024082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082E2LogDown = N3.frac (738908814433) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G024082E2LogUp = N3.frac (369454407217) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G024082E2LogY = N3.frac (-360602813343) (1838420442209) := rfl
  have hBridge7 : q11EdgeS004G024082E2LogH0 = N3.frac (172018018810436402407869145581612592430137594763847837921139617726111305181117116187273083630411963920364687511505599627496972) (169788837305301655477638060268693616047333742484235681589924982535392997968263986767289297318042787315185174682033870932824385) := rfl
  have hBridge8 : q11EdgeS004G024082E2LogP6 = N3.frac (4834475103190593851614322555779381272118045607595943831908088487084866576951269636110018248064368014379496598982218180969915164562772073601) (1490520954002980746693020150963212353657156505161885564055038775360239456216109333040918098453229181035470502446206468144698138017193820575170174081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (738908814433 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 738908814432 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G024082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1838420442209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1838420442208 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-360602813343 : Int) * 1 < (0 : Int) * 1838420442209 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360602813342 rfl
  have hBridge16 : q11EdgeS004G024082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G024082E2LogY) = N3.frac (360602813343) (1838420442209) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-360602813343) (1838420442209))
  have hInt18 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (169788837305301655477638060268693616047333742484235681589924982535392997968263986767289297318042787315185174682033870932824385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (312143269360964625403339129870020710972474557533275491959926406591853797318418117100769314351669098770365664699665619967839037205038466465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-360602813343 : Int) * (172018018810436402407869145581612592430137594763847837921139617726111305181117116187273083630411963920364687511505599627496972 : Int) * (312143269360964625403339129870020710972474557533275491959926406591853797318418117100769314351669098770365664699665619967839037205038466465 : Int) = (-62030181528732460917857273258535138841023241852434796062330826724731289079468484256701679608545474223769317927199976907373580924413697396 : Int) * 1838420442209 * 169788837305301655477638060268693616047333742484235681589924982535392997968263986767289297318042787315185174682033870932824385 := rfl
  have hBridge22 : (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogH0) = N3.frac (-62030181528732460917857273258535138841023241852434796062330826724731289079468484256701679608545474223769317927199976907373580924413697396) (312143269360964625403339129870020710972474557533275491959926406591853797318418117100769314351669098770365664699665619967839037205038466465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (312143269360964625403339129870020710972474557533275491959926406591853797318418117100769314351669098770365664699665619967839037205038466465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (312143269360964625403339129870020710972474557533275491959926406591853797318418117100769314351669098770365664699665619967839037205038466465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-62030181528732460917857273258535138841023241852434796062330826724731289079468484256701679608545474223769317927199976907373580924413697396 : Int) * (312143269360964625403339129870020710972474557533275491959926406591853797318418117100769314351669098770365664699665619967839037205038466465 : Int) = (-124060363057464921835714546517070277682046483704869592124661653449462578158936968513403359217090948447538635854399953814747161848827394792 : Int) * 1 * 312143269360964625403339129870020710972474557533275491959926406591853797318418117100769314351669098770365664699665619967839037205038466465 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogH0)) = N3.frac (-124060363057464921835714546517070277682046483704869592124661653449462578158936968513403359217090948447538635854399953814747161848827394792) (312143269360964625403339129870020710972474557533275491959926406591853797318418117100769314351669098770365664699665619967839037205038466465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1490520954002980746693020150963212353657156505161885564055038775360239456216109333040918098453229181035470502446206468144698138017193820575170174081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2740204191379940413039495120307536792501561360597234649802317780612413234372949413918576705249736989903252597621530311401092022692388378067066554159419530184929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (360602813343 : Int) * (4834475103190593851614322555779381272118045607595943831908088487084866576951269636110018248064368014379496598982218180969915164562772073601 : Int) * (2740204191379940413039495120307536792501561360597234649802317780612413234372949413918576705249736989903252597621530311401092022692388378067066554159419530184929 : Int) = (1743325323247218378427002995807106930757613490497881156581464600240191408448418030597044442919079170138549152049088146488395312785374426263394460858143 : Int) * 1838420442209 * 1490520954002980746693020150963212353657156505161885564055038775360239456216109333040918098453229181035470502446206468144698138017193820575170174081 := rfl
  have hBridge32 : ((-q11EdgeS004G024082E2LogY) * q11EdgeS004G024082E2LogP6) = N3.frac (1743325323247218378427002995807106930757613490497881156581464600240191408448418030597044442919079170138549152049088146488395312785374426263394460858143) (2740204191379940413039495120307536792501561360597234649802317780612413234372949413918576705249736989903252597621530311401092022692388378067066554159419530184929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1838420442209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-360602813343 : Int) * (-360602813343 : Int) * (3379789722331935108799681 : Int) = (130034388990886498835649 : Int) * 1838420442209 * 1838420442209 := rfl
  have hBridge37 : (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogY) = N3.frac (130034388990886498835649) (3379789722331935108799681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G024082E2LogY ^ 2) = (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogY) := pow_two q11EdgeS004G024082E2LogY
  have hBridge39 : (q11EdgeS004G024082E2LogY ^ 2) = N3.frac (130034388990886498835649) (3379789722331935108799681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3379789722331935108799681 - (130034388990886498835649 : Int) * 1) * (3379789722331935108799681 : Int) = (3249755333341048609964032 : Int) * 1 * 3379789722331935108799681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G024082E2LogY ^ 2)) = N3.frac (3249755333341048609964032) (3379789722331935108799681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2740204191379940413039495120307536792501561360597234649802317780612413234372949413918576705249736989903252597621530311401092022692388378067066554159419530184929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3379789722331935108799681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2634777284083912523516971475177360327941619615261783496441039305205312872642759265138742874210846319310932176194320199481066791089769730359191759322672831397888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3249755333341048609964032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1743325323247218378427002995807106930757613490497881156581464600240191408448418030597044442919079170138549152049088146488395312785374426263394460858143 : Int) * 3379789722331935108799681 * (2634777284083912523516971475177360327941619615261783496441039305205312872642759265138742874210846319310932176194320199481066791089769730359191759322672831397888 : Int) = (1743325323247218378427002995807106930757613490497881156581464600240191408448418030597044442919079170138549152049088146488395312785374426263394460858143 : Int) * 2740204191379940413039495120307536792501561360597234649802317780612413234372949413918576705249736989903252597621530311401092022692388378067066554159419530184929 * (3249755333341048609964032 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G024082E2LogY) * q11EdgeS004G024082E2LogP6) / ((1 : Rat) - (q11EdgeS004G024082E2LogY ^ 2))) = N3.frac (1743325323247218378427002995807106930757613490497881156581464600240191408448418030597044442919079170138549152049088146488395312785374426263394460858143) (2634777284083912523516971475177360327941619615261783496441039305205312872642759265138742874210846319310932176194320199481066791089769730359191759322672831397888) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2634777284083912523516971475177360327941619615261783496441039305205312872642759265138742874210846319310932176194320199481066791089769730359191759322672831397888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1317388642041956261758485737588680163970809807630891748220519652602656436321379632569371437105423159655466088097160099740533395544884865179595879661336415698944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1743325323247218378427002995807106930757613490497881156581464600240191408448418030597044442919079170138549152049088146488395312785374426263394460858143 : Int) * (1317388642041956261758485737588680163970809807630891748220519652602656436321379632569371437105423159655466088097160099740533395544884865179595879661336415698944 : Int) = (1743325323247218378427002995807106930757613490497881156581464600240191408448418030597044442919079170138549152049088146488395312785374426263394460858143 : Int) * 1 * 2634777284083912523516971475177360327941619615261783496441039305205312872642759265138742874210846319310932176194320199481066791089769730359191759322672831397888 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G024082E2LogY) * q11EdgeS004G024082E2LogP6) / ((1 : Rat) - (q11EdgeS004G024082E2LogY ^ 2)))) = N3.frac (1743325323247218378427002995807106930757613490497881156581464600240191408448418030597044442919079170138549152049088146488395312785374426263394460858143) (1317388642041956261758485737588680163970809807630891748220519652602656436321379632569371437105423159655466088097160099740533395544884865179595879661336415698944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS004G024082E2LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G024082E2LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS004G024082E2LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G024082E2LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((369454407217 : Int) * 1099511627776 - (738908814433 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G024082E2LogUp - q11EdgeS004G024082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (738908814433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (738908814433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (738908814433 : Int) = (1 : Int) * 1099511627776 * (738908814433 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G024082E2LogUp - q11EdgeS004G024082E2LogDown) / q11EdgeS004G024082E2LogDown) = N3.frac (1) (738908814433) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (312143269360964625403339129870020710972474557533275491959926406591853797318418117100769314351669098770365664699665619967839037205038466465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1317388642041956261758485737588680163970809807630891748220519652602656436321379632569371437105423159655466088097160099740533395544884865179595879661336415698944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (507194627186153160777017008971641863128761775937893323064900066252022727983731158539208003285587916467354443917406638400105357284780673094144413669614520044093440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-124060363057464921835714546517070277682046483704869592124661653449462578158936968513403359217090948447538635854399953814747161848827394792 : Int) * 1317388642041956261758485737588680163970809807630891748220519652602656436321379632569371437105423159655466088097160099740533395544884865179595879661336415698944 - (1743325323247218378427002995807106930757613490497881156581464600240191408448418030597044442919079170138549152049088146488395312785374426263394460858143 : Int) * 312143269360964625403339129870020710972474557533275491959926406591853797318418117100769314351669098770365664699665619967839037205038466465) * (507194627186153160777017008971641863128761775937893323064900066252022727983731158539208003285587916467354443917406638400105357284780673094144413669614520044093440 : Int) = (-201582913922291964234390603687848106671166977061904967117644038192601327840291603359709537166734786328968588892679245473952176519539008188857760582583975122445727 : Int) * 312143269360964625403339129870020710972474557533275491959926406591853797318418117100769314351669098770365664699665619967839037205038466465 * 1317388642041956261758485737588680163970809807630891748220519652602656436321379632569371437105423159655466088097160099740533395544884865179595879661336415698944 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082E2LogY) * q11EdgeS004G024082E2LogP6) / ((1 : Rat) - (q11EdgeS004G024082E2LogY ^ 2))))) = N3.frac (-201582913922291964234390603687848106671166977061904967117644038192601327840291603359709537166734786328968588892679245473952176519539008188857760582583975122445727) (507194627186153160777017008971641863128761775937893323064900066252022727983731158539208003285587916467354443917406638400105357284780673094144413669614520044093440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G024082E2LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (507194627186153160777017008971641863128761775937893323064900066252022727983731158539208003285587916467354443917406638400105357284780673094144413669614520044093440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (507194627186153160777017008971641863128761775937893323064900066252022727983731158539208003285587916467354443917406638400105357284780673094144413669614520044093440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-201582913922291964234390603687848106671166977061904967117644038192601327840291603359709537166734786328968588892679245473952176519539008188857760582583975122445727 : Int) * 1 + (0 : Int) * 507194627186153160777017008971641863128761775937893323064900066252022727983731158539208003285587916467354443917406638400105357284780673094144413669614520044093440) * (507194627186153160777017008971641863128761775937893323064900066252022727983731158539208003285587916467354443917406638400105357284780673094144413669614520044093440 : Int) = (-201582913922291964234390603687848106671166977061904967117644038192601327840291603359709537166734786328968588892679245473952176519539008188857760582583975122445727 : Int) * 507194627186153160777017008971641863128761775937893323064900066252022727983731158539208003285587916467354443917406638400105357284780673094144413669614520044093440 * 1 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082E2LogY) * q11EdgeS004G024082E2LogP6) / ((1 : Rat) - (q11EdgeS004G024082E2LogY ^ 2))))) + ((q11EdgeS004G024082E2LogK : Rat) * L2.lo)) = N3.frac (-201582913922291964234390603687848106671166977061904967117644038192601327840291603359709537166734786328968588892679245473952176519539008188857760582583975122445727) (507194627186153160777017008971641863128761775937893323064900066252022727983731158539208003285587916467354443917406638400105357284780673094144413669614520044093440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (312143269360964625403339129870020710972474557533275491959926406591853797318418117100769314351669098770365664699665619967839037205038466465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1317388642041956261758485737588680163970809807630891748220519652602656436321379632569371437105423159655466088097160099740533395544884865179595879661336415698944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (507194627186153160777017008971641863128761775937893323064900066252022727983731158539208003285587916467354443917406638400105357284780673094144413669614520044093440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-124060363057464921835714546517070277682046483704869592124661653449462578158936968513403359217090948447538635854399953814747161848827394792 : Int) * 1317388642041956261758485737588680163970809807630891748220519652602656436321379632569371437105423159655466088097160099740533395544884865179595879661336415698944 + (1743325323247218378427002995807106930757613490497881156581464600240191408448418030597044442919079170138549152049088146488395312785374426263394460858143 : Int) * 312143269360964625403339129870020710972474557533275491959926406591853797318418117100769314351669098770365664699665619967839037205038466465) * (507194627186153160777017008971641863128761775937893323064900066252022727983731158539208003285587916467354443917406638400105357284780673094144413669614520044093440 : Int) = (-201582912579931465334032452299055799899694640378542579434275547624873585655344218854427653607010565281277627885996398396154303723474617344119452359770240261675617 : Int) * 312143269360964625403339129870020710972474557533275491959926406591853797318418117100769314351669098770365664699665619967839037205038466465 * 1317388642041956261758485737588680163970809807630891748220519652602656436321379632569371437105423159655466088097160099740533395544884865179595879661336415698944 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082E2LogY) * q11EdgeS004G024082E2LogP6) / ((1 : Rat) - (q11EdgeS004G024082E2LogY ^ 2))))) = N3.frac (-201582912579931465334032452299055799899694640378542579434275547624873585655344218854427653607010565281277627885996398396154303723474617344119452359770240261675617) (507194627186153160777017008971641863128761775937893323064900066252022727983731158539208003285587916467354443917406638400105357284780673094144413669614520044093440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (507194627186153160777017008971641863128761775937893323064900066252022727983731158539208003285587916467354443917406638400105357284780673094144413669614520044093440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (738908814433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (507194627186153160777017008971641863128761775937893323064900066252022727983731158539208003285587916467354443917406638400105357284780673094144413669614520044093440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-201582912579931465334032452299055799899694640378542579434275547624873585655344218854427653607010565281277627885996398396154303723474617344119452359770240261675617 : Int) * 738908814433 + (1 : Int) * 507194627186153160777017008971641863128761775937893323064900066252022727983731158539208003285587916467354443917406638400105357284780673094144413669614520044093440) * (507194627186153160777017008971641863128761775937893323064900066252022727983731158539208003285587916467354443917406638400105357284780673094144413669614520044093440 : Int) = (-201582912579245055025643659013874240925236356508094222784907233425973773887598267684125692231572893579988277628213351052104964587527131526986515420306986384611937 : Int) * 507194627186153160777017008971641863128761775937893323064900066252022727983731158539208003285587916467354443917406638400105357284780673094144413669614520044093440 * 738908814433 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082E2LogY) * q11EdgeS004G024082E2LogP6) / ((1 : Rat) - (q11EdgeS004G024082E2LogY ^ 2))))) + ((q11EdgeS004G024082E2LogUp - q11EdgeS004G024082E2LogDown) / q11EdgeS004G024082E2LogDown)) = N3.frac (-201582912579245055025643659013874240925236356508094222784907233425973773887598267684125692231572893579988277628213351052104964587527131526986515420306986384611937) (507194627186153160777017008971641863128761775937893323064900066252022727983731158539208003285587916467354443917406638400105357284780673094144413669614520044093440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G024082E2LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (507194627186153160777017008971641863128761775937893323064900066252022727983731158539208003285587916467354443917406638400105357284780673094144413669614520044093440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (507194627186153160777017008971641863128761775937893323064900066252022727983731158539208003285587916467354443917406638400105357284780673094144413669614520044093440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-201582912579245055025643659013874240925236356508094222784907233425973773887598267684125692231572893579988277628213351052104964587527131526986515420306986384611937 : Int) * 1 + (0 : Int) * 507194627186153160777017008971641863128761775937893323064900066252022727983731158539208003285587916467354443917406638400105357284780673094144413669614520044093440) * (507194627186153160777017008971641863128761775937893323064900066252022727983731158539208003285587916467354443917406638400105357284780673094144413669614520044093440 : Int) = (-201582912579245055025643659013874240925236356508094222784907233425973773887598267684125692231572893579988277628213351052104964587527131526986515420306986384611937 : Int) * 507194627186153160777017008971641863128761775937893323064900066252022727983731158539208003285587916467354443917406638400105357284780673094144413669614520044093440 * 1 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082E2LogY) * q11EdgeS004G024082E2LogP6) / ((1 : Rat) - (q11EdgeS004G024082E2LogY ^ 2))))) + ((q11EdgeS004G024082E2LogUp - q11EdgeS004G024082E2LogDown) / q11EdgeS004G024082E2LogDown)) + ((q11EdgeS004G024082E2LogK : Rat) * L2.hi)) = N3.frac (-201582912579245055025643659013874240925236356508094222784907233425973773887598267684125692231572893579988277628213351052104964587527131526986515420306986384611937) (507194627186153160777017008971641863128761775937893323064900066252022727983731158539208003285587916467354443917406638400105357284780673094144413669614520044093440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (507194627186153160777017008971641863128761775937893323064900066252022727983731158539208003285587916467354443917406638400105357284780673094144413669614520044093440 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-436997448195 : Int) * 507194627186153160777017008971641863128761775937893323064900066252022727983731158539208003285587916467354443917406638400105357284780673094144413669614520044093440 ≤ (-201582913922291964234390603687848106671166977061904967117644038192601327840291603359709537166734786328968588892679245473952176519539008188857760582583975122445727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34774129910810064493734950049867080083350668549514001531370912535086388005697627374959281112906417936429762082500339621486889536013806149024505495521954153627648 rfl
  have hInt115 : (-201582913922291964234390603687848106671166977061904967117644038192601327840291603359709537166734786328968588892679245473952176519539008188857760582583975122445727 : Int) * 1099511627776 < ((-436997448195 : Int)+1) * 507194627186153160777017008971641863128761775937893323064900066252022727983731158539208003285587916467354443917406638400105357284780673094144413669614520044093440 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 472420497275343096283282058921774783045411107388379321533529153716936339978033531164248722172681498530924681834906298778618467748766866945119908174092565890465791 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082E2LogY) * q11EdgeS004G024082E2LogP6) / ((1 : Rat) - (q11EdgeS004G024082E2LogY ^ 2))))) + ((q11EdgeS004G024082E2LogK : Rat) * L2.lo))) = N3.frac (-436997448195) 1099511627776 := root129_rdn_cert (-436997448195 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (507194627186153160777017008971641863128761775937893323064900066252022727983731158539208003285587916467354443917406638400105357284780673094144413669614520044093440 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-436997445283 : Int)-1) * 507194627186153160777017008971641863128761775937893323064900066252022727983731158539208003285587916467354443917406638400105357284780673094144413669614520044093440 < (-201582912579245055025643659013874240925236356508094222784907233425973773887598267684125692231572893579988277628213351052104964587527131526986515420306986384611937 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 286907714653996358344840582391868565340075014467661733547055701356037635372661123569087591282954984035687921512762365048420184598072351597773470970904264832974847 rfl
  have hInt119 : (-201582912579245055025643659013874240925236356508094222784907233425973773887598267684125692231572893579988277628213351052104964587527131526986515420306986384611937 : Int) * 1099511627776 ≤ (-436997445283 : Int) * 507194627186153160777017008971641863128761775937893323064900066252022727983731158539208003285587916467354443917406638400105357284780673094144413669614520044093440 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 220286912532156802432176426579773297788686761470231589517844364895985092611070034970120412002632932431666522404644273351685172686708321496370942698710255211118592 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082E2LogY) * q11EdgeS004G024082E2LogP6) / ((1 : Rat) - (q11EdgeS004G024082E2LogY ^ 2))))) + ((q11EdgeS004G024082E2LogUp - q11EdgeS004G024082E2LogDown) / q11EdgeS004G024082E2LogDown)) + ((q11EdgeS004G024082E2LogK : Rat) * L2.hi))) = N3.frac (-436997445283) 1099511627776 := root129_rup_cert (-436997445283 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G024082E2LogPositive.lo = N3.frac (-436997448195) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G024082E2LogPositive.hi = N3.frac (-436997445283) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-436997448195 : Int) * 1099511627776 = (-436997448195 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082E2LogY) * q11EdgeS004G024082E2LogP6) / ((1 : Rat) - (q11EdgeS004G024082E2LogY ^ 2))))) + ((q11EdgeS004G024082E2LogK : Rat) * L2.lo))) = q11EdgeS004G024082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-436997445283 : Int) * 1099511627776 = (-436997445283 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G024082E2LogY * q11EdgeS004G024082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082E2LogY) * q11EdgeS004G024082E2LogP6) / ((1 : Rat) - (q11EdgeS004G024082E2LogY ^ 2))))) + ((q11EdgeS004G024082E2LogUp - q11EdgeS004G024082E2LogDown) / q11EdgeS004G024082E2LogDown)) + ((q11EdgeS004G024082E2LogK : Rat) * L2.hi))) = q11EdgeS004G024082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G024082E2LogValue : QI := ⟨((-436997448195 : Rat) / 1099511627776), ((-436997445283 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G024082E2LogValue_exact : logI q11EdgeS004G024082E2LogArgument = q11EdgeS004G024082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G024082E2LogArgument q11EdgeS004G024082E2LogK q11EdgeS004G024082E2LogPositive q11EdgeS004G024082E2LogValue q11EdgeS004G024082E2LogK_exact q11EdgeS004G024082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082E2LogArgument = N3.frac (23298244827610059242499678536766707362951601) (34668271096992912541193318904224190025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34668271096992912541193318904224190025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34668271096992912541193318904224190024999999 rfl
  have hInt7 : (0 : Int) * 34668271096992912541193318904224190025000000 < (23298244827610059242499678536766707362951601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23298244827610059242499678536766707362951600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G024082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082E2LogPositive.lo = N3.frac (-436997448195) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G024082E2LogPositive.hi = N3.frac (-436997445283) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G024082E2LogValue.lo = N3.frac (-436997448195) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G024082E2LogValue.hi = N3.frac (-436997445283) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-436997448195 : Int) * 1099511627776 = (-436997448195 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G024082E2LogPositive.lo = q11EdgeS004G024082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-436997445283 : Int) * 1099511627776 = (-436997445283 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G024082E2LogPositive.hi = q11EdgeS004G024082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G024082E2AtanMagnitude : Rat := ((122672229925324875449 : Rat) / 4825266453950000000000)
def q11EdgeS004G024082E2AtanReduced : Rat := ((122672229925324875449 : Rat) / 4825266453950000000000)
def q11EdgeS004G024082E2AtanRatio : Rat := ((122672229925324875449 : Rat) / 4825266453950000000000)
def q11EdgeS004G024082E2AtanDown : Rat := ((6988191455 : Rat) / 274877906944)
def q11EdgeS004G024082E2AtanUp : Rat := ((27952765821 : Rat) / 1099511627776)
def q11EdgeS004G024082E2AtanIndex : Nat := 0
theorem q11EdgeS004G024082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G024082E2AtanArgument = q11EdgeS004G024082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G024082E2AtanArgument = N3.frac (122672229925324875449) (4825266453950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt5 : (0 : Int) * 4825266453950000000000 ≤ (122672229925324875449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122672229925324875449 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G024082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G024082E2AtanMagnitude = N3.frac (122672229925324875449) (4825266453950000000000) := rfl
  have hInt8 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (122672229925324875449 : Int) * 4825266453950000000000 = (122672229925324875449 : Int) * 4825266453950000000000 := rfl
  have hBridge11 : q11EdgeS004G024082E2AtanArgument = q11EdgeS004G024082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G024082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G024082E2AtanMagnitude = q11EdgeS004G024082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G024082E2AtanMagnitude = N3.frac (122672229925324875449) (4825266453950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (122672229925324875449 : Int) * 1 ≤ (1 : Int) * 4825266453950000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4702594224024675124551 rfl
  have hBridge6 : q11EdgeS004G024082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G024082E2AtanReduced = N3.frac (122672229925324875449) (4825266453950000000000) := rfl
  have hInt8 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (122672229925324875449 : Int) * 4825266453950000000000 = (122672229925324875449 : Int) * 4825266453950000000000 := rfl
  have hBridge11 : q11EdgeS004G024082E2AtanMagnitude = q11EdgeS004G024082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G024082E2AtanIndex_exact : atIdx q11EdgeS004G024082E2AtanReduced = q11EdgeS004G024082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G024082E2AtanReduced = N3.frac (122672229925324875449) (4825266453950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (122672229925324875449 : Int) * 8 < (1 : Int) * 4825266453950000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3843888614547400996407 rfl
  have hBridge13 : q11EdgeS004G024082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G024082E2AtanIndex]
theorem q11EdgeS004G024082E2AtanRatio_exact : (q11EdgeS004G024082E2AtanReduced - (q11EdgeS004G024082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G024082E2AtanReduced * ((q11EdgeS004G024082E2AtanIndex : Rat) / 4)) = q11EdgeS004G024082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G024082E2AtanReduced = N3.frac (122672229925324875449) (4825266453950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G024082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G024082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G024082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G024082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((122672229925324875449 : Int) * 1 - (0 : Int) * 4825266453950000000000) * (4825266453950000000000 : Int) = (122672229925324875449 : Int) * 4825266453950000000000 * 1 := rfl
  have hBridge16 : (q11EdgeS004G024082E2AtanReduced - ((q11EdgeS004G024082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (122672229925324875449) (4825266453950000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (122672229925324875449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4825266453950000000000 * 1 := rfl
  have hBridge22 : (q11EdgeS004G024082E2AtanReduced * ((q11EdgeS004G024082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G024082E2AtanReduced * ((q11EdgeS004G024082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (122672229925324875449 : Int) * 1 * (4825266453950000000000 : Int) = (122672229925324875449 : Int) * 4825266453950000000000 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G024082E2AtanReduced - ((q11EdgeS004G024082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G024082E2AtanReduced * ((q11EdgeS004G024082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (122672229925324875449) (4825266453950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G024082E2AtanRatio = N3.frac (122672229925324875449) (4825266453950000000000) := rfl
  have hInt35 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4825266453950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (122672229925324875449 : Int) * 4825266453950000000000 = (122672229925324875449 : Int) * 4825266453950000000000 := rfl
  have hBridge38 : ((q11EdgeS004G024082E2AtanReduced - ((q11EdgeS004G024082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G024082E2AtanReduced * ((q11EdgeS004G024082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G024082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G024082E2AtanDown_exact : rdn q11EdgeS004G024082E2AtanRatio = q11EdgeS004G024082E2AtanDown := by
  have hBridge1 : q11EdgeS004G024082E2AtanRatio = N3.frac (122672229925324875449) (4825266453950000000000) := rfl
  have hInt2 : 0 < (4825266453950000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (27952765820 : Int) * 4825266453950000000000 ≤ (122672229925324875449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1739528741554448871424 rfl
  have hInt4 : (122672229925324875449 : Int) * 1099511627776 < ((27952765820 : Int)+1) * 4825266453950000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3085737712395551128575 rfl
  have hBridge5 : (rdn q11EdgeS004G024082E2AtanRatio) = N3.frac (27952765820) 1099511627776 := root129_rdn_cert (27952765820 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G024082E2AtanDown = N3.frac (6988191455) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27952765820 : Int) * 274877906944 = (6988191455 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G024082E2AtanRatio) = q11EdgeS004G024082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G024082E2AtanUp_exact : rup q11EdgeS004G024082E2AtanRatio = q11EdgeS004G024082E2AtanUp := by
  have hBridge1 : q11EdgeS004G024082E2AtanRatio = N3.frac (122672229925324875449) (4825266453950000000000) := rfl
  have hInt2 : 0 < (4825266453950000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((27952765821 : Int)-1) * 4825266453950000000000 < (122672229925324875449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1739528741554448871423 rfl
  have hInt4 : (122672229925324875449 : Int) * 1099511627776 ≤ (27952765821 : Int) * 4825266453950000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3085737712395551128576 rfl
  have hBridge5 : (rup q11EdgeS004G024082E2AtanRatio) = N3.frac (27952765821) 1099511627776 := root129_rup_cert (27952765821 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G024082E2AtanUp = N3.frac (27952765821) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27952765821 : Int) * 1099511627776 = (27952765821 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G024082E2AtanRatio) = q11EdgeS004G024082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G024082E2AtanH0 : Rat := ((243747409165092321698075373531441876319705566563098487018600252580891325185820760519637770390538013037570103061116599 : Rat) / (99 * 2 ^ 380))
def q11EdgeS004G024082E2AtanH1 : Rat := ((1075138094108451364913163030307601205033214472483605884110200992195631890068784611905375469833 : Rat) / (99 * 2 ^ 304))
def q11EdgeS004G024082E2AtanH2 : Rat := ((42684850457573219837134836479512820409680775536083983925638981557376019 : Rat) / (495 * 2 ^ 228))
def q11EdgeS004G024082E2AtanH3 : Rat := ((564906117747604625245423568176258898138927391679 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G024082E2AtanH4 : Rat := ((830696987606751942457271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G024082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G024082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G024082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G024082E2AtanP1 : Rat := ((48834819811735017025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G024082E2AtanP2 : Rat := ((2384839626044626923669324814577039850625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G024082E2AtanP3 : Rat := ((116463213417774876189148162466571056492007323196187831890625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G024082E2AtanP4 : Rat := ((5687460041952675987908157839253041874475475109872135531463306806709322312890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G024082E2AtanP5 : Rat := ((277746086335201812418603733992290592921885706189998553079501074252592514669665170552358861337890625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G024082E2AtanP6 : Rat := ((13563680079594177957866628642663816939703545264669997159141950940145086421581917440296794485850535475694135761962890625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G024082E2AtanH6_exact : hsum (-q11EdgeS004G024082E2AtanDown ^ 2) 6 0 = q11EdgeS004G024082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G024082E2AtanDown = N3.frac (6988191455) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6988191455 : Int) * (6988191455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (48834819811735017025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanDown) = N3.frac (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082E2AtanDown ^ 2) = (q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanDown) := pow_two q11EdgeS004G024082E2AtanDown
  have hBridge8 : (q11EdgeS004G024082E2AtanDown ^ 2) = N3.frac (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082E2AtanDown ^ 2)) = N3.frac (-48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G024082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G024082E2AtanH5_exact : hsum (-q11EdgeS004G024082E2AtanDown ^ 2) 5 1 = q11EdgeS004G024082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G024082E2AtanDown = N3.frac (6988191455) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6988191455 : Int) * (6988191455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (48834819811735017025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanDown) = N3.frac (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082E2AtanDown ^ 2) = (q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanDown) := pow_two q11EdgeS004G024082E2AtanDown
  have hBridge8 : (q11EdgeS004G024082E2AtanDown ^ 2) = N3.frac (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082E2AtanDown ^ 2)) = N3.frac (-48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-48834819811735017025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G024082E2AtanDown ^ 2)) * q11EdgeS004G024082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G024082E2AtanDown ^ 2)) * q11EdgeS004G024082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G024082E2AtanDown ^ 2)) * q11EdgeS004G024082E2AtanH6)) = q11EdgeS004G024082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082E2AtanDown ^ 2) 5 0 q11EdgeS004G024082E2AtanH6 q11EdgeS004G024082E2AtanH5 q11EdgeS004G024082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4684ffb09c80ed28 : q11EdgeS004G024082E2AtanH4 = N3.frac (830696987606751942457271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G024082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082E2AtanH4_exact : hsum (-q11EdgeS004G024082E2AtanDown ^ 2) 4 2 = q11EdgeS004G024082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G024082E2AtanDown = N3.frac (6988191455) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6988191455 : Int) * (6988191455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (48834819811735017025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanDown) = N3.frac (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082E2AtanDown ^ 2) = (q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanDown) := pow_two q11EdgeS004G024082E2AtanDown
  have hBridge8 : (q11EdgeS004G024082E2AtanDown ^ 2) = N3.frac (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082E2AtanDown ^ 2)) = N3.frac (-48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082E2AtanH4 = N3.frac (830696987606751942457271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4684ffb09c80ed28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-48834819811735017025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-48834819811735017025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G024082E2AtanDown ^ 2)) * q11EdgeS004G024082E2AtanH5) = N3.frac (-48834819811735017025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-48834819811735017025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830696987606751942457271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G024082E2AtanDown ^ 2)) * q11EdgeS004G024082E2AtanH5)) = N3.frac (830696987606751942457271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830696987606751942457271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830696987606751942457271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G024082E2AtanDown ^ 2)) * q11EdgeS004G024082E2AtanH5)) = q11EdgeS004G024082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082E2AtanDown ^ 2) 4 1 q11EdgeS004G024082E2AtanH5 q11EdgeS004G024082E2AtanH4 q11EdgeS004G024082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6d4e3350e7d1f533 : q11EdgeS004G024082E2AtanH3 = N3.frac (564906117747604625245423568176258898138927391679) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G024082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082E2AtanH3_exact : hsum (-q11EdgeS004G024082E2AtanDown ^ 2) 3 3 = q11EdgeS004G024082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G024082E2AtanDown = N3.frac (6988191455) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6988191455 : Int) * (6988191455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (48834819811735017025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanDown) = N3.frac (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082E2AtanDown ^ 2) = (q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanDown) := pow_two q11EdgeS004G024082E2AtanDown
  have hBridge8 : (q11EdgeS004G024082E2AtanDown ^ 2) = N3.frac (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082E2AtanDown ^ 2)) = N3.frac (-48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082E2AtanH3 = N3.frac (564906117747604625245423568176258898138927391679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6d4e3350e7d1f533
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082E2AtanH4 = N3.frac (830696987606751942457271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4684ffb09c80ed28
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-48834819811735017025 : Int) * (830696987606751942457271 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-40566937707926807665382246534453695520038775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082E2AtanDown ^ 2)) * q11EdgeS004G024082E2AtanH4) = N3.frac (-40566937707926807665382246534453695520038775) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-40566937707926807665382246534453695520038775 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564906117747604625245423568176258898138927391679 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G024082E2AtanDown ^ 2)) * q11EdgeS004G024082E2AtanH4)) = N3.frac (564906117747604625245423568176258898138927391679) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564906117747604625245423568176258898138927391679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564906117747604625245423568176258898138927391679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G024082E2AtanDown ^ 2)) * q11EdgeS004G024082E2AtanH4)) = q11EdgeS004G024082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082E2AtanDown ^ 2) 3 2 q11EdgeS004G024082E2AtanH4 q11EdgeS004G024082E2AtanH3 q11EdgeS004G024082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f180ab38d8448574 : q11EdgeS004G024082E2AtanH2 = N3.frac (42684850457573219837134836479512820409680775536083983925638981557376019) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G024082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082E2AtanH2_exact : hsum (-q11EdgeS004G024082E2AtanDown ^ 2) 2 4 = q11EdgeS004G024082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G024082E2AtanDown = N3.frac (6988191455) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6988191455 : Int) * (6988191455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (48834819811735017025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanDown) = N3.frac (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082E2AtanDown ^ 2) = (q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanDown) := pow_two q11EdgeS004G024082E2AtanDown
  have hBridge8 : (q11EdgeS004G024082E2AtanDown ^ 2) = N3.frac (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082E2AtanDown ^ 2)) = N3.frac (-48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082E2AtanH2 = N3.frac (42684850457573219837134836479512820409680775536083983925638981557376019) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f180ab38d8448574
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082E2AtanH3 = N3.frac (564906117747604625245423568176258898138927391679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6d4e3350e7d1f533
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-48834819811735017025 : Int) * (564906117747604625245423568176258898138927391679 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-3941012638678719523543083665254915472092245844056576885827415476425 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082E2AtanDown ^ 2)) * q11EdgeS004G024082E2AtanH3) = N3.frac (-3941012638678719523543083665254915472092245844056576885827415476425) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-3941012638678719523543083665254915472092245844056576885827415476425 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42684850457573219837134836479512820409680775536083983925638981557376019 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G024082E2AtanDown ^ 2)) * q11EdgeS004G024082E2AtanH3)) = N3.frac (42684850457573219837134836479512820409680775536083983925638981557376019) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42684850457573219837134836479512820409680775536083983925638981557376019 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42684850457573219837134836479512820409680775536083983925638981557376019 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G024082E2AtanDown ^ 2)) * q11EdgeS004G024082E2AtanH3)) = q11EdgeS004G024082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082E2AtanDown ^ 2) 2 3 q11EdgeS004G024082E2AtanH3 q11EdgeS004G024082E2AtanH2 q11EdgeS004G024082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ea5a7c3fbf94e594 : q11EdgeS004G024082E2AtanH1 = N3.frac (1075138094108451364913163030307601205033214472483605884110200992195631890068784611905375469833) (((99 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G024082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082E2AtanH1_exact : hsum (-q11EdgeS004G024082E2AtanDown ^ 2) 1 5 = q11EdgeS004G024082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G024082E2AtanDown = N3.frac (6988191455) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6988191455 : Int) * (6988191455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (48834819811735017025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanDown) = N3.frac (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082E2AtanDown ^ 2) = (q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanDown) := pow_two q11EdgeS004G024082E2AtanDown
  have hBridge8 : (q11EdgeS004G024082E2AtanDown ^ 2) = N3.frac (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082E2AtanDown ^ 2)) = N3.frac (-48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082E2AtanH1 = N3.frac (1075138094108451364913163030307601205033214472483605884110200992195631890068784611905375469833) (((99 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ea5a7c3fbf94e594
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082E2AtanH2 = N3.frac (42684850457573219837134836479512820409680775536083983925638981557376019) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f180ab38d8448574
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-48834819811735017025 : Int) * (42684850457573219837134836479512820409680775536083983925638981557376019 : Int) * (((99 * 2 ^ 304 : Nat) : Int) : Int) = (-416901396157288636576293172550464001960839372008456225681165063481436206257168959458344695 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082E2AtanDown ^ 2)) * q11EdgeS004G024082E2AtanH2) = N3.frac (-416901396157288636576293172550464001960839372008456225681165063481436206257168959458344695) (((99 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 304 : Nat) : Int) + (-416901396157288636576293172550464001960839372008456225681165063481436206257168959458344695 : Int) * 3) * (((99 * 2 ^ 304 : Nat) : Int) : Int) = (1075138094108451364913163030307601205033214472483605884110200992195631890068784611905375469833 : Int) * 3 * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G024082E2AtanDown ^ 2)) * q11EdgeS004G024082E2AtanH2)) = N3.frac (1075138094108451364913163030307601205033214472483605884110200992195631890068784611905375469833) (((99 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (1075138094108451364913163030307601205033214472483605884110200992195631890068784611905375469833 : Int) * ((99 * 2 ^ 304 : Nat) : Int) = (1075138094108451364913163030307601205033214472483605884110200992195631890068784611905375469833 : Int) * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G024082E2AtanDown ^ 2)) * q11EdgeS004G024082E2AtanH2)) = q11EdgeS004G024082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082E2AtanDown ^ 2) 1 4 q11EdgeS004G024082E2AtanH2 q11EdgeS004G024082E2AtanH1 q11EdgeS004G024082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8a4bc12be6c67c57 : q11EdgeS004G024082E2AtanH0 = N3.frac (243747409165092321698075373531441876319705566563098487018600252580891325185820760519637770390538013037570103061116599) (((99 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G024082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082E2AtanH0_exact : hsum (-q11EdgeS004G024082E2AtanDown ^ 2) 0 6 = q11EdgeS004G024082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G024082E2AtanDown = N3.frac (6988191455) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6988191455 : Int) * (6988191455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (48834819811735017025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanDown) = N3.frac (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082E2AtanDown ^ 2) = (q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanDown) := pow_two q11EdgeS004G024082E2AtanDown
  have hBridge8 : (q11EdgeS004G024082E2AtanDown ^ 2) = N3.frac (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082E2AtanDown ^ 2)) = N3.frac (-48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082E2AtanH0 = N3.frac (243747409165092321698075373531441876319705566563098487018600252580891325185820760519637770390538013037570103061116599) (((99 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8a4bc12be6c67c57
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082E2AtanH1 = N3.frac (1075138094108451364913163030307601205033214472483605884110200992195631890068784611905375469833) (((99 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ea5a7c3fbf94e594
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-48834819811735017025 : Int) * (1075138094108451364913163030307601205033214472483605884110200992195631890068784611905375469833 : Int) * (((99 * 2 ^ 380 : Nat) : Int) : Int) = (-52504175098518427901187088196734099225320172906464239329812857879078275318230138488002061562402489920907628906825 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082E2AtanDown ^ 2)) * q11EdgeS004G024082E2AtanH1) = N3.frac (-52504175098518427901187088196734099225320172906464239329812857879078275318230138488002061562402489920907628906825) (((99 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 380 : Nat) : Int) + (-52504175098518427901187088196734099225320172906464239329812857879078275318230138488002061562402489920907628906825 : Int) * 1) * (((99 * 2 ^ 380 : Nat) : Int) : Int) = (243747409165092321698075373531441876319705566563098487018600252580891325185820760519637770390538013037570103061116599 : Int) * 1 * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G024082E2AtanDown ^ 2)) * q11EdgeS004G024082E2AtanH1)) = N3.frac (243747409165092321698075373531441876319705566563098487018600252580891325185820760519637770390538013037570103061116599) (((99 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (243747409165092321698075373531441876319705566563098487018600252580891325185820760519637770390538013037570103061116599 : Int) * ((99 * 2 ^ 380 : Nat) : Int) = (243747409165092321698075373531441876319705566563098487018600252580891325185820760519637770390538013037570103061116599 : Int) * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G024082E2AtanDown ^ 2)) * q11EdgeS004G024082E2AtanH1)) = q11EdgeS004G024082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082E2AtanDown ^ 2) 0 5 q11EdgeS004G024082E2AtanH1 q11EdgeS004G024082E2AtanH0 q11EdgeS004G024082E2AtanH1_exact hBridge33
theorem q11EdgeS004G024082E2AtanP0_exact : (q11EdgeS004G024082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G024082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G024082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G024082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d3de3774d0e5a892 : q11EdgeS004G024082E2AtanP1 = N3.frac (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G024082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082E2AtanP1_exact : (q11EdgeS004G024082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G024082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G024082E2AtanP1 = N3.frac (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d3de3774d0e5a892
  have hBridge2 : q11EdgeS004G024082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G024082E2AtanDown = N3.frac (6988191455) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6988191455 : Int) * (6988191455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (48834819811735017025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanDown) = N3.frac (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082E2AtanDown ^ 2) = (q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanDown) := pow_two q11EdgeS004G024082E2AtanDown
  have hBridge10 : (q11EdgeS004G024082E2AtanDown ^ 2) = N3.frac (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (48834819811735017025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (48834819811735017025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082E2AtanP0 * (q11EdgeS004G024082E2AtanDown ^ 2)) = N3.frac (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48834819811735017025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (48834819811735017025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082E2AtanP0 * (q11EdgeS004G024082E2AtanDown ^ 2)) = q11EdgeS004G024082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082E2AtanDown ^ 2) 0 q11EdgeS004G024082E2AtanP0 q11EdgeS004G024082E2AtanP1 q11EdgeS004G024082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c7176d5e03da0147 : q11EdgeS004G024082E2AtanP2 = N3.frac (2384839626044626923669324814577039850625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G024082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082E2AtanP2_exact : (q11EdgeS004G024082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G024082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G024082E2AtanP2 = N3.frac (2384839626044626923669324814577039850625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c7176d5e03da0147
  have hBridge2 : q11EdgeS004G024082E2AtanP1 = N3.frac (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d3de3774d0e5a892
  have hBridge3 : q11EdgeS004G024082E2AtanDown = N3.frac (6988191455) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6988191455 : Int) * (6988191455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (48834819811735017025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanDown) = N3.frac (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082E2AtanDown ^ 2) = (q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanDown) := pow_two q11EdgeS004G024082E2AtanDown
  have hBridge10 : (q11EdgeS004G024082E2AtanDown ^ 2) = N3.frac (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48834819811735017025 : Int) * (48834819811735017025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (2384839626044626923669324814577039850625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082E2AtanP1 * (q11EdgeS004G024082E2AtanDown ^ 2)) = N3.frac (2384839626044626923669324814577039850625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2384839626044626923669324814577039850625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (2384839626044626923669324814577039850625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082E2AtanP1 * (q11EdgeS004G024082E2AtanDown ^ 2)) = q11EdgeS004G024082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082E2AtanDown ^ 2) 1 q11EdgeS004G024082E2AtanP1 q11EdgeS004G024082E2AtanP2 q11EdgeS004G024082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9887ac1e610b3f4e : q11EdgeS004G024082E2AtanP3 = N3.frac (116463213417774876189148162466571056492007323196187831890625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G024082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082E2AtanP3_exact : (q11EdgeS004G024082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G024082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G024082E2AtanP3 = N3.frac (116463213417774876189148162466571056492007323196187831890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9887ac1e610b3f4e
  have hBridge2 : q11EdgeS004G024082E2AtanP2 = N3.frac (2384839626044626923669324814577039850625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c7176d5e03da0147
  have hBridge3 : q11EdgeS004G024082E2AtanDown = N3.frac (6988191455) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6988191455 : Int) * (6988191455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (48834819811735017025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanDown) = N3.frac (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082E2AtanDown ^ 2) = (q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanDown) := pow_two q11EdgeS004G024082E2AtanDown
  have hBridge10 : (q11EdgeS004G024082E2AtanDown ^ 2) = N3.frac (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2384839626044626923669324814577039850625 : Int) * (48834819811735017025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (116463213417774876189148162466571056492007323196187831890625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082E2AtanP2 * (q11EdgeS004G024082E2AtanDown ^ 2)) = N3.frac (116463213417774876189148162466571056492007323196187831890625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (116463213417774876189148162466571056492007323196187831890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (116463213417774876189148162466571056492007323196187831890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082E2AtanP2 * (q11EdgeS004G024082E2AtanDown ^ 2)) = q11EdgeS004G024082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082E2AtanDown ^ 2) 2 q11EdgeS004G024082E2AtanP2 q11EdgeS004G024082E2AtanP3 q11EdgeS004G024082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9bf8a6a4855f1485 : q11EdgeS004G024082E2AtanP4 = N3.frac (5687460041952675987908157839253041874475475109872135531463306806709322312890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G024082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082E2AtanP4_exact : (q11EdgeS004G024082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G024082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G024082E2AtanP4 = N3.frac (5687460041952675987908157839253041874475475109872135531463306806709322312890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9bf8a6a4855f1485
  have hBridge2 : q11EdgeS004G024082E2AtanP3 = N3.frac (116463213417774876189148162466571056492007323196187831890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9887ac1e610b3f4e
  have hBridge3 : q11EdgeS004G024082E2AtanDown = N3.frac (6988191455) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6988191455 : Int) * (6988191455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (48834819811735017025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanDown) = N3.frac (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082E2AtanDown ^ 2) = (q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanDown) := pow_two q11EdgeS004G024082E2AtanDown
  have hBridge10 : (q11EdgeS004G024082E2AtanDown ^ 2) = N3.frac (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (116463213417774876189148162466571056492007323196187831890625 : Int) * (48834819811735017025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (5687460041952675987908157839253041874475475109872135531463306806709322312890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082E2AtanP3 * (q11EdgeS004G024082E2AtanDown ^ 2)) = N3.frac (5687460041952675987908157839253041874475475109872135531463306806709322312890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5687460041952675987908157839253041874475475109872135531463306806709322312890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (5687460041952675987908157839253041874475475109872135531463306806709322312890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082E2AtanP3 * (q11EdgeS004G024082E2AtanDown ^ 2)) = q11EdgeS004G024082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082E2AtanDown ^ 2) 3 q11EdgeS004G024082E2AtanP3 q11EdgeS004G024082E2AtanP4 q11EdgeS004G024082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cf00fa782d227a52 : q11EdgeS004G024082E2AtanP5 = N3.frac (277746086335201812418603733992290592921885706189998553079501074252592514669665170552358861337890625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G024082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082E2AtanP5_exact : (q11EdgeS004G024082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G024082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G024082E2AtanP5 = N3.frac (277746086335201812418603733992290592921885706189998553079501074252592514669665170552358861337890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_cf00fa782d227a52
  have hBridge2 : q11EdgeS004G024082E2AtanP4 = N3.frac (5687460041952675987908157839253041874475475109872135531463306806709322312890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9bf8a6a4855f1485
  have hBridge3 : q11EdgeS004G024082E2AtanDown = N3.frac (6988191455) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6988191455 : Int) * (6988191455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (48834819811735017025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanDown) = N3.frac (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082E2AtanDown ^ 2) = (q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanDown) := pow_two q11EdgeS004G024082E2AtanDown
  have hBridge10 : (q11EdgeS004G024082E2AtanDown ^ 2) = N3.frac (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5687460041952675987908157839253041874475475109872135531463306806709322312890625 : Int) * (48834819811735017025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (277746086335201812418603733992290592921885706189998553079501074252592514669665170552358861337890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082E2AtanP4 * (q11EdgeS004G024082E2AtanDown ^ 2)) = N3.frac (277746086335201812418603733992290592921885706189998553079501074252592514669665170552358861337890625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (277746086335201812418603733992290592921885706189998553079501074252592514669665170552358861337890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (277746086335201812418603733992290592921885706189998553079501074252592514669665170552358861337890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082E2AtanP4 * (q11EdgeS004G024082E2AtanDown ^ 2)) = q11EdgeS004G024082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082E2AtanDown ^ 2) 4 q11EdgeS004G024082E2AtanP4 q11EdgeS004G024082E2AtanP5 q11EdgeS004G024082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d910c46dfed92cf5 : q11EdgeS004G024082E2AtanP6 = N3.frac (13563680079594177957866628642663816939703545264669997159141950940145086421581917440296794485850535475694135761962890625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G024082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082E2AtanP6_exact : (q11EdgeS004G024082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G024082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G024082E2AtanP6 = N3.frac (13563680079594177957866628642663816939703545264669997159141950940145086421581917440296794485850535475694135761962890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d910c46dfed92cf5
  have hBridge2 : q11EdgeS004G024082E2AtanP5 = N3.frac (277746086335201812418603733992290592921885706189998553079501074252592514669665170552358861337890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_cf00fa782d227a52
  have hBridge3 : q11EdgeS004G024082E2AtanDown = N3.frac (6988191455) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6988191455 : Int) * (6988191455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (48834819811735017025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanDown) = N3.frac (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082E2AtanDown ^ 2) = (q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanDown) := pow_two q11EdgeS004G024082E2AtanDown
  have hBridge10 : (q11EdgeS004G024082E2AtanDown ^ 2) = N3.frac (48834819811735017025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (277746086335201812418603733992290592921885706189998553079501074252592514669665170552358861337890625 : Int) * (48834819811735017025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (13563680079594177957866628642663816939703545264669997159141950940145086421581917440296794485850535475694135761962890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082E2AtanP5 * (q11EdgeS004G024082E2AtanDown ^ 2)) = N3.frac (13563680079594177957866628642663816939703545264669997159141950940145086421581917440296794485850535475694135761962890625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13563680079594177957866628642663816939703545264669997159141950940145086421581917440296794485850535475694135761962890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (13563680079594177957866628642663816939703545264669997159141950940145086421581917440296794485850535475694135761962890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082E2AtanP5 * (q11EdgeS004G024082E2AtanDown ^ 2)) = q11EdgeS004G024082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082E2AtanDown ^ 2) 5 q11EdgeS004G024082E2AtanP5 q11EdgeS004G024082E2AtanP6 q11EdgeS004G024082E2AtanP5_exact hBridge19
def q11EdgeS004G024082E2AtanSeries : QI := ⟨((1673122831997964954048180065686785938189406198882546028904242912001377241223908455121384308233241150233480345391572288023542066001787480019368090298435 : Rat) / (1287 * 2 ^ 494)), ((1673122832057833206109728161507206244943562115381630424228528597910493998283412583229714988041296840740353534073883717826054182251437937372273294940093 : Rat) / (1287 * 2 ^ 494))⟩
def q11EdgeS004G024082E2AtanShifted : QI := ⟨((1673122831997964954048180065686785938189406198882546028904242912001377241223908455121384308233241150233480345391572288023542066001787480019368090298435 : Rat) / (1287 * 2 ^ 494)), ((1673122832057833206109728161507206244943562115381630424228528597910493998283412583229714988041296840740353534073883717826054182251437937372273294940093 : Rat) / (1287 * 2 ^ 494))⟩
def q11EdgeS004G024082E2AtanPositive : QI := ⟨((1673122831997964954048180065686785938189406198882546028904242912001377241223908455121384308233241150233480345391572288023542066001787480019368090298435 : Rat) / (1287 * 2 ^ 494)), ((1673122832057833206109728161507206244943562115381630424228528597910493998283412583229714988041296840740353534073883717826054182251437937372273294940093 : Rat) / (1287 * 2 ^ 494))⟩
def q11EdgeS004G024082E2AtanValue : QI := ⟨((13973372989 : Rat) / 549755813888), ((6986686495 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_637a9fe641c459f4 : q11EdgeS004G024082E2AtanSeries.lo = N3.frac (1673122831997964954048180065686785938189406198882546028904242912001377241223908455121384308233241150233480345391572288023542066001787480019368090298435) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G024082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2dede5a910356947 : q11EdgeS004G024082E2AtanSeries.hi = N3.frac (1673122832057833206109728161507206244943562115381630424228528597910493998283412583229714988041296840740353534073883717826054182251437937372273294940093) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G024082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082E2AtanSeries_exact : atser q11EdgeS004G024082E2AtanRatio = q11EdgeS004G024082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G024082E2AtanRatio q11EdgeS004G024082E2AtanDown q11EdgeS004G024082E2AtanUp q11EdgeS004G024082E2AtanH0 q11EdgeS004G024082E2AtanP6 q11EdgeS004G024082E2AtanSeries
    q11EdgeS004G024082E2AtanDown_exact q11EdgeS004G024082E2AtanUp_exact q11EdgeS004G024082E2AtanH0_exact q11EdgeS004G024082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082E2AtanDown = N3.frac (6988191455) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G024082E2AtanUp = N3.frac (27952765821) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G024082E2AtanH0 = N3.frac (243747409165092321698075373531441876319705566563098487018600252580891325185820760519637770390538013037570103061116599) (((99 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8a4bc12be6c67c57
  have hBridge7 : q11EdgeS004G024082E2AtanP6 = N3.frac (13563680079594177957866628642663816939703545264669997159141950940145086421581917440296794485850535475694135761962890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d910c46dfed92cf5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (6988191455 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6988191455 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G024082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (6988191455 : Int) * (243747409165092321698075373531441876319705566563098487018600252580891325185820760519637770390538013037570103061116599 : Int) * (((99 * 2 ^ 418 : Nat) : Int) : Int) = (1703353561905886846776601415258355293926533288372178565306810711146626454947178925824934026738409755561825988175164359890461545 : Int) * 274877906944 * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanH0) = N3.frac (1703353561905886846776601415258355293926533288372178565306810711146626454947178925824934026738409755561825988175164359890461545) (((99 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6988191455 : Int) * (13563680079594177957866628642663816939703545264669997159141950940145086421581917440296794485850535475694135761962890625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (94785593230573754272912924310321533975720565251772587542390056691951109391535283038797531889911830418420119725358986292724609375 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanP6) = N3.frac (94785593230573754272912924310321533975720565251772587542390056691951109391535283038797531889911830418420119725358986292724609375) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (94785593230573754272912924310321533975720565251772587542390056691951109391535283038797531889911830418420119725358986292724609375 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (94785593230573754272912924310321533975720565251772587542390056691951109391535283038797531889911830418420119725358986292724609375 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanP6) / (13 : Rat)) = N3.frac (94785593230573754272912924310321533975720565251772587542390056691951109391535283038797531889911830418420119725358986292724609375) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((1703353561905886846776601415258355293926533288372178565306810711146626454947178925824934026738409755561825988175164359890461545 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (94785593230573754272912924310321533975720565251772587542390056691951109391535283038797531889911830418420119725358986292724609375 : Int) * ((99 * 2 ^ 418 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (1673122831997964954048180065686785938189406198882546028904242912001377241223908455121384308233241150233480345391572288023542066001787480019368090298435 : Int) * ((99 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanH0) - ((q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanP6) / (13 : Rat))) = N3.frac (1673122831997964954048180065686785938189406198882546028904242912001377241223908455121384308233241150233480345391572288023542066001787480019368090298435) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((1703353561905886846776601415258355293926533288372178565306810711146626454947178925824934026738409755561825988175164359890461545 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (94785593230573754272912924310321533975720565251772587542390056691951109391535283038797531889911830418420119725358986292724609375 : Int) * ((99 * 2 ^ 418 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (1673122831997964954066947613146439541535442957895989692631435583921228213557301686346390627892765136275162256705774830446389249707408559305327562954685 : Int) * ((99 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanH0) + ((q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanP6) / (13 : Rat))) = N3.frac (1673122831997964954066947613146439541535442957895989692631435583921228213557301686346390627892765136275162256705774830446389249707408559305327562954685) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((27952765821 : Int) * 274877906944 - (6988191455 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G024082E2AtanUp - q11EdgeS004G024082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((1673122831997964954066947613146439541535442957895989692631435583921228213557301686346390627892765136275162256705774830446389249707408559305327562954685 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 494 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (1673122832057833206109728161507206244943562115381630424228528597910493998283412583229714988041296840740353534073883717826054182251437937372273294940093 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanH0) + ((q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G024082E2AtanUp - q11EdgeS004G024082E2AtanDown)) = N3.frac (1673122832057833206109728161507206244943562115381630424228528597910493998283412583229714988041296840740353534073883717826054182251437937372273294940093) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G024082E2AtanSeries.lo = N3.frac (1673122831997964954048180065686785938189406198882546028904242912001377241223908455121384308233241150233480345391572288023542066001787480019368090298435) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_637a9fe641c459f4
  have hBridge52 : q11EdgeS004G024082E2AtanSeries.hi = N3.frac (1673122832057833206109728161507206244943562115381630424228528597910493998283412583229714988041296840740353534073883717826054182251437937372273294940093) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2dede5a910356947
  have hInt53 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (1673122831997964954048180065686785938189406198882546028904242912001377241223908455121384308233241150233480345391572288023542066001787480019368090298435 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (1673122831997964954048180065686785938189406198882546028904242912001377241223908455121384308233241150233480345391572288023542066001787480019368090298435 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanH0) - ((q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanP6) / (13 : Rat))) = q11EdgeS004G024082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (1673122832057833206109728161507206244943562115381630424228528597910493998283412583229714988041296840740353534073883717826054182251437937372273294940093 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (1673122832057833206109728161507206244943562115381630424228528597910493998283412583229714988041296840740353534073883717826054182251437937372273294940093 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanH0) + ((q11EdgeS004G024082E2AtanDown * q11EdgeS004G024082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G024082E2AtanUp - q11EdgeS004G024082E2AtanDown)) = q11EdgeS004G024082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9bf5ab0d15d50cb1 : q11EdgeS004G024082E2AtanShifted.lo = N3.frac (1673122831997964954048180065686785938189406198882546028904242912001377241223908455121384308233241150233480345391572288023542066001787480019368090298435) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G024082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f47461db8d327995 : q11EdgeS004G024082E2AtanShifted.hi = N3.frac (1673122832057833206109728161507206244943562115381630424228528597910493998283412583229714988041296840740353534073883717826054182251437937372273294940093) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G024082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082E2AtanShifted_exact : atanS q11EdgeS004G024082E2AtanReduced = q11EdgeS004G024082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G024082E2AtanReduced q11EdgeS004G024082E2AtanRatio q11EdgeS004G024082E2AtanIndex q11EdgeS004G024082E2AtanSeries q11EdgeS004G024082E2AtanShifted
    q11EdgeS004G024082E2AtanIndex_exact q11EdgeS004G024082E2AtanRatio_exact q11EdgeS004G024082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082E2AtanSeries.lo = N3.frac (1673122831997964954048180065686785938189406198882546028904242912001377241223908455121384308233241150233480345391572288023542066001787480019368090298435) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_637a9fe641c459f4
  have hBridge5 : q11EdgeS004G024082E2AtanSeries.hi = N3.frac (1673122832057833206109728161507206244943562115381630424228528597910493998283412583229714988041296840740353534073883717826054182251437937372273294940093) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2dede5a910356947
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt8 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt9 : ((0 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) + (1673122831997964954048180065686785938189406198882546028904242912001377241223908455121384308233241150233480345391572288023542066001787480019368090298435 : Int) * 1) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (1673122831997964954048180065686785938189406198882546028904242912001377241223908455121384308233241150233480345391572288023542066001787480019368090298435 : Int) * 1 * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G024082E2AtanSeries.lo) = N3.frac (1673122831997964954048180065686785938189406198882546028904242912001377241223908455121384308233241150233480345391572288023542066001787480019368090298435) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt13 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt14 : ((0 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) + (1673122832057833206109728161507206244943562115381630424228528597910493998283412583229714988041296840740353534073883717826054182251437937372273294940093 : Int) * 1) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (1673122832057833206109728161507206244943562115381630424228528597910493998283412583229714988041296840740353534073883717826054182251437937372273294940093 : Int) * 1 * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G024082E2AtanSeries.hi) = N3.frac (1673122832057833206109728161507206244943562115381630424228528597910493998283412583229714988041296840740353534073883717826054182251437937372273294940093) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G024082E2AtanShifted.lo = N3.frac (1673122831997964954048180065686785938189406198882546028904242912001377241223908455121384308233241150233480345391572288023542066001787480019368090298435) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9bf5ab0d15d50cb1
  have hBridge17 : q11EdgeS004G024082E2AtanShifted.hi = N3.frac (1673122832057833206109728161507206244943562115381630424228528597910493998283412583229714988041296840740353534073883717826054182251437937372273294940093) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f47461db8d327995
  have hInt18 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt19 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt20 : (1673122831997964954048180065686785938189406198882546028904242912001377241223908455121384308233241150233480345391572288023542066001787480019368090298435 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (1673122831997964954048180065686785938189406198882546028904242912001377241223908455121384308233241150233480345391572288023542066001787480019368090298435 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G024082E2AtanSeries.lo) = q11EdgeS004G024082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt23 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt24 : (1673122832057833206109728161507206244943562115381630424228528597910493998283412583229714988041296840740353534073883717826054182251437937372273294940093 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (1673122832057833206109728161507206244943562115381630424228528597910493998283412583229714988041296840740353534073883717826054182251437937372273294940093 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G024082E2AtanSeries.hi) = q11EdgeS004G024082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G024082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3d6dc3a36e211857 : q11EdgeS004G024082E2AtanPositive.lo = N3.frac (1673122831997964954048180065686785938189406198882546028904242912001377241223908455121384308233241150233480345391572288023542066001787480019368090298435) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G024082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5e57278cfa771a76 : q11EdgeS004G024082E2AtanPositive.hi = N3.frac (1673122832057833206109728161507206244943562115381630424228528597910493998283412583229714988041296840740353534073883717826054182251437937372273294940093) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G024082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082E2AtanPositive_exact : atanP q11EdgeS004G024082E2AtanMagnitude = q11EdgeS004G024082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G024082E2AtanMagnitude q11EdgeS004G024082E2AtanReduced q11EdgeS004G024082E2AtanShifted q11EdgeS004G024082E2AtanPositive
    q11EdgeS004G024082E2AtanReduced_exact q11EdgeS004G024082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082E2AtanMagnitude = N3.frac (122672229925324875449) (4825266453950000000000) := rfl
  have hInt5 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (122672229925324875449 : Int) * 1 ≤ (1 : Int) * 4825266453950000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4702594224024675124551 rfl
  have hBridge8 : q11EdgeS004G024082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082E2AtanShifted.lo = N3.frac (1673122831997964954048180065686785938189406198882546028904242912001377241223908455121384308233241150233480345391572288023542066001787480019368090298435) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9bf5ab0d15d50cb1
  have hBridge10 : q11EdgeS004G024082E2AtanShifted.hi = N3.frac (1673122832057833206109728161507206244943562115381630424228528597910493998283412583229714988041296840740353534073883717826054182251437937372273294940093) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f47461db8d327995
  have hBridge11 : q11EdgeS004G024082E2AtanPositive.lo = N3.frac (1673122831997964954048180065686785938189406198882546028904242912001377241223908455121384308233241150233480345391572288023542066001787480019368090298435) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3d6dc3a36e211857
  have hBridge12 : q11EdgeS004G024082E2AtanPositive.hi = N3.frac (1673122832057833206109728161507206244943562115381630424228528597910493998283412583229714988041296840740353534073883717826054182251437937372273294940093) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5e57278cfa771a76
  have hInt13 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt14 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt15 : (1673122831997964954048180065686785938189406198882546028904242912001377241223908455121384308233241150233480345391572288023542066001787480019368090298435 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (1673122831997964954048180065686785938189406198882546028904242912001377241223908455121384308233241150233480345391572288023542066001787480019368090298435 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G024082E2AtanShifted.lo = q11EdgeS004G024082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt18 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt19 : (1673122832057833206109728161507206244943562115381630424228528597910493998283412583229714988041296840740353534073883717826054182251437937372273294940093 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (1673122832057833206109728161507206244943562115381630424228528597910493998283412583229714988041296840740353534073883717826054182251437937372273294940093 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G024082E2AtanShifted.hi = q11EdgeS004G024082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G024082E2AtanValue_exact : atanI q11EdgeS004G024082E2AtanArgument = q11EdgeS004G024082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G024082E2AtanArgument q11EdgeS004G024082E2AtanMagnitude q11EdgeS004G024082E2AtanPositive q11EdgeS004G024082E2AtanValue
    q11EdgeS004G024082E2AtanMagnitude_exact q11EdgeS004G024082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082E2AtanArgument = N3.frac (122672229925324875449) (4825266453950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4825266453950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4825266453949999999999 rfl
  have hInt7 : (0 : Int) * 4825266453950000000000 ≤ (122672229925324875449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122672229925324875449 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G024082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082E2AtanPositive.lo = N3.frac (1673122831997964954048180065686785938189406198882546028904242912001377241223908455121384308233241150233480345391572288023542066001787480019368090298435) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3d6dc3a36e211857
  have hBridge10 : q11EdgeS004G024082E2AtanPositive.hi = N3.frac (1673122832057833206109728161507206244943562115381630424228528597910493998283412583229714988041296840740353534073883717826054182251437937372273294940093) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5e57278cfa771a76
  have hInt11 : 0 < ((1287 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (27946745978 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) ≤ (1673122831997964954048180065686785938189406198882546028904242912001377241223908455121384308233241150233480345391572288023542066001787480019368090298435 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12641503230174102359412468725070711793280648600630838638927234910805677276107380465165173717230555741998843182913779346592147518575471500407339730599936 rfl
  have hInt13 : (1673122831997964954048180065686785938189406198882546028904242912001377241223908455121384308233241150233480345391572288023542066001787480019368090298435 : Int) * 1099511627776 < ((27946745978 : Int)+1) * ((1287 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 53184336025487375557884017834571789908325887544016417362088327444502513285967871911940585795635673168207268730713873956358830749776942575524438628892671 rfl
  have hBridge14 : (rdn q11EdgeS004G024082E2AtanPositive.lo) = N3.frac (27946745978) 1099511627776 := root129_rdn_cert (27946745978 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((1287 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt16 : ((27946745980 : Int)-1) * ((1287 * 2 ^ 494 : Nat) : Int) < (1673122832057833206109728161507206244943562115381630424228528597910493998283412583229714988041296840740353534073883717826054182251437937372273294940093 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12641503250809239016139535825175428894483531172589620536301304508431209901814429509895381711236137035892551989616181195256884005338727062647339730599935 rfl
  have hInt17 : (1673122832057833206109728161507206244943562115381630424228528597910493998283412583229714988041296840740353534073883717826054182251437937372273294940093 : Int) * 1099511627776 ≤ (27946745980 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 53184336004852238901156950734467072807123004972057635464714257846876980660260822867210377801630091874313559924011472107694094263013687013284438628892672 rfl
  have hBridge18 : (rup q11EdgeS004G024082E2AtanPositive.hi) = N3.frac (27946745980) 1099511627776 := root129_rup_cert (27946745980 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G024082E2AtanValue.lo = N3.frac (13973372989) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G024082E2AtanValue.hi = N3.frac (6986686495) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (27946745978 : Int) * 549755813888 = (13973372989 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G024082E2AtanPositive.lo) = q11EdgeS004G024082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (27946745980 : Int) * 274877906944 = (6986686495 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G024082E2AtanPositive.hi) = q11EdgeS004G024082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G024082E2 : EV := ⟨⟨((-4557214449 : Rat) / 1099511627776), ((-4557214417 : Rat) / 1099511627776)⟩, ⟨((-436997448195 : Rat) / 2199023255552), ((-436997445283 : Rat) / 2199023255552)⟩, ⟨((13973372989 : Rat) / 549755813888), ((6986686495 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G024082E2AtU_exact : edge q11EdgeS004G024082E2U q11EdgeS004G024082Y = q11EdgeS004G024082E2 := by
  refine q11Edge082_exact q11EdgeS004G024082E2U q11EdgeS004G024082Y q11EdgeS004G024082E2LogArgument q11EdgeS004G024082E2AtanArgument q11EdgeS004G024082E2LogValue q11EdgeS004G024082E2AtanValue q11EdgeS004G024082E2
    q11EdgeS004G024082E2LogArgument_exact q11EdgeS004G024082E2AtanArgument_exact q11EdgeS004G024082E2LogValue_exact q11EdgeS004G024082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082E2U = N3.frac (122672229925324875449) (5887976825446319005000) := rfl
  have hBridge5 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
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
  have hInt17 : 0 < (5887976825446319005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5887976825446319004999 rfl
  have hInt18 : (0 : Int) * 5887976825446319005000 ≤ (122672229925324875449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122672229925324875449 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G024082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1177595365089263801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1177595365089263800 rfl
  have hInt22 : (0 : Int) * 1177595365089263801 ≤ (965053290790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 965053290790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G024082E2LogValue.lo = N3.frac (-436997448195) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G024082E2LogValue.hi = N3.frac (-436997445283) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-436997448195 : Int) * (2199023255552 : Int) = (-436997448195 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082E2LogValue.lo) = N3.frac (-436997448195) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-436997445283 : Int) * (2199023255552 : Int) = (-436997445283 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082E2LogValue.hi) = N3.frac (-436997445283) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G024082E2AtanValue.lo = N3.frac (13973372989) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G024082E2AtanValue.hi = N3.frac (6986686495) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-436997448195 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2636020703747 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2636020703747) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12947797967307694453789829365760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (122672229925324875449 : Int) * (-2636020703747 : Int) * (12947797967307694453789829365760000 : Int) = (-323366537857968671438678102607403 : Int) * 5887976825446319005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082E2LogValue.lo) - (1 : Rat))) = N3.frac (-323366537857968671438678102607403) (12947797967307694453789829365760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5057733580979568146011652096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (965053290790000000 : Int) * (13973372989 : Int) * (5057733580979568146011652096 : Int) = (105351949894301159932109375 : Int) * 1177595365089263801 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G024082Y * q11EdgeS004G024082E2AtanValue.lo) = N3.frac (105351949894301159932109375) (5057733580979568146011652096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12947797967307694453789829365760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5057733580979568146011652096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12947797967307694453789829365760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-323366537857968671438678102607403 : Int) * 5057733580979568146011652096 + (105351949894301159932109375 : Int) * 12947797967307694453789829365760000) * (12947797967307694453789829365760000 : Int) = (-53665546128557702012478102607403 : Int) * 12947797967307694453789829365760000 * 5057733580979568146011652096 := rfl
  have hBridge57 : ((q11EdgeS004G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082E2AtanValue.lo)) = N3.frac (-53665546128557702012478102607403) (12947797967307694453789829365760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-436997445283 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2636020700835 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2636020700835) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2589559593461538890757965873152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (122672229925324875449 : Int) * (-2636020700835 : Int) * (2589559593461538890757965873152000 : Int) = (-64673307500149427579226413059983 : Int) * 5887976825446319005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082E2LogValue.hi) - (1 : Rat))) = N3.frac (-64673307500149427579226413059983) (2589559593461538890757965873152000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2528866790489784073005826048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (965053290790000000 : Int) * (6986686495 : Int) * (2528866790489784073005826048 : Int) = (52675974950920319383203125 : Int) * 1177595365089263801 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G024082Y * q11EdgeS004G024082E2AtanValue.hi) = N3.frac (52675974950920319383203125) (2528866790489784073005826048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2589559593461538890757965873152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2528866790489784073005826048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2589559593461538890757965873152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-64673307500149427579226413059983 : Int) * 2528866790489784073005826048 + (52675974950920319383203125 : Int) * 2589559593461538890757965873152000) * (2589559593461538890757965873152000 : Int) = (-10733109150407020530826413059983 : Int) * 2589559593461538890757965873152000 * 2528866790489784073005826048 := rfl
  have hBridge77 : ((q11EdgeS004G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082E2AtanValue.hi)) = N3.frac (-10733109150407020530826413059983) (2589559593461538890757965873152000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12947797967307694453789829365760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-4557214449 : Int) * 12947797967307694453789829365760000 ≤ (-53665546128557702012478102607403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48960894806423533464355468214272 rfl
  have hInt80 : (-53665546128557702012478102607403 : Int) * 1099511627776 < ((-4557214449 : Int)+1) * 12947797967307694453789829365760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12898837072501270920325473897545727 rfl
  have hBridge81 : (rdn ((q11EdgeS004G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082E2AtanValue.lo))) = N3.frac (-4557214449) 1099511627776 := root129_rdn_cert (-4557214449 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2589559593461538890757965873152000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-4557214417 : Int)-1) * 2589559593461538890757965873152000 < (-10733109150407020530826413059983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2531640004642728015403000048648191 rfl
  have hInt84 : (-10733109150407020530826413059983 : Int) * 1099511627776 ≤ (-4557214417 : Int) * 2589559593461538890757965873152000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57919588818810875354965824503808 rfl
  have hBridge85 : (rup ((q11EdgeS004G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082E2AtanValue.hi))) = N3.frac (-4557214417) 1099511627776 := root129_rup_cert (-4557214417 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G024082E2.g.lo = N3.frac (-4557214449) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-4557214449 : Int) * 1099511627776 = (-4557214449 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082E2AtanValue.lo))) = q11EdgeS004G024082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G024082E2.g.hi = N3.frac (-4557214417) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-4557214417 : Int) * 1099511627776 = (-4557214417 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082E2AtanValue.hi))) = q11EdgeS004G024082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G024082E2.l.lo = N3.frac (-436997448195) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-436997448195 : Int) * 2199023255552 = (-436997448195 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082E2LogValue.lo) = q11EdgeS004G024082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G024082E2.l.hi = N3.frac (-436997445283) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-436997445283 : Int) * 2199023255552 = (-436997445283 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082E2LogValue.hi) = q11EdgeS004G024082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G024082E2.a.lo = N3.frac (13973372989) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (13973372989 : Int) * 549755813888 = (13973372989 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G024082E2AtanValue.lo = q11EdgeS004G024082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G024082E2.a.hi = N3.frac (6986686495) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (6986686495 : Int) * 274877906944 = (6986686495 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G024082E2AtanValue.hi = q11EdgeS004G024082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G024082E2_exact : edge (q11EdgeS004G024082X - 2) q11EdgeS004G024082Y = q11EdgeS004G024082E2 := by
  rw [q11EdgeS004G024082E2U_exact]
  exact q11EdgeS004G024082E2AtU_exact

end Li2Lean.P0.Q11Data
end
