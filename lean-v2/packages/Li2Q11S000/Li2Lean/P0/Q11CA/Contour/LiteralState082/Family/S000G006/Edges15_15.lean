/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G006.Coordinates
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
def q11EdgeS000G006082E2U : Rat := ((2031732783885760149809 : Rat) / 5000124275004297205000)
def q11EdgeS000G006082E2LogArgument : Rat := ((4131196657866355821970944019883662122736481 : Rat) / 25001242765487248743070321215970812025000000)
def q11EdgeS000G006082E2AtanArgument : Rat := ((2031732783885760149809 : Rat) / 57083734550000000000)
theorem q11EdgeS000G006082E2U_exact : q11EdgeS000G006082X - 2 = q11EdgeS000G006082E2U := by
  have hBridge1 : q11EdgeS000G006082X = N3.frac (12031981333894354559809) (5000124275004297205000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031981333894354559809 : Int) * 1 - (2 : Int) * 5000124275004297205000) * (5000124275004297205000 : Int) = (2031732783885760149809 : Int) * 5000124275004297205000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G006082X - (2 : Rat)) = N3.frac (2031732783885760149809) (5000124275004297205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G006082E2U = N3.frac (2031732783885760149809) (5000124275004297205000) := rfl
  have hInt9 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2031732783885760149809 : Int) * 5000124275004297205000 = (2031732783885760149809 : Int) * 5000124275004297205000 := rfl
  have hBridge12 : (q11EdgeS000G006082X - (2 : Rat)) = q11EdgeS000G006082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G006082E2LogArgument_exact : q11EdgeS000G006082E2U ^ 2 + q11EdgeS000G006082Y ^ 2 = q11EdgeS000G006082E2LogArgument := by
  have hBridge1 : q11EdgeS000G006082E2U = N3.frac (2031732783885760149809) (5000124275004297205000) := rfl
  have hInt2 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2031732783885760149809 : Int) * (2031732783885760149809 : Int) * (25001242765487248743070321215970812025000000 : Int) = (4127938105116180958268444019883662122736481 : Int) * 5000124275004297205000 * 5000124275004297205000 := rfl
  have hBridge6 : (q11EdgeS000G006082E2U * q11EdgeS000G006082E2U) = N3.frac (4127938105116180958268444019883662122736481) (25001242765487248743070321215970812025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082E2U ^ 2) = (q11EdgeS000G006082E2U * q11EdgeS000G006082E2U) := pow_two q11EdgeS000G006082E2U
  have hBridge8 : (q11EdgeS000G006082E2U ^ 2) = N3.frac (4127938105116180958268444019883662122736481) (25001242765487248743070321215970812025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
  have hInt10 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000049710619489949722812848638832481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11416746910000000 : Int) * (11416746910000000 : Int) * (1000049710619489949722812848638832481 : Int) = (130342110006994548100000000000000 : Int) * 1000024855000859441 * 1000024855000859441 := rfl
  have hBridge14 : (q11EdgeS000G006082Y * q11EdgeS000G006082Y) = N3.frac (130342110006994548100000000000000) (1000049710619489949722812848638832481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G006082Y ^ 2) = (q11EdgeS000G006082Y * q11EdgeS000G006082Y) := pow_two q11EdgeS000G006082Y
  have hBridge16 : (q11EdgeS000G006082Y ^ 2) = N3.frac (130342110006994548100000000000000) (1000049710619489949722812848638832481) := hBridge15.trans hBridge14
  have hInt17 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000049710619489949722812848638832481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4127938105116180958268444019883662122736481 : Int) * 1000049710619489949722812848638832481 + (130342110006994548100000000000000 : Int) * 25001242765487248743070321215970812025000000) * (25001242765487248743070321215970812025000000 : Int) = (4131196657866355821970944019883662122736481 : Int) * 25001242765487248743070321215970812025000000 * 1000049710619489949722812848638832481 := rfl
  have hBridge21 : ((q11EdgeS000G006082E2U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = N3.frac (4131196657866355821970944019883662122736481) (25001242765487248743070321215970812025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G006082E2LogArgument = N3.frac (4131196657866355821970944019883662122736481) (25001242765487248743070321215970812025000000) := rfl
  have hInt23 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4131196657866355821970944019883662122736481 : Int) * 25001242765487248743070321215970812025000000 = (4131196657866355821970944019883662122736481 : Int) * 25001242765487248743070321215970812025000000 := rfl
  have hBridge26 : ((q11EdgeS000G006082E2U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = q11EdgeS000G006082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G006082E2AtanArgument_exact : q11EdgeS000G006082E2U / q11EdgeS000G006082Y = q11EdgeS000G006082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G006082E2U = N3.frac (2031732783885760149809) (5000124275004297205000) := rfl
  have hBridge2 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11416746910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2031732783885760149809 : Int) * 1000024855000859441 * (57083734550000000000 : Int) = (2031732783885760149809 : Int) * 5000124275004297205000 * (11416746910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G006082E2U / q11EdgeS000G006082Y) = N3.frac (2031732783885760149809) (57083734550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G006082E2AtanArgument = N3.frac (2031732783885760149809) (57083734550000000000) := rfl
  have hInt10 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2031732783885760149809 : Int) * 57083734550000000000 = (2031732783885760149809 : Int) * 57083734550000000000 := rfl
  have hBridge13 : (q11EdgeS000G006082E2U / q11EdgeS000G006082Y) = q11EdgeS000G006082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G006082E2LogK : Int := -3
def q11EdgeS000G006082E2LogDown : Rat := ((1453463351261 : Rat) / 1099511627776)
def q11EdgeS000G006082E2LogUp : Rat := ((726731675631 : Rat) / 549755813888)
def q11EdgeS000G006082E2LogY : Rat := ((353951723485 : Rat) / 2552974979037)
theorem q11EdgeS000G006082E2LogK_exact : logRed q11EdgeS000G006082E2LogArgument = q11EdgeS000G006082E2LogK := by
  have hBridge1 : q11EdgeS000G006082E2LogArgument = N3.frac (4131196657866355821970944019883662122736481) (25001242765487248743070321215970812025000000) := rfl
  have hInt2 : (25001242765487248743070321215970812025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2085361057298654435990289948962532319378079 : Int) * 4131196657866355821970944019883662122736481 + (344584335713479204120890213504087087326381 : Int) * 25001242765487248743070321215970812025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G006082E2LogArgument.num = (4131196657866355821970944019883662122736481 : Int) ∧ q11EdgeS000G006082E2LogArgument.den = (25001242765487248743070321215970812025000000 : Nat) := N3.canonical hInt2 (-2085361057298654435990289948962532319378079) (344584335713479204120890213504087087326381) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4131196657866355821970944019883662122736481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4131196657866355821970944019883662122736481 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4131196657866355821970944019883662122736481 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25001242765487248743070321215970812025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25001242765487248743070321215970812025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25001242765487248743070321215970812025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3125155345685906092883790151996351503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4131196657866355821970944019883662122736481 : Int) * 8 * (3125155345685906092883790151996351503125000 : Int) = (4131196657866355821970944019883662122736481 : Int) * 25001242765487248743070321215970812025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G006082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4131196657866355821970944019883662122736481) (3125155345685906092883790151996351503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3125155345685906092883790151996351503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125155345685906092883790151996351503124999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (4131196657866355821970944019883662122736481 : Int) * 3 ≤ (4 : Int) * 3125155345685906092883790151996351503125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107031409144556905622328548334419644290557 rfl
  have hBridge43 : (q11EdgeS000G006082E2LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (3125155345685906092883790151996351503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125155345685906092883790151996351503124999 rfl
  have hInt46 : (2 : Int) * 3125155345685906092883790151996351503125000 ≤ (4131196657866355821970944019883662122736481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6143279282227255280145251755658283361959443 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G006082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G006082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G006082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4131196657866355821970944019883662122736481 : Int) - (Nat.log2 25001242765487248743070321215970812025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS000G006082E2LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeS000G006082E2LogDown_exact : rdn (q11EdgeS000G006082E2LogArgument / pow2z q11EdgeS000G006082E2LogK) = q11EdgeS000G006082E2LogDown := by
  have hInt1 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt2 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G006082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G006082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G006082E2LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G006082E2LogArgument = N3.frac (4131196657866355821970944019883662122736481) (25001242765487248743070321215970812025000000) := rfl
  have hInt11 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3125155345685906092883790151996351503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4131196657866355821970944019883662122736481 : Int) * 8 * (3125155345685906092883790151996351503125000 : Int) = (4131196657866355821970944019883662122736481 : Int) * 25001242765487248743070321215970812025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G006082E2LogArgument / pow2z q11EdgeS000G006082E2LogK) = N3.frac (4131196657866355821970944019883662122736481) (3125155345685906092883790151996351503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (3125155345685906092883790151996351503125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1453463351261 : Int) * 3125155345685906092883790151996351503125000 ≤ (4131196657866355821970944019883662122736481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1541836422274745733572625540986509617471256 rfl
  have hInt19 : (4131196657866355821970944019883662122736481 : Int) * 1099511627776 < ((1453463351261 : Int)+1) * 3125155345685906092883790151996351503125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1583318923411160359311164611009841885653743 rfl
  have hBridge20 : (rdn (q11EdgeS000G006082E2LogArgument / pow2z q11EdgeS000G006082E2LogK)) = N3.frac (1453463351261) 1099511627776 := root129_rdn_cert (1453463351261 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G006082E2LogDown = N3.frac (1453463351261) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1453463351261 : Int) * 1099511627776 = (1453463351261 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G006082E2LogArgument / pow2z q11EdgeS000G006082E2LogK)) = q11EdgeS000G006082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G006082E2LogUp_exact : rup (q11EdgeS000G006082E2LogArgument / pow2z q11EdgeS000G006082E2LogK) = q11EdgeS000G006082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := rfl
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS000G006082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G006082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G006082E2LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G006082E2LogArgument = N3.frac (4131196657866355821970944019883662122736481) (25001242765487248743070321215970812025000000) := rfl
  have hInt18 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3125155345685906092883790151996351503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4131196657866355821970944019883662122736481 : Int) * 8 * (3125155345685906092883790151996351503125000 : Int) = (4131196657866355821970944019883662122736481 : Int) * 25001242765487248743070321215970812025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G006082E2LogArgument / pow2z q11EdgeS000G006082E2LogK) = N3.frac (4131196657866355821970944019883662122736481) (3125155345685906092883790151996351503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (3125155345685906092883790151996351503125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1453463351262 : Int)-1) * 3125155345685906092883790151996351503125000 < (4131196657866355821970944019883662122736481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1541836422274745733572625540986509617471255 rfl
  have hInt26 : (4131196657866355821970944019883662122736481 : Int) * 1099511627776 ≤ (1453463351262 : Int) * 3125155345685906092883790151996351503125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1583318923411160359311164611009841885653744 rfl
  have hBridge27 : (rup (q11EdgeS000G006082E2LogArgument / pow2z q11EdgeS000G006082E2LogK)) = N3.frac (1453463351262) 1099511627776 := root129_rup_cert (1453463351262 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G006082E2LogUp = N3.frac (726731675631) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1453463351262 : Int) * 549755813888 = (726731675631 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G006082E2LogArgument / pow2z q11EdgeS000G006082E2LogK)) = q11EdgeS000G006082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G006082E2LogY_exact : logCoordinate q11EdgeS000G006082E2LogDown = q11EdgeS000G006082E2LogY := by
  have hBridge1 : q11EdgeS000G006082E2LogDown = N3.frac (1453463351261) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1453463351261 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (353951723485 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G006082E2LogDown - (1 : Rat)) = N3.frac (353951723485) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1453463351261 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2552974979037 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G006082E2LogDown + (1 : Rat)) = N3.frac (2552974979037) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (353951723485 : Int) * 1099511627776 * (2552974979037 : Int) = (353951723485 : Int) * 1099511627776 * (2552974979037 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G006082E2LogDown - (1 : Rat)) / (q11EdgeS000G006082E2LogDown + (1 : Rat))) = N3.frac (353951723485) (2552974979037) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G006082E2LogDown = ((q11EdgeS000G006082E2LogDown - (1 : Rat)) / (q11EdgeS000G006082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G006082E2LogDown = N3.frac (353951723485) (2552974979037) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G006082E2LogY = N3.frac (353951723485) (2552974979037) := rfl
  have hInt23 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (353951723485 : Int) * 2552974979037 = (353951723485 : Int) * 2552974979037 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G006082E2LogDown = q11EdgeS000G006082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G006082E2LogH0 : Rat := ((1607605012556747171290748957899548553428571931973089374425217290859481437786904672953956365310066907067325775670093989532644 : Rat) / 1597251301175444495032909193699960954712095776765918780291312617148419836221063256303970255818631186319958684460990424860819)
def q11EdgeS000G006082E2LogH1 : Rat := ((82643364934359922998360633965814123150014235813218459008476239657479673461453584861386174715354697 : Rat) / 245064347500356700373401375022423009010964178752362551117691461885262498631717549991434565399805051)
def q11EdgeS000G006082E2LogH2 : Rat := ((38124010387278510766658308375037430742794747744359215854810966991002406304 : Rat) / 187999641545381608373039207152334649198796229874716590571802808906766270895)
def q11EdgeS000G006082E2LogH3 : Rat := ((836645041557491837397401449259539263505647663313 : Rat) / 5768911811399335456052477834340326767514432484491)
def q11EdgeS000G006082E2LogH4 : Rat := ((899037408425934488750964 : Rat) / 7966054853275408498213451)
def q11EdgeS000G006082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082E2LogP1 : Rat := ((125281822558001900545225 : Rat) / 6517681243588970589447369)
def q11EdgeS000G006082E2LogP2 : Rat := ((15695535063454673870903283811983172152270300625 : Rat) / 42480168793031470176386427689233315288060821022161)
def q11EdgeS000G006082E2LogP3 : Rat := ((1966365238772625552444482870564818885165180444170180849042762158265625 : Rat) / 276872199366834732331203195987983756092772629451855342478473227662692144409)
def q11EdgeS000G006082E2LogP4 : Rat := ((246349820928135113335191581434526532157668761186165413191574543882331178948409452427875390625 : Rat) / 1804564740684444793658682852437842157262554407176487876412091673882387489924465595391472708853109921)
def q11EdgeS000G006082E2LogP5 : Rat := ((30863154552714166337684535854473564128704694205915680966214798499308100591415185172883046001322343381980547353515625 : Rat) / 11761577763201000372515058608154257939243614356185401927599665635365636975809647614601962792846284190174241221940020401247849)
def q11EdgeS000G006082E2LogP6 : Rat := ((3866592252253324701231704327420368913756389934914372597711068516718255106987304284112229156230390070614593816674261462210784360508056640625 : Rat) / 76658214782228279154800971222547575636657761652640715155805233202106707064394478251761582361603670318901723392617031217238592881009353947398909959281)
theorem q11EdgeS000G006082E2LogH6_exact : hsum (q11EdgeS000G006082E2LogY ^ 2) 6 0 = q11EdgeS000G006082E2LogH6 := by
  have hBridge1 : q11EdgeS000G006082E2LogY = N3.frac (353951723485) (2552974979037) := rfl
  have hInt2 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353951723485 : Int) * (353951723485 : Int) * (6517681243588970589447369 : Int) = (125281822558001900545225 : Int) * 2552974979037 * 2552974979037 := rfl
  have hBridge6 : (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogY) = N3.frac (125281822558001900545225) (6517681243588970589447369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082E2LogY ^ 2) = (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogY) := pow_two q11EdgeS000G006082E2LogY
  have hBridge8 : (q11EdgeS000G006082E2LogY ^ 2) = N3.frac (125281822558001900545225) (6517681243588970589447369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G006082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G006082E2LogH5_exact : hsum (q11EdgeS000G006082E2LogY ^ 2) 5 1 = q11EdgeS000G006082E2LogH5 := by
  have hBridge1 : q11EdgeS000G006082E2LogY = N3.frac (353951723485) (2552974979037) := rfl
  have hInt2 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353951723485 : Int) * (353951723485 : Int) * (6517681243588970589447369 : Int) = (125281822558001900545225 : Int) * 2552974979037 * 2552974979037 := rfl
  have hBridge6 : (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogY) = N3.frac (125281822558001900545225) (6517681243588970589447369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082E2LogY ^ 2) = (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogY) := pow_two q11EdgeS000G006082E2LogY
  have hBridge8 : (q11EdgeS000G006082E2LogY ^ 2) = N3.frac (125281822558001900545225) (6517681243588970589447369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125281822558001900545225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6517681243588970589447369 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G006082E2LogY ^ 2) * q11EdgeS000G006082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082E2LogY ^ 2) * q11EdgeS000G006082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082E2LogY ^ 2) * q11EdgeS000G006082E2LogH6)) = q11EdgeS000G006082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082E2LogY ^ 2) 5 0 q11EdgeS000G006082E2LogH6 q11EdgeS000G006082E2LogH5 q11EdgeS000G006082E2LogH6_exact hBridge32
theorem q11EdgeS000G006082E2LogH4_exact : hsum (q11EdgeS000G006082E2LogY ^ 2) 4 2 = q11EdgeS000G006082E2LogH4 := by
  have hBridge1 : q11EdgeS000G006082E2LogY = N3.frac (353951723485) (2552974979037) := rfl
  have hInt2 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353951723485 : Int) * (353951723485 : Int) * (6517681243588970589447369 : Int) = (125281822558001900545225 : Int) * 2552974979037 * 2552974979037 := rfl
  have hBridge6 : (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogY) = N3.frac (125281822558001900545225) (6517681243588970589447369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082E2LogY ^ 2) = (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogY) := pow_two q11EdgeS000G006082E2LogY
  have hBridge8 : (q11EdgeS000G006082E2LogY ^ 2) = N3.frac (125281822558001900545225) (6517681243588970589447369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082E2LogH4 = N3.frac (899037408425934488750964) (7966054853275408498213451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71694493679478676483921059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125281822558001900545225 : Int) * (1 : Int) * (71694493679478676483921059 : Int) = (125281822558001900545225 : Int) * 6517681243588970589447369 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G006082E2LogY ^ 2) * q11EdgeS000G006082E2LogH5) = N3.frac (125281822558001900545225) (71694493679478676483921059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71694493679478676483921059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7966054853275408498213451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71694493679478676483921059 + (125281822558001900545225 : Int) * 9) * (7966054853275408498213451 : Int) = (899037408425934488750964 : Int) * 9 * 71694493679478676483921059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082E2LogY ^ 2) * q11EdgeS000G006082E2LogH5)) = N3.frac (899037408425934488750964) (7966054853275408498213451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7966054853275408498213451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7966054853275408498213451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (899037408425934488750964 : Int) * 7966054853275408498213451 = (899037408425934488750964 : Int) * 7966054853275408498213451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082E2LogY ^ 2) * q11EdgeS000G006082E2LogH5)) = q11EdgeS000G006082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082E2LogY ^ 2) 4 1 q11EdgeS000G006082E2LogH5 q11EdgeS000G006082E2LogH4 q11EdgeS000G006082E2LogH5_exact hBridge32
theorem q11EdgeS000G006082E2LogH3_exact : hsum (q11EdgeS000G006082E2LogY ^ 2) 3 3 = q11EdgeS000G006082E2LogH3 := by
  have hBridge1 : q11EdgeS000G006082E2LogY = N3.frac (353951723485) (2552974979037) := rfl
  have hInt2 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353951723485 : Int) * (353951723485 : Int) * (6517681243588970589447369 : Int) = (125281822558001900545225 : Int) * 2552974979037 * 2552974979037 := rfl
  have hBridge6 : (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogY) = N3.frac (125281822558001900545225) (6517681243588970589447369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082E2LogY ^ 2) = (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogY) := pow_two q11EdgeS000G006082E2LogY
  have hBridge8 : (q11EdgeS000G006082E2LogY ^ 2) = N3.frac (125281822558001900545225) (6517681243588970589447369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082E2LogH3 = N3.frac (836645041557491837397401449259539263505647663313) (5768911811399335456052477834340326767514432484491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082E2LogH4 = N3.frac (899037408425934488750964) (7966054853275408498213451) := rfl
  have hInt19 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7966054853275408498213451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5768911811399335456052477834340326767514432484491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125281822558001900545225 : Int) * (899037408425934488750964 : Int) * (5768911811399335456052477834340326767514432484491 : Int) = (12514782786158200818476044353778296717871594100 : Int) * 6517681243588970589447369 * 7966054853275408498213451 := rfl
  have hBridge23 : ((q11EdgeS000G006082E2LogY ^ 2) * q11EdgeS000G006082E2LogH4) = N3.frac (12514782786158200818476044353778296717871594100) (5768911811399335456052477834340326767514432484491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5768911811399335456052477834340326767514432484491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5768911811399335456052477834340326767514432484491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5768911811399335456052477834340326767514432484491 + (12514782786158200818476044353778296717871594100 : Int) * 7) * (5768911811399335456052477834340326767514432484491 : Int) = (836645041557491837397401449259539263505647663313 : Int) * 7 * 5768911811399335456052477834340326767514432484491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082E2LogY ^ 2) * q11EdgeS000G006082E2LogH4)) = N3.frac (836645041557491837397401449259539263505647663313) (5768911811399335456052477834340326767514432484491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5768911811399335456052477834340326767514432484491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5768911811399335456052477834340326767514432484491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (836645041557491837397401449259539263505647663313 : Int) * 5768911811399335456052477834340326767514432484491 = (836645041557491837397401449259539263505647663313 : Int) * 5768911811399335456052477834340326767514432484491 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082E2LogY ^ 2) * q11EdgeS000G006082E2LogH4)) = q11EdgeS000G006082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082E2LogY ^ 2) 3 2 q11EdgeS000G006082E2LogH4 q11EdgeS000G006082E2LogH3 q11EdgeS000G006082E2LogH4_exact hBridge32
theorem q11EdgeS000G006082E2LogH2_exact : hsum (q11EdgeS000G006082E2LogY ^ 2) 2 4 = q11EdgeS000G006082E2LogH2 := by
  have hBridge1 : q11EdgeS000G006082E2LogY = N3.frac (353951723485) (2552974979037) := rfl
  have hInt2 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353951723485 : Int) * (353951723485 : Int) * (6517681243588970589447369 : Int) = (125281822558001900545225 : Int) * 2552974979037 * 2552974979037 := rfl
  have hBridge6 : (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogY) = N3.frac (125281822558001900545225) (6517681243588970589447369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082E2LogY ^ 2) = (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogY) := pow_two q11EdgeS000G006082E2LogY
  have hBridge8 : (q11EdgeS000G006082E2LogY ^ 2) = N3.frac (125281822558001900545225) (6517681243588970589447369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082E2LogH2 = N3.frac (38124010387278510766658308375037430742794747744359215854810966991002406304) (187999641545381608373039207152334649198796229874716590571802808906766270895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082E2LogH3 = N3.frac (836645041557491837397401449259539263505647663313) (5768911811399335456052477834340326767514432484491) := rfl
  have hInt19 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5768911811399335456052477834340326767514432484491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37599928309076321674607841430466929839759245974943318114360561781353254179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125281822558001900545225 : Int) * (836645041557491837397401449259539263505647663313 : Int) * (37599928309076321674607841430466929839759245974943318114360561781353254179 : Int) = (104816415640437818410093388914100180607100353883179548090081041929830425 : Int) * 6517681243588970589447369 * 5768911811399335456052477834340326767514432484491 := rfl
  have hBridge23 : ((q11EdgeS000G006082E2LogY ^ 2) * q11EdgeS000G006082E2LogH3) = N3.frac (104816415640437818410093388914100180607100353883179548090081041929830425) (37599928309076321674607841430466929839759245974943318114360561781353254179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37599928309076321674607841430466929839759245974943318114360561781353254179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (187999641545381608373039207152334649198796229874716590571802808906766270895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37599928309076321674607841430466929839759245974943318114360561781353254179 + (104816415640437818410093388914100180607100353883179548090081041929830425 : Int) * 5) * (187999641545381608373039207152334649198796229874716590571802808906766270895 : Int) = (38124010387278510766658308375037430742794747744359215854810966991002406304 : Int) * 5 * 37599928309076321674607841430466929839759245974943318114360561781353254179 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082E2LogY ^ 2) * q11EdgeS000G006082E2LogH3)) = N3.frac (38124010387278510766658308375037430742794747744359215854810966991002406304) (187999641545381608373039207152334649198796229874716590571802808906766270895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (187999641545381608373039207152334649198796229874716590571802808906766270895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (187999641545381608373039207152334649198796229874716590571802808906766270895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38124010387278510766658308375037430742794747744359215854810966991002406304 : Int) * 187999641545381608373039207152334649198796229874716590571802808906766270895 = (38124010387278510766658308375037430742794747744359215854810966991002406304 : Int) * 187999641545381608373039207152334649198796229874716590571802808906766270895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082E2LogY ^ 2) * q11EdgeS000G006082E2LogH3)) = q11EdgeS000G006082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082E2LogY ^ 2) 2 3 q11EdgeS000G006082E2LogH3 q11EdgeS000G006082E2LogH2 q11EdgeS000G006082E2LogH3_exact hBridge32
theorem q11EdgeS000G006082E2LogH1_exact : hsum (q11EdgeS000G006082E2LogY ^ 2) 1 5 = q11EdgeS000G006082E2LogH1 := by
  have hBridge1 : q11EdgeS000G006082E2LogY = N3.frac (353951723485) (2552974979037) := rfl
  have hInt2 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353951723485 : Int) * (353951723485 : Int) * (6517681243588970589447369 : Int) = (125281822558001900545225 : Int) * 2552974979037 * 2552974979037 := rfl
  have hBridge6 : (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogY) = N3.frac (125281822558001900545225) (6517681243588970589447369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082E2LogY ^ 2) = (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogY) := pow_two q11EdgeS000G006082E2LogY
  have hBridge8 : (q11EdgeS000G006082E2LogY ^ 2) = N3.frac (125281822558001900545225) (6517681243588970589447369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082E2LogH1 = N3.frac (82643364934359922998360633965814123150014235813218459008476239657479673461453584861386174715354697) (245064347500356700373401375022423009010964178752362551117691461885262498631717549991434565399805051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082E2LogH2 = N3.frac (38124010387278510766658308375037430742794747744359215854810966991002406304) (187999641545381608373039207152334649198796229874716590571802808906766270895) := rfl
  have hInt19 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (187999641545381608373039207152334649198796229874716590571802808906766270895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (245064347500356700373401375022423009010964178752362551117691461885262498631717549991434565399805051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125281822558001900545225 : Int) * (38124010387278510766658308375037430742794747744359215854810966991002406304 : Int) * (245064347500356700373401375022423009010964178752362551117691461885262498631717549991434565399805051 : Int) = (955249100907689540560175625006453479692842895764275302579085695725507250881068197574652915419680 : Int) * 6517681243588970589447369 * 187999641545381608373039207152334649198796229874716590571802808906766270895 := rfl
  have hBridge23 : ((q11EdgeS000G006082E2LogY ^ 2) * q11EdgeS000G006082E2LogH2) = N3.frac (955249100907689540560175625006453479692842895764275302579085695725507250881068197574652915419680) (245064347500356700373401375022423009010964178752362551117691461885262498631717549991434565399805051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (245064347500356700373401375022423009010964178752362551117691461885262498631717549991434565399805051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (245064347500356700373401375022423009010964178752362551117691461885262498631717549991434565399805051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 245064347500356700373401375022423009010964178752362551117691461885262498631717549991434565399805051 + (955249100907689540560175625006453479692842895764275302579085695725507250881068197574652915419680 : Int) * 3) * (245064347500356700373401375022423009010964178752362551117691461885262498631717549991434565399805051 : Int) = (82643364934359922998360633965814123150014235813218459008476239657479673461453584861386174715354697 : Int) * 3 * 245064347500356700373401375022423009010964178752362551117691461885262498631717549991434565399805051 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082E2LogY ^ 2) * q11EdgeS000G006082E2LogH2)) = N3.frac (82643364934359922998360633965814123150014235813218459008476239657479673461453584861386174715354697) (245064347500356700373401375022423009010964178752362551117691461885262498631717549991434565399805051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (245064347500356700373401375022423009010964178752362551117691461885262498631717549991434565399805051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (245064347500356700373401375022423009010964178752362551117691461885262498631717549991434565399805051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (82643364934359922998360633965814123150014235813218459008476239657479673461453584861386174715354697 : Int) * 245064347500356700373401375022423009010964178752362551117691461885262498631717549991434565399805051 = (82643364934359922998360633965814123150014235813218459008476239657479673461453584861386174715354697 : Int) * 245064347500356700373401375022423009010964178752362551117691461885262498631717549991434565399805051 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082E2LogY ^ 2) * q11EdgeS000G006082E2LogH2)) = q11EdgeS000G006082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082E2LogY ^ 2) 1 4 q11EdgeS000G006082E2LogH2 q11EdgeS000G006082E2LogH1 q11EdgeS000G006082E2LogH2_exact hBridge32
theorem q11EdgeS000G006082E2LogH0_exact : hsum (q11EdgeS000G006082E2LogY ^ 2) 0 6 = q11EdgeS000G006082E2LogH0 := by
  have hBridge1 : q11EdgeS000G006082E2LogY = N3.frac (353951723485) (2552974979037) := rfl
  have hInt2 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (353951723485 : Int) * (353951723485 : Int) * (6517681243588970589447369 : Int) = (125281822558001900545225 : Int) * 2552974979037 * 2552974979037 := rfl
  have hBridge6 : (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogY) = N3.frac (125281822558001900545225) (6517681243588970589447369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082E2LogY ^ 2) = (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogY) := pow_two q11EdgeS000G006082E2LogY
  have hBridge8 : (q11EdgeS000G006082E2LogY ^ 2) = N3.frac (125281822558001900545225) (6517681243588970589447369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082E2LogH0 = N3.frac (1607605012556747171290748957899548553428571931973089374425217290859481437786904672953956365310066907067325775670093989532644) (1597251301175444495032909193699960954712095776765918780291312617148419836221063256303970255818631186319958684460990424860819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082E2LogH1 = N3.frac (82643364934359922998360633965814123150014235813218459008476239657479673461453584861386174715354697) (245064347500356700373401375022423009010964178752362551117691461885262498631717549991434565399805051) := rfl
  have hInt19 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (245064347500356700373401375022423009010964178752362551117691461885262498631717549991434565399805051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1597251301175444495032909193699960954712095776765918780291312617148419836221063256303970255818631186319958684460990424860819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (125281822558001900545225 : Int) * (82643364934359922998360633965814123150014235813218459008476239657479673461453584861386174715354697 : Int) * (1597251301175444495032909193699960954712095776765918780291312617148419836221063256303970255818631186319958684460990424860819 : Int) = (10353711381302676257839764199587598716476155207170594133904673711061601565841416649986109491435720747367091209103564671825 : Int) * 6517681243588970589447369 * 245064347500356700373401375022423009010964178752362551117691461885262498631717549991434565399805051 := rfl
  have hBridge23 : ((q11EdgeS000G006082E2LogY ^ 2) * q11EdgeS000G006082E2LogH1) = N3.frac (10353711381302676257839764199587598716476155207170594133904673711061601565841416649986109491435720747367091209103564671825) (1597251301175444495032909193699960954712095776765918780291312617148419836221063256303970255818631186319958684460990424860819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1597251301175444495032909193699960954712095776765918780291312617148419836221063256303970255818631186319958684460990424860819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1597251301175444495032909193699960954712095776765918780291312617148419836221063256303970255818631186319958684460990424860819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1597251301175444495032909193699960954712095776765918780291312617148419836221063256303970255818631186319958684460990424860819 + (10353711381302676257839764199587598716476155207170594133904673711061601565841416649986109491435720747367091209103564671825 : Int) * 1) * (1597251301175444495032909193699960954712095776765918780291312617148419836221063256303970255818631186319958684460990424860819 : Int) = (1607605012556747171290748957899548553428571931973089374425217290859481437786904672953956365310066907067325775670093989532644 : Int) * 1 * 1597251301175444495032909193699960954712095776765918780291312617148419836221063256303970255818631186319958684460990424860819 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082E2LogY ^ 2) * q11EdgeS000G006082E2LogH1)) = N3.frac (1607605012556747171290748957899548553428571931973089374425217290859481437786904672953956365310066907067325775670093989532644) (1597251301175444495032909193699960954712095776765918780291312617148419836221063256303970255818631186319958684460990424860819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1597251301175444495032909193699960954712095776765918780291312617148419836221063256303970255818631186319958684460990424860819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1597251301175444495032909193699960954712095776765918780291312617148419836221063256303970255818631186319958684460990424860819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1607605012556747171290748957899548553428571931973089374425217290859481437786904672953956365310066907067325775670093989532644 : Int) * 1597251301175444495032909193699960954712095776765918780291312617148419836221063256303970255818631186319958684460990424860819 = (1607605012556747171290748957899548553428571931973089374425217290859481437786904672953956365310066907067325775670093989532644 : Int) * 1597251301175444495032909193699960954712095776765918780291312617148419836221063256303970255818631186319958684460990424860819 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082E2LogY ^ 2) * q11EdgeS000G006082E2LogH1)) = q11EdgeS000G006082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082E2LogY ^ 2) 0 5 q11EdgeS000G006082E2LogH1 q11EdgeS000G006082E2LogH0 q11EdgeS000G006082E2LogH1_exact hBridge32
theorem q11EdgeS000G006082E2LogP0_exact : (q11EdgeS000G006082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G006082E2LogP0 := by
  have hBridge1 : q11EdgeS000G006082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G006082E2LogP1_exact : (q11EdgeS000G006082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G006082E2LogP1 := by
  have hBridge1 : q11EdgeS000G006082E2LogP1 = N3.frac (125281822558001900545225) (6517681243588970589447369) := rfl
  have hBridge2 : q11EdgeS000G006082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082E2LogY = N3.frac (353951723485) (2552974979037) := rfl
  have hInt4 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353951723485 : Int) * (353951723485 : Int) * (6517681243588970589447369 : Int) = (125281822558001900545225 : Int) * 2552974979037 * 2552974979037 := rfl
  have hBridge8 : (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogY) = N3.frac (125281822558001900545225) (6517681243588970589447369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082E2LogY ^ 2) = (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogY) := pow_two q11EdgeS000G006082E2LogY
  have hBridge10 : (q11EdgeS000G006082E2LogY ^ 2) = N3.frac (125281822558001900545225) (6517681243588970589447369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (125281822558001900545225 : Int) * (6517681243588970589447369 : Int) = (125281822558001900545225 : Int) * 1 * 6517681243588970589447369 := rfl
  have hBridge15 : (q11EdgeS000G006082E2LogP0 * (q11EdgeS000G006082E2LogY ^ 2)) = N3.frac (125281822558001900545225) (6517681243588970589447369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (125281822558001900545225 : Int) * 6517681243588970589447369 = (125281822558001900545225 : Int) * 6517681243588970589447369 := rfl
  have hBridge19 : (q11EdgeS000G006082E2LogP0 * (q11EdgeS000G006082E2LogY ^ 2)) = q11EdgeS000G006082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082E2LogY ^ 2) 0 q11EdgeS000G006082E2LogP0 q11EdgeS000G006082E2LogP1 q11EdgeS000G006082E2LogP0_exact hBridge19
theorem q11EdgeS000G006082E2LogP2_exact : (q11EdgeS000G006082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G006082E2LogP2 := by
  have hBridge1 : q11EdgeS000G006082E2LogP2 = N3.frac (15695535063454673870903283811983172152270300625) (42480168793031470176386427689233315288060821022161) := rfl
  have hBridge2 : q11EdgeS000G006082E2LogP1 = N3.frac (125281822558001900545225) (6517681243588970589447369) := rfl
  have hBridge3 : q11EdgeS000G006082E2LogY = N3.frac (353951723485) (2552974979037) := rfl
  have hInt4 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353951723485 : Int) * (353951723485 : Int) * (6517681243588970589447369 : Int) = (125281822558001900545225 : Int) * 2552974979037 * 2552974979037 := rfl
  have hBridge8 : (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogY) = N3.frac (125281822558001900545225) (6517681243588970589447369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082E2LogY ^ 2) = (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogY) := pow_two q11EdgeS000G006082E2LogY
  have hBridge10 : (q11EdgeS000G006082E2LogY ^ 2) = N3.frac (125281822558001900545225) (6517681243588970589447369) := hBridge9.trans hBridge8
  have hInt11 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42480168793031470176386427689233315288060821022161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (125281822558001900545225 : Int) * (125281822558001900545225 : Int) * (42480168793031470176386427689233315288060821022161 : Int) = (15695535063454673870903283811983172152270300625 : Int) * 6517681243588970589447369 * 6517681243588970589447369 := rfl
  have hBridge15 : (q11EdgeS000G006082E2LogP1 * (q11EdgeS000G006082E2LogY ^ 2)) = N3.frac (15695535063454673870903283811983172152270300625) (42480168793031470176386427689233315288060821022161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42480168793031470176386427689233315288060821022161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42480168793031470176386427689233315288060821022161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15695535063454673870903283811983172152270300625 : Int) * 42480168793031470176386427689233315288060821022161 = (15695535063454673870903283811983172152270300625 : Int) * 42480168793031470176386427689233315288060821022161 := rfl
  have hBridge19 : (q11EdgeS000G006082E2LogP1 * (q11EdgeS000G006082E2LogY ^ 2)) = q11EdgeS000G006082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082E2LogY ^ 2) 1 q11EdgeS000G006082E2LogP1 q11EdgeS000G006082E2LogP2 q11EdgeS000G006082E2LogP1_exact hBridge19
theorem q11EdgeS000G006082E2LogP3_exact : (q11EdgeS000G006082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G006082E2LogP3 := by
  have hBridge1 : q11EdgeS000G006082E2LogP3 = N3.frac (1966365238772625552444482870564818885165180444170180849042762158265625) (276872199366834732331203195987983756092772629451855342478473227662692144409) := rfl
  have hBridge2 : q11EdgeS000G006082E2LogP2 = N3.frac (15695535063454673870903283811983172152270300625) (42480168793031470176386427689233315288060821022161) := rfl
  have hBridge3 : q11EdgeS000G006082E2LogY = N3.frac (353951723485) (2552974979037) := rfl
  have hInt4 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353951723485 : Int) * (353951723485 : Int) * (6517681243588970589447369 : Int) = (125281822558001900545225 : Int) * 2552974979037 * 2552974979037 := rfl
  have hBridge8 : (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogY) = N3.frac (125281822558001900545225) (6517681243588970589447369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082E2LogY ^ 2) = (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogY) := pow_two q11EdgeS000G006082E2LogY
  have hBridge10 : (q11EdgeS000G006082E2LogY ^ 2) = N3.frac (125281822558001900545225) (6517681243588970589447369) := hBridge9.trans hBridge8
  have hInt11 : (42480168793031470176386427689233315288060821022161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (276872199366834732331203195987983756092772629451855342478473227662692144409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15695535063454673870903283811983172152270300625 : Int) * (125281822558001900545225 : Int) * (276872199366834732331203195987983756092772629451855342478473227662692144409 : Int) = (1966365238772625552444482870564818885165180444170180849042762158265625 : Int) * 42480168793031470176386427689233315288060821022161 * 6517681243588970589447369 := rfl
  have hBridge15 : (q11EdgeS000G006082E2LogP2 * (q11EdgeS000G006082E2LogY ^ 2)) = N3.frac (1966365238772625552444482870564818885165180444170180849042762158265625) (276872199366834732331203195987983756092772629451855342478473227662692144409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (276872199366834732331203195987983756092772629451855342478473227662692144409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (276872199366834732331203195987983756092772629451855342478473227662692144409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1966365238772625552444482870564818885165180444170180849042762158265625 : Int) * 276872199366834732331203195987983756092772629451855342478473227662692144409 = (1966365238772625552444482870564818885165180444170180849042762158265625 : Int) * 276872199366834732331203195987983756092772629451855342478473227662692144409 := rfl
  have hBridge19 : (q11EdgeS000G006082E2LogP2 * (q11EdgeS000G006082E2LogY ^ 2)) = q11EdgeS000G006082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082E2LogY ^ 2) 2 q11EdgeS000G006082E2LogP2 q11EdgeS000G006082E2LogP3 q11EdgeS000G006082E2LogP2_exact hBridge19
theorem q11EdgeS000G006082E2LogP4_exact : (q11EdgeS000G006082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G006082E2LogP4 := by
  have hBridge1 : q11EdgeS000G006082E2LogP4 = N3.frac (246349820928135113335191581434526532157668761186165413191574543882331178948409452427875390625) (1804564740684444793658682852437842157262554407176487876412091673882387489924465595391472708853109921) := rfl
  have hBridge2 : q11EdgeS000G006082E2LogP3 = N3.frac (1966365238772625552444482870564818885165180444170180849042762158265625) (276872199366834732331203195987983756092772629451855342478473227662692144409) := rfl
  have hBridge3 : q11EdgeS000G006082E2LogY = N3.frac (353951723485) (2552974979037) := rfl
  have hInt4 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353951723485 : Int) * (353951723485 : Int) * (6517681243588970589447369 : Int) = (125281822558001900545225 : Int) * 2552974979037 * 2552974979037 := rfl
  have hBridge8 : (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogY) = N3.frac (125281822558001900545225) (6517681243588970589447369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082E2LogY ^ 2) = (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogY) := pow_two q11EdgeS000G006082E2LogY
  have hBridge10 : (q11EdgeS000G006082E2LogY ^ 2) = N3.frac (125281822558001900545225) (6517681243588970589447369) := hBridge9.trans hBridge8
  have hInt11 : (276872199366834732331203195987983756092772629451855342478473227662692144409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1804564740684444793658682852437842157262554407176487876412091673882387489924465595391472708853109921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1966365238772625552444482870564818885165180444170180849042762158265625 : Int) * (125281822558001900545225 : Int) * (1804564740684444793658682852437842157262554407176487876412091673882387489924465595391472708853109921 : Int) = (246349820928135113335191581434526532157668761186165413191574543882331178948409452427875390625 : Int) * 276872199366834732331203195987983756092772629451855342478473227662692144409 * 6517681243588970589447369 := rfl
  have hBridge15 : (q11EdgeS000G006082E2LogP3 * (q11EdgeS000G006082E2LogY ^ 2)) = N3.frac (246349820928135113335191581434526532157668761186165413191574543882331178948409452427875390625) (1804564740684444793658682852437842157262554407176487876412091673882387489924465595391472708853109921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1804564740684444793658682852437842157262554407176487876412091673882387489924465595391472708853109921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1804564740684444793658682852437842157262554407176487876412091673882387489924465595391472708853109921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246349820928135113335191581434526532157668761186165413191574543882331178948409452427875390625 : Int) * 1804564740684444793658682852437842157262554407176487876412091673882387489924465595391472708853109921 = (246349820928135113335191581434526532157668761186165413191574543882331178948409452427875390625 : Int) * 1804564740684444793658682852437842157262554407176487876412091673882387489924465595391472708853109921 := rfl
  have hBridge19 : (q11EdgeS000G006082E2LogP3 * (q11EdgeS000G006082E2LogY ^ 2)) = q11EdgeS000G006082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082E2LogY ^ 2) 3 q11EdgeS000G006082E2LogP3 q11EdgeS000G006082E2LogP4 q11EdgeS000G006082E2LogP3_exact hBridge19
theorem q11EdgeS000G006082E2LogP5_exact : (q11EdgeS000G006082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G006082E2LogP5 := by
  have hBridge1 : q11EdgeS000G006082E2LogP5 = N3.frac (30863154552714166337684535854473564128704694205915680966214798499308100591415185172883046001322343381980547353515625) (11761577763201000372515058608154257939243614356185401927599665635365636975809647614601962792846284190174241221940020401247849) := rfl
  have hBridge2 : q11EdgeS000G006082E2LogP4 = N3.frac (246349820928135113335191581434526532157668761186165413191574543882331178948409452427875390625) (1804564740684444793658682852437842157262554407176487876412091673882387489924465595391472708853109921) := rfl
  have hBridge3 : q11EdgeS000G006082E2LogY = N3.frac (353951723485) (2552974979037) := rfl
  have hInt4 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353951723485 : Int) * (353951723485 : Int) * (6517681243588970589447369 : Int) = (125281822558001900545225 : Int) * 2552974979037 * 2552974979037 := rfl
  have hBridge8 : (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogY) = N3.frac (125281822558001900545225) (6517681243588970589447369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082E2LogY ^ 2) = (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogY) := pow_two q11EdgeS000G006082E2LogY
  have hBridge10 : (q11EdgeS000G006082E2LogY ^ 2) = N3.frac (125281822558001900545225) (6517681243588970589447369) := hBridge9.trans hBridge8
  have hInt11 : (1804564740684444793658682852437842157262554407176487876412091673882387489924465595391472708853109921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11761577763201000372515058608154257939243614356185401927599665635365636975809647614601962792846284190174241221940020401247849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (246349820928135113335191581434526532157668761186165413191574543882331178948409452427875390625 : Int) * (125281822558001900545225 : Int) * (11761577763201000372515058608154257939243614356185401927599665635365636975809647614601962792846284190174241221940020401247849 : Int) = (30863154552714166337684535854473564128704694205915680966214798499308100591415185172883046001322343381980547353515625 : Int) * 1804564740684444793658682852437842157262554407176487876412091673882387489924465595391472708853109921 * 6517681243588970589447369 := rfl
  have hBridge15 : (q11EdgeS000G006082E2LogP4 * (q11EdgeS000G006082E2LogY ^ 2)) = N3.frac (30863154552714166337684535854473564128704694205915680966214798499308100591415185172883046001322343381980547353515625) (11761577763201000372515058608154257939243614356185401927599665635365636975809647614601962792846284190174241221940020401247849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11761577763201000372515058608154257939243614356185401927599665635365636975809647614601962792846284190174241221940020401247849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11761577763201000372515058608154257939243614356185401927599665635365636975809647614601962792846284190174241221940020401247849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30863154552714166337684535854473564128704694205915680966214798499308100591415185172883046001322343381980547353515625 : Int) * 11761577763201000372515058608154257939243614356185401927599665635365636975809647614601962792846284190174241221940020401247849 = (30863154552714166337684535854473564128704694205915680966214798499308100591415185172883046001322343381980547353515625 : Int) * 11761577763201000372515058608154257939243614356185401927599665635365636975809647614601962792846284190174241221940020401247849 := rfl
  have hBridge19 : (q11EdgeS000G006082E2LogP4 * (q11EdgeS000G006082E2LogY ^ 2)) = q11EdgeS000G006082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082E2LogY ^ 2) 4 q11EdgeS000G006082E2LogP4 q11EdgeS000G006082E2LogP5 q11EdgeS000G006082E2LogP4_exact hBridge19
theorem q11EdgeS000G006082E2LogP6_exact : (q11EdgeS000G006082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G006082E2LogP6 := by
  have hBridge1 : q11EdgeS000G006082E2LogP6 = N3.frac (3866592252253324701231704327420368913756389934914372597711068516718255106987304284112229156230390070614593816674261462210784360508056640625) (76658214782228279154800971222547575636657761652640715155805233202106707064394478251761582361603670318901723392617031217238592881009353947398909959281) := rfl
  have hBridge2 : q11EdgeS000G006082E2LogP5 = N3.frac (30863154552714166337684535854473564128704694205915680966214798499308100591415185172883046001322343381980547353515625) (11761577763201000372515058608154257939243614356185401927599665635365636975809647614601962792846284190174241221940020401247849) := rfl
  have hBridge3 : q11EdgeS000G006082E2LogY = N3.frac (353951723485) (2552974979037) := rfl
  have hInt4 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (353951723485 : Int) * (353951723485 : Int) * (6517681243588970589447369 : Int) = (125281822558001900545225 : Int) * 2552974979037 * 2552974979037 := rfl
  have hBridge8 : (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogY) = N3.frac (125281822558001900545225) (6517681243588970589447369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082E2LogY ^ 2) = (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogY) := pow_two q11EdgeS000G006082E2LogY
  have hBridge10 : (q11EdgeS000G006082E2LogY ^ 2) = N3.frac (125281822558001900545225) (6517681243588970589447369) := hBridge9.trans hBridge8
  have hInt11 : (11761577763201000372515058608154257939243614356185401927599665635365636975809647614601962792846284190174241221940020401247849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (76658214782228279154800971222547575636657761652640715155805233202106707064394478251761582361603670318901723392617031217238592881009353947398909959281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30863154552714166337684535854473564128704694205915680966214798499308100591415185172883046001322343381980547353515625 : Int) * (125281822558001900545225 : Int) * (76658214782228279154800971222547575636657761652640715155805233202106707064394478251761582361603670318901723392617031217238592881009353947398909959281 : Int) = (3866592252253324701231704327420368913756389934914372597711068516718255106987304284112229156230390070614593816674261462210784360508056640625 : Int) * 11761577763201000372515058608154257939243614356185401927599665635365636975809647614601962792846284190174241221940020401247849 * 6517681243588970589447369 := rfl
  have hBridge15 : (q11EdgeS000G006082E2LogP5 * (q11EdgeS000G006082E2LogY ^ 2)) = N3.frac (3866592252253324701231704327420368913756389934914372597711068516718255106987304284112229156230390070614593816674261462210784360508056640625) (76658214782228279154800971222547575636657761652640715155805233202106707064394478251761582361603670318901723392617031217238592881009353947398909959281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (76658214782228279154800971222547575636657761652640715155805233202106707064394478251761582361603670318901723392617031217238592881009353947398909959281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (76658214782228279154800971222547575636657761652640715155805233202106707064394478251761582361603670318901723392617031217238592881009353947398909959281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3866592252253324701231704327420368913756389934914372597711068516718255106987304284112229156230390070614593816674261462210784360508056640625 : Int) * 76658214782228279154800971222547575636657761652640715155805233202106707064394478251761582361603670318901723392617031217238592881009353947398909959281 = (3866592252253324701231704327420368913756389934914372597711068516718255106987304284112229156230390070614593816674261462210784360508056640625 : Int) * 76658214782228279154800971222547575636657761652640715155805233202106707064394478251761582361603670318901723392617031217238592881009353947398909959281 := rfl
  have hBridge19 : (q11EdgeS000G006082E2LogP5 * (q11EdgeS000G006082E2LogY ^ 2)) = q11EdgeS000G006082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082E2LogY ^ 2) 5 q11EdgeS000G006082E2LogP5 q11EdgeS000G006082E2LogP6 q11EdgeS000G006082E2LogP5_exact hBridge19
def q11EdgeS000G006082E2LogPositive : QI := ⟨((-989757509355 : Rat) / 549755813888), ((-1979515018677 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G006082E2LogPositive_exact : logPos q11EdgeS000G006082E2LogArgument q11EdgeS000G006082E2LogK = q11EdgeS000G006082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G006082E2LogArgument q11EdgeS000G006082E2LogK q11EdgeS000G006082E2LogDown q11EdgeS000G006082E2LogUp q11EdgeS000G006082E2LogY q11EdgeS000G006082E2LogH0 q11EdgeS000G006082E2LogP6 q11EdgeS000G006082E2LogPositive
    q11EdgeS000G006082E2LogDown_exact q11EdgeS000G006082E2LogUp_exact q11EdgeS000G006082E2LogY_exact q11EdgeS000G006082E2LogH0_exact q11EdgeS000G006082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082E2LogDown = N3.frac (1453463351261) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G006082E2LogUp = N3.frac (726731675631) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G006082E2LogY = N3.frac (353951723485) (2552974979037) := rfl
  have hBridge7 : q11EdgeS000G006082E2LogH0 = N3.frac (1607605012556747171290748957899548553428571931973089374425217290859481437786904672953956365310066907067325775670093989532644) (1597251301175444495032909193699960954712095776765918780291312617148419836221063256303970255818631186319958684460990424860819) := rfl
  have hBridge8 : q11EdgeS000G006082E2LogP6 = N3.frac (3866592252253324701231704327420368913756389934914372597711068516718255106987304284112229156230390070614593816674261462210784360508056640625) (76658214782228279154800971222547575636657761652640715155805233202106707064394478251761582361603670318901723392617031217238592881009353947398909959281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1453463351261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1453463351260 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G006082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2552974979037 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2552974979036 rfl
  have hInt15 : (0 : Int) * 2552974979037 ≤ (353951723485 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 353951723485 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G006082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1597251301175444495032909193699960954712095776765918780291312617148419836221063256303970255818631186319958684460990424860819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4077742607135201383165798399411282390823831222059307729770258437517700738094143940060479421948441480169230963636503127553307110167651303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (353951723485 : Int) * (1607605012556747171290748957899548553428571931973089374425217290859481437786904672953956365310066907067325775670093989532644 : Int) * (4077742607135201383165798399411282390823831222059307729770258437517700738094143940060479421948441480169230963636503127553307110167651303 : Int) = (569014564877585727643759105685012915989481641164171160717746141345335991858040713155453121550984448177143285228394248367018893468944340 : Int) * 2552974979037 * 1597251301175444495032909193699960954712095776765918780291312617148419836221063256303970255818631186319958684460990424860819 := rfl
  have hBridge21 : (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogH0) = N3.frac (569014564877585727643759105685012915989481641164171160717746141345335991858040713155453121550984448177143285228394248367018893468944340) (4077742607135201383165798399411282390823831222059307729770258437517700738094143940060479421948441480169230963636503127553307110167651303) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4077742607135201383165798399411282390823831222059307729770258437517700738094143940060479421948441480169230963636503127553307110167651303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4077742607135201383165798399411282390823831222059307729770258437517700738094143940060479421948441480169230963636503127553307110167651303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (569014564877585727643759105685012915989481641164171160717746141345335991858040713155453121550984448177143285228394248367018893468944340 : Int) * (4077742607135201383165798399411282390823831222059307729770258437517700738094143940060479421948441480169230963636503127553307110167651303 : Int) = (1138029129755171455287518211370025831978963282328342321435492282690671983716081426310906243101968896354286570456788496734037786937888680 : Int) * 1 * 4077742607135201383165798399411282390823831222059307729770258437517700738094143940060479421948441480169230963636503127553307110167651303 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogH0)) = N3.frac (1138029129755171455287518211370025831978963282328342321435492282690671983716081426310906243101968896354286570456788496734037786937888680) (4077742607135201383165798399411282390823831222059307729770258437517700738094143940060479421948441480169230963636503127553307110167651303) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (76658214782228279154800971222547575636657761652640715155805233202106707064394478251761582361603670318901723392617031217238592881009353947398909959281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (195706504276673084495376593584790637172731520983893772250584553423003266851959592923889578137937079186100386383129637792398871253422232829261645353972061498592397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (353951723485 : Int) * (3866592252253324701231704327420368913756389934914372597711068516718255106987304284112229156230390070614593816674261462210784360508056640625 : Int) * (195706504276673084495376593584790637172731520983893772250584553423003266851959592923889578137937079186100386383129637792398871253422232829261645353972061498592397 : Int) = (1368586991698812152822284449014372321118591542894649156857289267553348931280059417375647613013013891227866334605078975389023322755510218177218017578125 : Int) * 2552974979037 * 76658214782228279154800971222547575636657761652640715155805233202106707064394478251761582361603670318901723392617031217238592881009353947398909959281 := rfl
  have hBridge31 : (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogP6) = N3.frac (1368586991698812152822284449014372321118591542894649156857289267553348931280059417375647613013013891227866334605078975389023322755510218177218017578125) (195706504276673084495376593584790637172731520983893772250584553423003266851959592923889578137937079186100386383129637792398871253422232829261645353972061498592397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2552974979037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (353951723485 : Int) * (353951723485 : Int) * (6517681243588970589447369 : Int) = (125281822558001900545225 : Int) * 2552974979037 * 2552974979037 := rfl
  have hBridge36 : (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogY) = N3.frac (125281822558001900545225) (6517681243588970589447369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G006082E2LogY ^ 2) = (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogY) := pow_two q11EdgeS000G006082E2LogY
  have hBridge38 : (q11EdgeS000G006082E2LogY ^ 2) = N3.frac (125281822558001900545225) (6517681243588970589447369) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6517681243588970589447369 - (125281822558001900545225 : Int) * 1) * (6517681243588970589447369 : Int) = (6392399421030968688902144 : Int) * 1 * 6517681243588970589447369 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G006082E2LogY ^ 2)) = N3.frac (6392399421030968688902144) (6517681243588970589447369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (195706504276673084495376593584790637172731520983893772250584553423003266851959592923889578137937079186100386383129637792398871253422232829261645353972061498592397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6517681243588970589447369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (191944665268919482249814341407389146864947870430004498346335381567098151372047301505126918365490216925858532728063219239039828416248831411861299977520852051689472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6392399421030968688902144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1368586991698812152822284449014372321118591542894649156857289267553348931280059417375647613013013891227866334605078975389023322755510218177218017578125 : Int) * 6517681243588970589447369 * (191944665268919482249814341407389146864947870430004498346335381567098151372047301505126918365490216925858532728063219239039828416248831411861299977520852051689472 : Int) = (1368586991698812152822284449014372321118591542894649156857289267553348931280059417375647613013013891227866334605078975389023322755510218177218017578125 : Int) * 195706504276673084495376593584790637172731520983893772250584553423003266851959592923889578137937079186100386383129637792398871253422232829261645353972061498592397 * (6392399421030968688902144 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogP6) / ((1 : Rat) - (q11EdgeS000G006082E2LogY ^ 2))) = N3.frac (1368586991698812152822284449014372321118591542894649156857289267553348931280059417375647613013013891227866334605078975389023322755510218177218017578125) (191944665268919482249814341407389146864947870430004498346335381567098151372047301505126918365490216925858532728063219239039828416248831411861299977520852051689472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (191944665268919482249814341407389146864947870430004498346335381567098151372047301505126918365490216925858532728063219239039828416248831411861299977520852051689472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (95972332634459741124907170703694573432473935215002249173167690783549075686023650752563459182745108462929266364031609619519914208124415705930649988760426025844736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1368586991698812152822284449014372321118591542894649156857289267553348931280059417375647613013013891227866334605078975389023322755510218177218017578125 : Int) * (95972332634459741124907170703694573432473935215002249173167690783549075686023650752563459182745108462929266364031609619519914208124415705930649988760426025844736 : Int) = (1368586991698812152822284449014372321118591542894649156857289267553348931280059417375647613013013891227866334605078975389023322755510218177218017578125 : Int) * 1 * 191944665268919482249814341407389146864947870430004498346335381567098151372047301505126918365490216925858532728063219239039828416248831411861299977520852051689472 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogP6) / ((1 : Rat) - (q11EdgeS000G006082E2LogY ^ 2)))) = N3.frac (1368586991698812152822284449014372321118591542894649156857289267553348931280059417375647613013013891227866334605078975389023322755510218177218017578125) (95972332634459741124907170703694573432473935215002249173167690783549075686023650752563459182745108462929266364031609619519914208124415705930649988760426025844736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS000G006082E2LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS000G006082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS000G006082E2LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hBridge65 : (q11EdgeS000G006082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((726731675631 : Int) * 1099511627776 - (1453463351261 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G006082E2LogUp - q11EdgeS000G006082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1453463351261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1453463351261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1453463351261 : Int) = (1 : Int) * 1099511627776 * (1453463351261 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G006082E2LogUp - q11EdgeS000G006082E2LogDown) / q11EdgeS000G006082E2LogDown) = N3.frac (1) (1453463351261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4077742607135201383165798399411282390823831222059307729770258437517700738094143940060479421948441480169230963636503127553307110167651303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (95972332634459741124907170703694573432473935215002249173167690783549075686023650752563459182745108462929266364031609619519914208124415705930649988760426025844736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1055695658979057152373978877740640307757213287365024740904844598619039832546260158278198051010196193092221930004347705814719056289368572765237149876364686284292096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1138029129755171455287518211370025831978963282328342321435492282690671983716081426310906243101968896354286570456788496734037786937888680 : Int) * 95972332634459741124907170703694573432473935215002249173167690783549075686023650752563459182745108462929266364031609619519914208124415705930649988760426025844736 - (1368586991698812152822284449014372321118591542894649156857289267553348931280059417375647613013013891227866334605078975389023322755510218177218017578125 : Int) * 4077742607135201383165798399411282390823831222059307729770258437517700738094143940060479421948441480169230963636503127553307110167651303) * (1055695658979057152373978877740640307757213287365024740904844598619039832546260158278198051010196193092221930004347705814719056289368572765237149876364686284292096 : Int) = (294626838366560616772286353518923332452501453436939919604295191952246861322876292269950730091914389898227422555575771332026300721731257060426416214392934462502385 : Int) * 4077742607135201383165798399411282390823831222059307729770258437517700738094143940060479421948441480169230963636503127553307110167651303 * 95972332634459741124907170703694573432473935215002249173167690783549075686023650752563459182745108462929266364031609619519914208124415705930649988760426025844736 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogP6) / ((1 : Rat) - (q11EdgeS000G006082E2LogY ^ 2))))) = N3.frac (294626838366560616772286353518923332452501453436939919604295191952246861322876292269950730091914389898227422555575771332026300721731257060426416214392934462502385) (1055695658979057152373978877740640307757213287365024740904844598619039832546260158278198051010196193092221930004347705814719056289368572765237149876364686284292096) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G006082E2LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1055695658979057152373978877740640307757213287365024740904844598619039832546260158278198051010196193092221930004347705814719056289368572765237149876364686284292096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (503394917954948974787702025289840844992262500460159655048773097333450237534647063387965226655099960847960438730405667216643837113079344160669875086004584448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((294626838366560616772286353518923332452501453436939919604295191952246861322876292269950730091914389898227422555575771332026300721731257060426416214392934462502385 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 1055695658979057152373978877740640307757213287365024740904844598619039832546260158278198051010196193092221930004347705814719056289368572765237149876364686284292096) * (503394917954948974787702025289840844992262500460159655048773097333450237534647063387965226655099960847960438730405667216643837113079344160669875086004584448000000000000000000000 : Int) = (-906291279928951412755526371689513300676855936332471985438377875820339523122450769483688748790340577581771122949679792956842847351562458408448559976746058307233449475987985240667 : Int) * 1055695658979057152373978877740640307757213287365024740904844598619039832546260158278198051010196193092221930004347705814719056289368572765237149876364686284292096 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogP6) / ((1 : Rat) - (q11EdgeS000G006082E2LogY ^ 2))))) + ((q11EdgeS000G006082E2LogK : Rat) * L2.hi)) = N3.frac (-906291279928951412755526371689513300676855936332471985438377875820339523122450769483688748790340577581771122949679792956842847351562458408448559976746058307233449475987985240667) (503394917954948974787702025289840844992262500460159655048773097333450237534647063387965226655099960847960438730405667216643837113079344160669875086004584448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4077742607135201383165798399411282390823831222059307729770258437517700738094143940060479421948441480169230963636503127553307110167651303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (95972332634459741124907170703694573432473935215002249173167690783549075686023650752563459182745108462929266364031609619519914208124415705930649988760426025844736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1055695658979057152373978877740640307757213287365024740904844598619039832546260158278198051010196193092221930004347705814719056289368572765237149876364686284292096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1138029129755171455287518211370025831978963282328342321435492282690671983716081426310906243101968896354286570456788496734037786937888680 : Int) * 95972332634459741124907170703694573432473935215002249173167690783549075686023650752563459182745108462929266364031609619519914208124415705930649988760426025844736 + (1368586991698812152822284449014372321118591542894649156857289267553348931280059417375647613013013891227866334605078975389023322755510218177218017578125 : Int) * 4077742607135201383165798399411282390823831222059307729770258437517700738094143940060479421948441480169230963636503127553307110167651303) * (1055695658979057152373978877740640307757213287365024740904844598619039832546260158278198051010196193092221930004347705814719056289368572765237149876364686284292096 : Int) = (294626838396669530589660220881013590330817644501548933547977473403107225209049968758112037274178637384513728162588830693338038180289770161047641014291730849221135 : Int) * 4077742607135201383165798399411282390823831222059307729770258437517700738094143940060479421948441480169230963636503127553307110167651303 * 95972332634459741124907170703694573432473935215002249173167690783549075686023650752563459182745108462929266364031609619519914208124415705930649988760426025844736 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogP6) / ((1 : Rat) - (q11EdgeS000G006082E2LogY ^ 2))))) = N3.frac (294626838396669530589660220881013590330817644501548933547977473403107225209049968758112037274178637384513728162588830693338038180289770161047641014291730849221135) (1055695658979057152373978877740640307757213287365024740904844598619039832546260158278198051010196193092221930004347705814719056289368572765237149876364686284292096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1055695658979057152373978877740640307757213287365024740904844598619039832546260158278198051010196193092221930004347705814719056289368572765237149876364686284292096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1453463351261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1055695658979057152373978877740640307757213287365024740904844598619039832546260158278198051010196193092221930004347705814719056289368572765237149876364686284292096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((294626838396669530589660220881013590330817644501548933547977473403107225209049968758112037274178637384513728162588830693338038180289770161047641014291730849221135 : Int) * 1453463351261 + (1 : Int) * 1055695658979057152373978877740640307757213287365024740904844598619039832546260158278198051010196193092221930004347705814719056289368572765237149876364686284292096) * (1055695658979057152373978877740640307757213287365024740904844598619039832546260158278198051010196193092221930004347705814719056289368572765237149876364686284292096 : Int) = (294626838397395861706343110486889689707338475930813692686941770966352191359291829013543503348764638697142112316800788986984085944429851729467460967087819026745871 : Int) * 1055695658979057152373978877740640307757213287365024740904844598619039832546260158278198051010196193092221930004347705814719056289368572765237149876364686284292096 * 1453463351261 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogP6) / ((1 : Rat) - (q11EdgeS000G006082E2LogY ^ 2))))) + ((q11EdgeS000G006082E2LogUp - q11EdgeS000G006082E2LogDown) / q11EdgeS000G006082E2LogDown)) = N3.frac (294626838397395861706343110486889689707338475930813692686941770966352191359291829013543503348764638697142112316800788986984085944429851729467460967087819026745871) (1055695658979057152373978877740640307757213287365024740904844598619039832546260158278198051010196193092221930004347705814719056289368572765237149876364686284292096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G006082E2LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1055695658979057152373978877740640307757213287365024740904844598619039832546260158278198051010196193092221930004347705814719056289368572765237149876364686284292096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (503394917954948974787702025289840844992262500460159655048773097333450237534647063387965226655099960847960438730405667216643837113079344160669875086004584448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((294626838397395861706343110486889689707338475930813692686941770966352191359291829013543503348764638697142112316800788986984085944429851729467460967087819026745871 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 1055695658979057152373978877740640307757213287365024740904844598619039832546260158278198051010196193092221930004347705814719056289368572765237149876364686284292096) * (503394917954948974787702025289840844992262500460159655048773097333450237534647063387965226655099960847960438730405667216643837113079344160669875086004584448000000000000000000000 : Int) = (-906291279914248022187163256405116400160365496380052850341866884306038030307847883980182139467559477654942126332240710699460239408641946310858494058032016462608359139365225393573 : Int) * 1055695658979057152373978877740640307757213287365024740904844598619039832546260158278198051010196193092221930004347705814719056289368572765237149876364686284292096 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogP6) / ((1 : Rat) - (q11EdgeS000G006082E2LogY ^ 2))))) + ((q11EdgeS000G006082E2LogUp - q11EdgeS000G006082E2LogDown) / q11EdgeS000G006082E2LogDown)) + ((q11EdgeS000G006082E2LogK : Rat) * L2.lo)) = N3.frac (-906291279914248022187163256405116400160365496380052850341866884306038030307847883980182139467559477654942126332240710699460239408641946310858494058032016462608359139365225393573) (503394917954948974787702025289840844992262500460159655048773097333450237534647063387965226655099960847960438730405667216643837113079344160669875086004584448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (503394917954948974787702025289840844992262500460159655048773097333450237534647063387965226655099960847960438730405667216643837113079344160669875086004584448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1979515018710 : Int) * 503394917954948974787702025289840844992262500460159655048773097333450237534647063387965226655099960847960438730405667216643837113079344160669875086004584448000000000000000000000 ≤ (-906291279928951412755526371689513300676855936332471985438377875820339523122450769483688748790340577581771122949679792956842847351562458408448559976746058307233449475987985240667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233889296329642393492220951368320276859430938189796546362697664897390230240178367595470312513494199284923294291819636964321160317382576210504565550437873500996122215563718033408 rfl
  have hInt114 : (-906291279928951412755526371689513300676855936332471985438377875820339523122450769483688748790340577581771122949679792956842847351562458408448559976746058307233449475987985240667 : Int) * 1099511627776 < ((-1979515018710 : Int)+1) * 503394917954948974787702025289840844992262500460159655048773097333450237534647063387965226655099960847960438730405667216643837113079344160669875086004584448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269505621625306581295481073921520568132831562270363108686075432436060007294468695792494914141605761563037144438586030252322676795696767950165309535566710947003877784436281966591 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogP6) / ((1 : Rat) - (q11EdgeS000G006082E2LogY ^ 2))))) + ((q11EdgeS000G006082E2LogK : Rat) * L2.hi))) = N3.frac (-1979515018710) 1099511627776 := root129_rdn_cert (-1979515018710 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (503394917954948974787702025289840844992262500460159655048773097333450237534647063387965226655099960847960438730405667216643837113079344160669875086004584448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1979515018677 : Int)-1) * 503394917954948974787702025289840844992262500460159655048773097333450237534647063387965226655099960847960438730405667216643837113079344160669875086004584448000000000000000000000 < (-906291279914248022187163256405116400160365496380052850341866884306038030307847883980182139467559477654942126332240710699460239408641946310858494058032016462608359139365225393573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 291800819418489894471337403428951999933778142439538722967316098437769052118577711646127239425760016987432536253150138584277524499597108121485612050201923636134588143420521316351 rfl
  have hInt118 : (-906291279914248022187163256405116400160365496380052850341866884306038030307847883980182139467559477654942126332240710699460239408641946310858494058032016462608359139365225393573 : Int) * 1099511627776 ≤ (-1979515018677 : Int) * 503394917954948974787702025289840844992262500460159655048773097333450237534647063387965226655099960847960438730405667216643837113079344160669875086004584448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211594098536459080316364621860888845058484358020620932081456998895681185416069351741837987229339943860527902477255528632366312613482236039184263035802660811865411856579478683648 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogP6) / ((1 : Rat) - (q11EdgeS000G006082E2LogY ^ 2))))) + ((q11EdgeS000G006082E2LogUp - q11EdgeS000G006082E2LogDown) / q11EdgeS000G006082E2LogDown)) + ((q11EdgeS000G006082E2LogK : Rat) * L2.lo))) = N3.frac (-1979515018677) 1099511627776 := root129_rup_cert (-1979515018677 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G006082E2LogPositive.lo = N3.frac (-989757509355) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G006082E2LogPositive.hi = N3.frac (-1979515018677) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1979515018710 : Int) * 549755813888 = (-989757509355 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogP6) / ((1 : Rat) - (q11EdgeS000G006082E2LogY ^ 2))))) + ((q11EdgeS000G006082E2LogK : Rat) * L2.hi))) = q11EdgeS000G006082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1979515018677 : Int) * 1099511627776 = (-1979515018677 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G006082E2LogY * q11EdgeS000G006082E2LogP6) / ((1 : Rat) - (q11EdgeS000G006082E2LogY ^ 2))))) + ((q11EdgeS000G006082E2LogUp - q11EdgeS000G006082E2LogDown) / q11EdgeS000G006082E2LogDown)) + ((q11EdgeS000G006082E2LogK : Rat) * L2.lo))) = q11EdgeS000G006082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G006082E2LogValue : QI := ⟨((-989757509355 : Rat) / 549755813888), ((-1979515018677 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G006082E2LogValue_exact : logI q11EdgeS000G006082E2LogArgument = q11EdgeS000G006082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G006082E2LogArgument q11EdgeS000G006082E2LogK q11EdgeS000G006082E2LogPositive q11EdgeS000G006082E2LogValue q11EdgeS000G006082E2LogK_exact q11EdgeS000G006082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082E2LogArgument = N3.frac (4131196657866355821970944019883662122736481) (25001242765487248743070321215970812025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25001242765487248743070321215970812025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25001242765487248743070321215970812024999999 rfl
  have hInt7 : (0 : Int) * 25001242765487248743070321215970812025000000 < (4131196657866355821970944019883662122736481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4131196657866355821970944019883662122736480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G006082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082E2LogPositive.lo = N3.frac (-989757509355) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G006082E2LogPositive.hi = N3.frac (-1979515018677) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G006082E2LogValue.lo = N3.frac (-989757509355) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G006082E2LogValue.hi = N3.frac (-1979515018677) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-989757509355 : Int) * 549755813888 = (-989757509355 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G006082E2LogPositive.lo = q11EdgeS000G006082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1979515018677 : Int) * 1099511627776 = (-1979515018677 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G006082E2LogPositive.hi = q11EdgeS000G006082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G006082E2AtanMagnitude : Rat := ((2031732783885760149809 : Rat) / 57083734550000000000)
def q11EdgeS000G006082E2AtanReduced : Rat := ((57083734550000000000 : Rat) / 2031732783885760149809)
def q11EdgeS000G006082E2AtanRatio : Rat := ((57083734550000000000 : Rat) / 2031732783885760149809)
def q11EdgeS000G006082E2AtanDown : Rat := ((15445985415 : Rat) / 549755813888)
def q11EdgeS000G006082E2AtanUp : Rat := ((30891970831 : Rat) / 1099511627776)
def q11EdgeS000G006082E2AtanIndex : Nat := 0
theorem q11EdgeS000G006082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G006082E2AtanArgument = q11EdgeS000G006082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G006082E2AtanArgument = N3.frac (2031732783885760149809) (57083734550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt5 : (0 : Int) * 57083734550000000000 ≤ (2031732783885760149809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2031732783885760149809 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G006082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G006082E2AtanMagnitude = N3.frac (2031732783885760149809) (57083734550000000000) := rfl
  have hInt8 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2031732783885760149809 : Int) * 57083734550000000000 = (2031732783885760149809 : Int) * 57083734550000000000 := rfl
  have hBridge11 : q11EdgeS000G006082E2AtanArgument = q11EdgeS000G006082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G006082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G006082E2AtanMagnitude = q11EdgeS000G006082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G006082E2AtanMagnitude = N3.frac (2031732783885760149809) (57083734550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt5 : (1 : Int) * 57083734550000000000 < (2031732783885760149809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1974649049335760149808 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G006082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2031732783885760149809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2031732783885760149809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 57083734550000000000 * (2031732783885760149809 : Int) = (57083734550000000000 : Int) * 1 * (2031732783885760149809 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G006082E2AtanMagnitude) = N3.frac (57083734550000000000) (2031732783885760149809) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G006082E2AtanReduced = N3.frac (57083734550000000000) (2031732783885760149809) := rfl
  have hInt14 : (2031732783885760149809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2031732783885760149809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (57083734550000000000 : Int) * 2031732783885760149809 = (57083734550000000000 : Int) * 2031732783885760149809 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G006082E2AtanMagnitude) = q11EdgeS000G006082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G006082E2AtanIndex_exact : atIdx q11EdgeS000G006082E2AtanReduced = q11EdgeS000G006082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G006082E2AtanReduced = N3.frac (57083734550000000000) (2031732783885760149809) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2031732783885760149809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2031732783885760149808 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (57083734550000000000 : Int) * 8 < (1 : Int) * 2031732783885760149809 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1575062907485760149808 rfl
  have hBridge13 : q11EdgeS000G006082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G006082E2AtanIndex]
theorem q11EdgeS000G006082E2AtanRatio_exact : (q11EdgeS000G006082E2AtanReduced - (q11EdgeS000G006082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G006082E2AtanReduced * ((q11EdgeS000G006082E2AtanIndex : Rat) / 4)) = q11EdgeS000G006082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G006082E2AtanReduced = N3.frac (57083734550000000000) (2031732783885760149809) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G006082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G006082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G006082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G006082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2031732783885760149809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2031732783885760149809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((57083734550000000000 : Int) * 1 - (0 : Int) * 2031732783885760149809) * (2031732783885760149809 : Int) = (57083734550000000000 : Int) * 2031732783885760149809 * 1 := rfl
  have hBridge16 : (q11EdgeS000G006082E2AtanReduced - ((q11EdgeS000G006082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (57083734550000000000) (2031732783885760149809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2031732783885760149809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57083734550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2031732783885760149809 * 1 := rfl
  have hBridge22 : (q11EdgeS000G006082E2AtanReduced * ((q11EdgeS000G006082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G006082E2AtanReduced * ((q11EdgeS000G006082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2031732783885760149809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2031732783885760149809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (57083734550000000000 : Int) * 1 * (2031732783885760149809 : Int) = (57083734550000000000 : Int) * 2031732783885760149809 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082E2AtanReduced - ((q11EdgeS000G006082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082E2AtanReduced * ((q11EdgeS000G006082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (57083734550000000000) (2031732783885760149809) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G006082E2AtanRatio = N3.frac (57083734550000000000) (2031732783885760149809) := rfl
  have hInt35 : (2031732783885760149809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2031732783885760149809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (57083734550000000000 : Int) * 2031732783885760149809 = (57083734550000000000 : Int) * 2031732783885760149809 := rfl
  have hBridge38 : ((q11EdgeS000G006082E2AtanReduced - ((q11EdgeS000G006082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082E2AtanReduced * ((q11EdgeS000G006082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G006082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G006082E2AtanDown_exact : rdn q11EdgeS000G006082E2AtanRatio = q11EdgeS000G006082E2AtanDown := by
  have hBridge1 : q11EdgeS000G006082E2AtanRatio = N3.frac (57083734550000000000) (2031732783885760149809) := rfl
  have hInt2 : 0 < (2031732783885760149809 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (30891970830 : Int) * 2031732783885760149809 ≤ (57083734550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 449994260523941928530 rfl
  have hInt4 : (57083734550000000000 : Int) * 1099511627776 < ((30891970830 : Int)+1) * 2031732783885760149809 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1581738523361818221278 rfl
  have hBridge5 : (rdn q11EdgeS000G006082E2AtanRatio) = N3.frac (30891970830) 1099511627776 := root129_rdn_cert (30891970830 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082E2AtanDown = N3.frac (15445985415) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30891970830 : Int) * 549755813888 = (15445985415 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G006082E2AtanRatio) = q11EdgeS000G006082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G006082E2AtanUp_exact : rup q11EdgeS000G006082E2AtanRatio = q11EdgeS000G006082E2AtanUp := by
  have hBridge1 : q11EdgeS000G006082E2AtanRatio = N3.frac (57083734550000000000) (2031732783885760149809) := rfl
  have hInt2 : 0 < (2031732783885760149809 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((30891970831 : Int)-1) * 2031732783885760149809 < (57083734550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 449994260523941928529 rfl
  have hInt4 : (57083734550000000000 : Int) * 1099511627776 ≤ (30891970831 : Int) * 2031732783885760149809 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1581738523361818221279 rfl
  have hBridge5 : (rup q11EdgeS000G006082E2AtanRatio) = N3.frac (30891970831) 1099511627776 := root129_rup_cert (30891970831 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082E2AtanUp = N3.frac (30891970831) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30891970831 : Int) * 1099511627776 = (30891970831 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G006082E2AtanRatio) = q11EdgeS000G006082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G006082E2AtanH0 : Rat := ((27731716851724614345501062438319539290697183163746651850238006331972290419139973363522659357181602204819689861151322639 : Rat) / (11 * 2 ^ 390))
def q11EdgeS000G006082E2AtanH1 : Rat := ((91737246992919683247632102664777618378162320732748104789584337700380948783848778155667957069891 : Rat) / (33 * 2 ^ 312))
def q11EdgeS000G006082E2AtanH2 : Rat := ((303505716150343732485155760420099807498765755226978592517393321436441899 : Rat) / (55 * 2 ^ 234))
def q11EdgeS000G006082E2AtanH3 : Rat := ((1004165867926413587334269387715570623814313026471 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G006082E2AtanH4 : Rat := ((3322398797751266695941959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G006082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082E2AtanP1 : Rat := ((238578465440392722225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G006082E2AtanP2 : Rat := ((56919684171892664525169519038746008950625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G006082E2AtanP3 : Rat := ((13579810903081962707821953077800389859383693422744959365140625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G006082E2AtanP4 : Rat := ((3239850446228008322928406257797284805602058328169358199040105208351912613687890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G006082E2AtanP5 : Rat := ((772958547717449823307717038256068205740433864527832136367888832153499805844294536127715573861806640625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G006082E2AtanP6 : Rat := ((184411264163463751555646641462809789788461243584369182224310451678716614924385707994015260818522222290648223046426025390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G006082E2AtanH6_exact : hsum (-q11EdgeS000G006082E2AtanDown ^ 2) 6 0 = q11EdgeS000G006082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G006082E2AtanDown = N3.frac (15445985415) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15445985415 : Int) * (15445985415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238578465440392722225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanDown) = N3.frac (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082E2AtanDown ^ 2) = (q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanDown) := pow_two q11EdgeS000G006082E2AtanDown
  have hBridge8 : (q11EdgeS000G006082E2AtanDown ^ 2) = N3.frac (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082E2AtanDown ^ 2)) = N3.frac (-238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G006082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G006082E2AtanH5_exact : hsum (-q11EdgeS000G006082E2AtanDown ^ 2) 5 1 = q11EdgeS000G006082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G006082E2AtanDown = N3.frac (15445985415) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15445985415 : Int) * (15445985415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238578465440392722225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanDown) = N3.frac (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082E2AtanDown ^ 2) = (q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanDown) := pow_two q11EdgeS000G006082E2AtanDown
  have hBridge8 : (q11EdgeS000G006082E2AtanDown ^ 2) = N3.frac (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082E2AtanDown ^ 2)) = N3.frac (-238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-238578465440392722225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082E2AtanDown ^ 2)) * q11EdgeS000G006082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082E2AtanDown ^ 2)) * q11EdgeS000G006082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082E2AtanDown ^ 2)) * q11EdgeS000G006082E2AtanH6)) = q11EdgeS000G006082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082E2AtanDown ^ 2) 5 0 q11EdgeS000G006082E2AtanH6 q11EdgeS000G006082E2AtanH5 q11EdgeS000G006082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d06fa931637d0afe : q11EdgeS000G006082E2AtanH4 = N3.frac (3322398797751266695941959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G006082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082E2AtanH4_exact : hsum (-q11EdgeS000G006082E2AtanDown ^ 2) 4 2 = q11EdgeS000G006082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G006082E2AtanDown = N3.frac (15445985415) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15445985415 : Int) * (15445985415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238578465440392722225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanDown) = N3.frac (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082E2AtanDown ^ 2) = (q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanDown) := pow_two q11EdgeS000G006082E2AtanDown
  have hBridge8 : (q11EdgeS000G006082E2AtanDown ^ 2) = N3.frac (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082E2AtanDown ^ 2)) = N3.frac (-238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082E2AtanH4 = N3.frac (3322398797751266695941959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d06fa931637d0afe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-238578465440392722225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-238578465440392722225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082E2AtanDown ^ 2)) * q11EdgeS000G006082E2AtanH5) = N3.frac (-238578465440392722225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-238578465440392722225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322398797751266695941959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082E2AtanDown ^ 2)) * q11EdgeS000G006082E2AtanH5)) = N3.frac (3322398797751266695941959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322398797751266695941959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322398797751266695941959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082E2AtanDown ^ 2)) * q11EdgeS000G006082E2AtanH5)) = q11EdgeS000G006082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082E2AtanDown ^ 2) 4 1 q11EdgeS000G006082E2AtanH5 q11EdgeS000G006082E2AtanH4 q11EdgeS000G006082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6260768f6f0c7695 : q11EdgeS000G006082E2AtanH3 = N3.frac (1004165867926413587334269387715570623814313026471) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G006082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082E2AtanH3_exact : hsum (-q11EdgeS000G006082E2AtanDown ^ 2) 3 3 = q11EdgeS000G006082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G006082E2AtanDown = N3.frac (15445985415) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15445985415 : Int) * (15445985415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238578465440392722225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanDown) = N3.frac (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082E2AtanDown ^ 2) = (q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanDown) := pow_two q11EdgeS000G006082E2AtanDown
  have hBridge8 : (q11EdgeS000G006082E2AtanDown ^ 2) = N3.frac (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082E2AtanDown ^ 2)) = N3.frac (-238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082E2AtanH3 = N3.frac (1004165867926413587334269387715570623814313026471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6260768f6f0c7695
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082E2AtanH4 = N3.frac (3322398797751266695941959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d06fa931637d0afe
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-238578465440392722225 : Int) * (3322398797751266695941959 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-88072534083166990109133539553421742734370975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082E2AtanDown ^ 2)) * q11EdgeS000G006082E2AtanH4) = N3.frac (-88072534083166990109133539553421742734370975) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-88072534083166990109133539553421742734370975 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004165867926413587334269387715570623814313026471 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082E2AtanDown ^ 2)) * q11EdgeS000G006082E2AtanH4)) = N3.frac (1004165867926413587334269387715570623814313026471) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004165867926413587334269387715570623814313026471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004165867926413587334269387715570623814313026471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082E2AtanDown ^ 2)) * q11EdgeS000G006082E2AtanH4)) = q11EdgeS000G006082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082E2AtanDown ^ 2) 3 2 q11EdgeS000G006082E2AtanH4 q11EdgeS000G006082E2AtanH3 q11EdgeS000G006082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ffa191cef67358c4 : q11EdgeS000G006082E2AtanH2 = N3.frac (303505716150343732485155760420099807498765755226978592517393321436441899) (((55 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G006082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082E2AtanH2_exact : hsum (-q11EdgeS000G006082E2AtanDown ^ 2) 2 4 = q11EdgeS000G006082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G006082E2AtanDown = N3.frac (15445985415) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15445985415 : Int) * (15445985415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238578465440392722225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanDown) = N3.frac (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082E2AtanDown ^ 2) = (q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanDown) := pow_two q11EdgeS000G006082E2AtanDown
  have hBridge8 : (q11EdgeS000G006082E2AtanDown ^ 2) = N3.frac (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082E2AtanDown ^ 2)) = N3.frac (-238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082E2AtanH2 = N3.frac (303505716150343732485155760420099807498765755226978592517393321436441899) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ffa191cef67358c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082E2AtanH3 = N3.frac (1004165867926413587334269387715570623814313026471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6260768f6f0c7695
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-238578465440392722225 : Int) * (1004165867926413587334269387715570623814313026471 : Int) * (((11 * 2 ^ 234 : Nat) : Int) : Int) = (-34224621688214832394699504017862481816607909703683181951548882145425 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082E2AtanDown ^ 2)) * q11EdgeS000G006082E2AtanH3) = N3.frac (-34224621688214832394699504017862481816607909703683181951548882145425) (((11 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 234 : Nat) : Int) + (-34224621688214832394699504017862481816607909703683181951548882145425 : Int) * 5) * (((55 * 2 ^ 234 : Nat) : Int) : Int) = (303505716150343732485155760420099807498765755226978592517393321436441899 : Int) * 5 * ((11 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082E2AtanDown ^ 2)) * q11EdgeS000G006082E2AtanH3)) = N3.frac (303505716150343732485155760420099807498765755226978592517393321436441899) (((55 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (303505716150343732485155760420099807498765755226978592517393321436441899 : Int) * ((55 * 2 ^ 234 : Nat) : Int) = (303505716150343732485155760420099807498765755226978592517393321436441899 : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082E2AtanDown ^ 2)) * q11EdgeS000G006082E2AtanH3)) = q11EdgeS000G006082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082E2AtanDown ^ 2) 2 3 q11EdgeS000G006082E2AtanH3 q11EdgeS000G006082E2AtanH2 q11EdgeS000G006082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a1c4f478fe5361db : q11EdgeS000G006082E2AtanH1 = N3.frac (91737246992919683247632102664777618378162320732748104789584337700380948783848778155667957069891) (((33 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G006082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082E2AtanH1_exact : hsum (-q11EdgeS000G006082E2AtanDown ^ 2) 1 5 = q11EdgeS000G006082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G006082E2AtanDown = N3.frac (15445985415) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15445985415 : Int) * (15445985415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238578465440392722225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanDown) = N3.frac (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082E2AtanDown ^ 2) = (q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanDown) := pow_two q11EdgeS000G006082E2AtanDown
  have hBridge8 : (q11EdgeS000G006082E2AtanDown ^ 2) = N3.frac (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082E2AtanDown ^ 2)) = N3.frac (-238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082E2AtanH1 = N3.frac (91737246992919683247632102664777618378162320732748104789584337700380948783848778155667957069891) (((33 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a1c4f478fe5361db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082E2AtanH2 = N3.frac (303505716150343732485155760420099807498765755226978592517393321436441899) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ffa191cef67358c4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((11 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-238578465440392722225 : Int) * (303505716150343732485155760420099807498765755226978592517393321436441899 : Int) * (((11 * 2 ^ 312 : Nat) : Int) : Int) = (-14481985602307285092995424065108015390879737421439639692535461910018352762706826043731701055 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082E2AtanDown ^ 2)) * q11EdgeS000G006082E2AtanH2) = N3.frac (-14481985602307285092995424065108015390879737421439639692535461910018352762706826043731701055) (((11 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((33 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 312 : Nat) : Int) + (-14481985602307285092995424065108015390879737421439639692535461910018352762706826043731701055 : Int) * 3) * (((33 * 2 ^ 312 : Nat) : Int) : Int) = (91737246992919683247632102664777618378162320732748104789584337700380948783848778155667957069891 : Int) * 3 * ((11 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082E2AtanDown ^ 2)) * q11EdgeS000G006082E2AtanH2)) = N3.frac (91737246992919683247632102664777618378162320732748104789584337700380948783848778155667957069891) (((33 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((33 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt31 : (((33 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt32 : (91737246992919683247632102664777618378162320732748104789584337700380948783848778155667957069891 : Int) * ((33 * 2 ^ 312 : Nat) : Int) = (91737246992919683247632102664777618378162320732748104789584337700380948783848778155667957069891 : Int) * ((33 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082E2AtanDown ^ 2)) * q11EdgeS000G006082E2AtanH2)) = q11EdgeS000G006082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082E2AtanDown ^ 2) 1 4 q11EdgeS000G006082E2AtanH2 q11EdgeS000G006082E2AtanH1 q11EdgeS000G006082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c11f5a2a991a1124 : q11EdgeS000G006082E2AtanH0 = N3.frac (27731716851724614345501062438319539290697183163746651850238006331972290419139973363522659357181602204819689861151322639) (((11 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G006082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082E2AtanH0_exact : hsum (-q11EdgeS000G006082E2AtanDown ^ 2) 0 6 = q11EdgeS000G006082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G006082E2AtanDown = N3.frac (15445985415) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15445985415 : Int) * (15445985415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238578465440392722225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanDown) = N3.frac (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082E2AtanDown ^ 2) = (q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanDown) := pow_two q11EdgeS000G006082E2AtanDown
  have hBridge8 : (q11EdgeS000G006082E2AtanDown ^ 2) = N3.frac (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082E2AtanDown ^ 2)) = N3.frac (-238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082E2AtanH0 = N3.frac (27731716851724614345501062438319539290697183163746651850238006331972290419139973363522659357181602204819689861151322639) (((11 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c11f5a2a991a1124
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082E2AtanH1 = N3.frac (91737246992919683247632102664777618378162320732748104789584337700380948783848778155667957069891) (((33 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a1c4f478fe5361db
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((33 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt22 : (((11 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-238578465440392722225 : Int) * (91737246992919683247632102664777618378162320732748104789584337700380948783848778155667957069891 : Int) * (((11 * 2 ^ 390 : Nat) : Int) : Int) = (-7295510537099019943381792181564828078953282661022603997592224616697707994062906912984086257378406308176244024675825 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((33 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082E2AtanDown ^ 2)) * q11EdgeS000G006082E2AtanH1) = N3.frac (-7295510537099019943381792181564828078953282661022603997592224616697707994062906912984086257378406308176244024675825) (((11 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((11 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 390 : Nat) : Int) + (-7295510537099019943381792181564828078953282661022603997592224616697707994062906912984086257378406308176244024675825 : Int) * 1) * (((11 * 2 ^ 390 : Nat) : Int) : Int) = (27731716851724614345501062438319539290697183163746651850238006331972290419139973363522659357181602204819689861151322639 : Int) * 1 * ((11 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082E2AtanDown ^ 2)) * q11EdgeS000G006082E2AtanH1)) = N3.frac (27731716851724614345501062438319539290697183163746651850238006331972290419139973363522659357181602204819689861151322639) (((11 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((11 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt31 : (((11 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : (27731716851724614345501062438319539290697183163746651850238006331972290419139973363522659357181602204819689861151322639 : Int) * ((11 * 2 ^ 390 : Nat) : Int) = (27731716851724614345501062438319539290697183163746651850238006331972290419139973363522659357181602204819689861151322639 : Int) * ((11 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082E2AtanDown ^ 2)) * q11EdgeS000G006082E2AtanH1)) = q11EdgeS000G006082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082E2AtanDown ^ 2) 0 5 q11EdgeS000G006082E2AtanH1 q11EdgeS000G006082E2AtanH0 q11EdgeS000G006082E2AtanH1_exact hBridge33
theorem q11EdgeS000G006082E2AtanP0_exact : (q11EdgeS000G006082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G006082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G006082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6927863cdd2cb35d : q11EdgeS000G006082E2AtanP1 = N3.frac (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G006082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082E2AtanP1_exact : (q11EdgeS000G006082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G006082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G006082E2AtanP1 = N3.frac (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6927863cdd2cb35d
  have hBridge2 : q11EdgeS000G006082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082E2AtanDown = N3.frac (15445985415) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15445985415 : Int) * (15445985415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238578465440392722225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanDown) = N3.frac (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082E2AtanDown ^ 2) = (q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanDown) := pow_two q11EdgeS000G006082E2AtanDown
  have hBridge10 : (q11EdgeS000G006082E2AtanDown ^ 2) = N3.frac (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (238578465440392722225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238578465440392722225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082E2AtanP0 * (q11EdgeS000G006082E2AtanDown ^ 2)) = N3.frac (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (238578465440392722225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (238578465440392722225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082E2AtanP0 * (q11EdgeS000G006082E2AtanDown ^ 2)) = q11EdgeS000G006082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082E2AtanDown ^ 2) 0 q11EdgeS000G006082E2AtanP0 q11EdgeS000G006082E2AtanP1 q11EdgeS000G006082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3ea66cdedd7fc957 : q11EdgeS000G006082E2AtanP2 = N3.frac (56919684171892664525169519038746008950625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G006082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082E2AtanP2_exact : (q11EdgeS000G006082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G006082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G006082E2AtanP2 = N3.frac (56919684171892664525169519038746008950625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3ea66cdedd7fc957
  have hBridge2 : q11EdgeS000G006082E2AtanP1 = N3.frac (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6927863cdd2cb35d
  have hBridge3 : q11EdgeS000G006082E2AtanDown = N3.frac (15445985415) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15445985415 : Int) * (15445985415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238578465440392722225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanDown) = N3.frac (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082E2AtanDown ^ 2) = (q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanDown) := pow_two q11EdgeS000G006082E2AtanDown
  have hBridge10 : (q11EdgeS000G006082E2AtanDown ^ 2) = N3.frac (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (238578465440392722225 : Int) * (238578465440392722225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (56919684171892664525169519038746008950625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082E2AtanP1 * (q11EdgeS000G006082E2AtanDown ^ 2)) = N3.frac (56919684171892664525169519038746008950625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56919684171892664525169519038746008950625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (56919684171892664525169519038746008950625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082E2AtanP1 * (q11EdgeS000G006082E2AtanDown ^ 2)) = q11EdgeS000G006082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082E2AtanDown ^ 2) 1 q11EdgeS000G006082E2AtanP1 q11EdgeS000G006082E2AtanP2 q11EdgeS000G006082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cface70aa71ddcfd : q11EdgeS000G006082E2AtanP3 = N3.frac (13579810903081962707821953077800389859383693422744959365140625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G006082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082E2AtanP3_exact : (q11EdgeS000G006082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G006082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G006082E2AtanP3 = N3.frac (13579810903081962707821953077800389859383693422744959365140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cface70aa71ddcfd
  have hBridge2 : q11EdgeS000G006082E2AtanP2 = N3.frac (56919684171892664525169519038746008950625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3ea66cdedd7fc957
  have hBridge3 : q11EdgeS000G006082E2AtanDown = N3.frac (15445985415) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15445985415 : Int) * (15445985415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238578465440392722225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanDown) = N3.frac (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082E2AtanDown ^ 2) = (q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanDown) := pow_two q11EdgeS000G006082E2AtanDown
  have hBridge10 : (q11EdgeS000G006082E2AtanDown ^ 2) = N3.frac (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56919684171892664525169519038746008950625 : Int) * (238578465440392722225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (13579810903081962707821953077800389859383693422744959365140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082E2AtanP2 * (q11EdgeS000G006082E2AtanDown ^ 2)) = N3.frac (13579810903081962707821953077800389859383693422744959365140625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13579810903081962707821953077800389859383693422744959365140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (13579810903081962707821953077800389859383693422744959365140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082E2AtanP2 * (q11EdgeS000G006082E2AtanDown ^ 2)) = q11EdgeS000G006082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082E2AtanDown ^ 2) 2 q11EdgeS000G006082E2AtanP2 q11EdgeS000G006082E2AtanP3 q11EdgeS000G006082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_276628c1b871643c : q11EdgeS000G006082E2AtanP4 = N3.frac (3239850446228008322928406257797284805602058328169358199040105208351912613687890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G006082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082E2AtanP4_exact : (q11EdgeS000G006082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G006082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G006082E2AtanP4 = N3.frac (3239850446228008322928406257797284805602058328169358199040105208351912613687890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_276628c1b871643c
  have hBridge2 : q11EdgeS000G006082E2AtanP3 = N3.frac (13579810903081962707821953077800389859383693422744959365140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cface70aa71ddcfd
  have hBridge3 : q11EdgeS000G006082E2AtanDown = N3.frac (15445985415) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15445985415 : Int) * (15445985415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238578465440392722225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanDown) = N3.frac (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082E2AtanDown ^ 2) = (q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanDown) := pow_two q11EdgeS000G006082E2AtanDown
  have hBridge10 : (q11EdgeS000G006082E2AtanDown ^ 2) = N3.frac (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13579810903081962707821953077800389859383693422744959365140625 : Int) * (238578465440392722225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3239850446228008322928406257797284805602058328169358199040105208351912613687890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082E2AtanP3 * (q11EdgeS000G006082E2AtanDown ^ 2)) = N3.frac (3239850446228008322928406257797284805602058328169358199040105208351912613687890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3239850446228008322928406257797284805602058328169358199040105208351912613687890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3239850446228008322928406257797284805602058328169358199040105208351912613687890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082E2AtanP3 * (q11EdgeS000G006082E2AtanDown ^ 2)) = q11EdgeS000G006082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082E2AtanDown ^ 2) 3 q11EdgeS000G006082E2AtanP3 q11EdgeS000G006082E2AtanP4 q11EdgeS000G006082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1607d11101bc819f : q11EdgeS000G006082E2AtanP5 = N3.frac (772958547717449823307717038256068205740433864527832136367888832153499805844294536127715573861806640625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G006082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082E2AtanP5_exact : (q11EdgeS000G006082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G006082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G006082E2AtanP5 = N3.frac (772958547717449823307717038256068205740433864527832136367888832153499805844294536127715573861806640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1607d11101bc819f
  have hBridge2 : q11EdgeS000G006082E2AtanP4 = N3.frac (3239850446228008322928406257797284805602058328169358199040105208351912613687890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_276628c1b871643c
  have hBridge3 : q11EdgeS000G006082E2AtanDown = N3.frac (15445985415) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15445985415 : Int) * (15445985415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238578465440392722225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanDown) = N3.frac (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082E2AtanDown ^ 2) = (q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanDown) := pow_two q11EdgeS000G006082E2AtanDown
  have hBridge10 : (q11EdgeS000G006082E2AtanDown ^ 2) = N3.frac (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3239850446228008322928406257797284805602058328169358199040105208351912613687890625 : Int) * (238578465440392722225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (772958547717449823307717038256068205740433864527832136367888832153499805844294536127715573861806640625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082E2AtanP4 * (q11EdgeS000G006082E2AtanDown ^ 2)) = N3.frac (772958547717449823307717038256068205740433864527832136367888832153499805844294536127715573861806640625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (772958547717449823307717038256068205740433864527832136367888832153499805844294536127715573861806640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (772958547717449823307717038256068205740433864527832136367888832153499805844294536127715573861806640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082E2AtanP4 * (q11EdgeS000G006082E2AtanDown ^ 2)) = q11EdgeS000G006082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082E2AtanDown ^ 2) 4 q11EdgeS000G006082E2AtanP4 q11EdgeS000G006082E2AtanP5 q11EdgeS000G006082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a9791fb7713bd8d0 : q11EdgeS000G006082E2AtanP6 = N3.frac (184411264163463751555646641462809789788461243584369182224310451678716614924385707994015260818522222290648223046426025390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G006082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082E2AtanP6_exact : (q11EdgeS000G006082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G006082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G006082E2AtanP6 = N3.frac (184411264163463751555646641462809789788461243584369182224310451678716614924385707994015260818522222290648223046426025390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a9791fb7713bd8d0
  have hBridge2 : q11EdgeS000G006082E2AtanP5 = N3.frac (772958547717449823307717038256068205740433864527832136367888832153499805844294536127715573861806640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1607d11101bc819f
  have hBridge3 : q11EdgeS000G006082E2AtanDown = N3.frac (15445985415) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15445985415 : Int) * (15445985415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (238578465440392722225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanDown) = N3.frac (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082E2AtanDown ^ 2) = (q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanDown) := pow_two q11EdgeS000G006082E2AtanDown
  have hBridge10 : (q11EdgeS000G006082E2AtanDown ^ 2) = N3.frac (238578465440392722225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (772958547717449823307717038256068205740433864527832136367888832153499805844294536127715573861806640625 : Int) * (238578465440392722225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (184411264163463751555646641462809789788461243584369182224310451678716614924385707994015260818522222290648223046426025390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082E2AtanP5 * (q11EdgeS000G006082E2AtanDown ^ 2)) = N3.frac (184411264163463751555646641462809789788461243584369182224310451678716614924385707994015260818522222290648223046426025390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (184411264163463751555646641462809789788461243584369182224310451678716614924385707994015260818522222290648223046426025390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (184411264163463751555646641462809789788461243584369182224310451678716614924385707994015260818522222290648223046426025390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082E2AtanP5 * (q11EdgeS000G006082E2AtanDown ^ 2)) = q11EdgeS000G006082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082E2AtanDown ^ 2) 5 q11EdgeS000G006082E2AtanP5 q11EdgeS000G006082E2AtanP6 q11EdgeS000G006082E2AtanP5_exact hBridge19
def q11EdgeS000G006082E2AtanSeries : QI := ⟨((1682966191970393377603864421952643678928574635305704693531806274809996158852224143813318365434806101179300448900785133961840406744368132540873271675330195 : Rat) / (143 * 2 ^ 507)), ((1682966192024886791081469329075338606065956085521057042452446280891335846983058745290026581006443640260836965803655180236335264025112553632462393354871149 : Rat) / (143 * 2 ^ 507))⟩
def q11EdgeS000G006082E2AtanShifted : QI := ⟨((1682966191970393377603864421952643678928574635305704693531806274809996158852224143813318365434806101179300448900785133961840406744368132540873271675330195 : Rat) / (143 * 2 ^ 507)), ((1682966192024886791081469329075338606065956085521057042452446280891335846983058745290026581006443640260836965803655180236335264025112553632462393354871149 : Rat) / (143 * 2 ^ 507))⟩
def q11EdgeS000G006082E2AtanPositive : QI := ⟨((8815106304695976115385611702149702515362602668306179054418848673399722134289440158230208514997338813666928819035454577210032080883615471893451985624356562468713638444067 : Rat) / (13637542724609375 * 2 ^ 507)), ((8815106304701173012298871743916570136887507736824723654269647002384478697253340288262258302577694777788218396114515779711037635713413094458755090501696915974061903791069 : Rat) / (13637542724609375 * 2 ^ 507))⟩
def q11EdgeS000G006082E2AtanValue : QI := ⟨((1696224980103 : Rat) / 1099511627776), ((1696224980105 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_47626f825d9d1c24 : q11EdgeS000G006082E2AtanSeries.lo = N3.frac (1682966191970393377603864421952643678928574635305704693531806274809996158852224143813318365434806101179300448900785133961840406744368132540873271675330195) (((143 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G006082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aad395bf5748ea15 : q11EdgeS000G006082E2AtanSeries.hi = N3.frac (1682966192024886791081469329075338606065956085521057042452446280891335846983058745290026581006443640260836965803655180236335264025112553632462393354871149) (((143 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G006082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082E2AtanSeries_exact : atser q11EdgeS000G006082E2AtanRatio = q11EdgeS000G006082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G006082E2AtanRatio q11EdgeS000G006082E2AtanDown q11EdgeS000G006082E2AtanUp q11EdgeS000G006082E2AtanH0 q11EdgeS000G006082E2AtanP6 q11EdgeS000G006082E2AtanSeries
    q11EdgeS000G006082E2AtanDown_exact q11EdgeS000G006082E2AtanUp_exact q11EdgeS000G006082E2AtanH0_exact q11EdgeS000G006082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082E2AtanDown = N3.frac (15445985415) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G006082E2AtanUp = N3.frac (30891970831) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G006082E2AtanH0 = N3.frac (27731716851724614345501062438319539290697183163746651850238006331972290419139973363522659357181602204819689861151322639) (((11 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c11f5a2a991a1124
  have hBridge7 : q11EdgeS000G006082E2AtanP6 = N3.frac (184411264163463751555646641462809789788461243584369182224310451678716614924385707994015260818522222290648223046426025390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a9791fb7713bd8d0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (15445985415 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15445985415 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G006082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((11 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (((11 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt15 : (15445985415 : Int) * (27731716851724614345501062438319539290697183163746651850238006331972290419139973363522659357181602204819689861151322639 : Int) * (((11 * 2 ^ 429 : Nat) : Int) : Int) = (428343694024648110777109181289287940993628136328814341233859010082321645998180265416459489453040303161976772300166704589953310185 : Int) * 549755813888 * ((11 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanH0) = N3.frac (428343694024648110777109181289287940993628136328814341233859010082321645998180265416459489453040303161976772300166704589953310185) (((11 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15445985415 : Int) * (184411264163463751555646641462809789788461243584369182224310451678716614924385707994015260818522222290648223046426025390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2848413696630573282409701584928294277991788303696928710612176495061519100040232973510008625890315207354740344070763256060013427734375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanP6) = N3.frac (2848413696630573282409701584928294277991788303696928710612176495061519100040232973510008625890315207354740344070763256060013427734375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2848413696630573282409701584928294277991788303696928710612176495061519100040232973510008625890315207354740344070763256060013427734375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2848413696630573282409701584928294277991788303696928710612176495061519100040232973510008625890315207354740344070763256060013427734375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanP6) / (13 : Rat)) = N3.frac (2848413696630573282409701584928294277991788303696928710612176495061519100040232973510008625890315207354740344070763256060013427734375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((11 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : ((428343694024648110777109181289287940993628136328814341233859010082321645998180265416459489453040303161976772300166704589953310185 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2848413696630573282409701584928294277991788303696928710612176495061519100040232973510008625890315207354740344070763256060013427734375 : Int) * ((11 * 2 ^ 429 : Nat) : Int)) * (((143 * 2 ^ 507 : Nat) : Int) : Int) = (1682966191970393377603864421952643678928574635305704693531806274809996158852224143813318365434806101179300448900785133961840406744368132540873271675330195 : Int) * ((11 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanH0) - ((q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanP6) / (13 : Rat))) = N3.frac (1682966191970393377603864421952643678928574635305704693531806274809996158852224143813318365434806101179300448900785133961840406744368132540873271675330195) (((143 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((11 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt37 : ((428343694024648110777109181289287940993628136328814341233859010082321645998180265416459489453040303161976772300166704589953310185 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2848413696630573282409701584928294277991788303696928710612176495061519100040232973510008625890315207354740344070763256060013427734375 : Int) * ((11 * 2 ^ 429 : Nat) : Int)) * (((143 * 2 ^ 507 : Nat) : Int) : Int) = (1682966191970393377666529523278516291141588070174127167647625617491328590485692026704671785635691226596520638670372068523644694313924924174193567085486445 : Int) * ((11 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanH0) + ((q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanP6) / (13 : Rat))) = N3.frac (1682966191970393377666529523278516291141588070174127167647625617491328590485692026704671785635691226596520638670372068523644694313924924174193567085486445) (((143 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30891970831 : Int) * 549755813888 - (15445985415 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G006082E2AtanUp - q11EdgeS000G006082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt47 : ((1682966191970393377666529523278516291141588070174127167647625617491328590485692026704671785635691226596520638670372068523644694313924924174193567085486445 : Int) * 1099511627776 + (1 : Int) * ((143 * 2 ^ 507 : Nat) : Int)) * (((143 * 2 ^ 507 : Nat) : Int) : Int) = (1682966192024886791081469329075338606065956085521057042452446280891335846983058745290026581006443640260836965803655180236335264025112553632462393354871149 : Int) * ((143 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanH0) + ((q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G006082E2AtanUp - q11EdgeS000G006082E2AtanDown)) = N3.frac (1682966192024886791081469329075338606065956085521057042452446280891335846983058745290026581006443640260836965803655180236335264025112553632462393354871149) (((143 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G006082E2AtanSeries.lo = N3.frac (1682966191970393377603864421952643678928574635305704693531806274809996158852224143813318365434806101179300448900785133961840406744368132540873271675330195) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_47626f825d9d1c24
  have hBridge52 : q11EdgeS000G006082E2AtanSeries.hi = N3.frac (1682966192024886791081469329075338606065956085521057042452446280891335846983058745290026581006443640260836965803655180236335264025112553632462393354871149) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aad395bf5748ea15
  have hInt53 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt54 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt55 : (1682966191970393377603864421952643678928574635305704693531806274809996158852224143813318365434806101179300448900785133961840406744368132540873271675330195 : Int) * ((143 * 2 ^ 507 : Nat) : Int) = (1682966191970393377603864421952643678928574635305704693531806274809996158852224143813318365434806101179300448900785133961840406744368132540873271675330195 : Int) * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanH0) - ((q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanP6) / (13 : Rat))) = q11EdgeS000G006082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt58 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt59 : (1682966192024886791081469329075338606065956085521057042452446280891335846983058745290026581006443640260836965803655180236335264025112553632462393354871149 : Int) * ((143 * 2 ^ 507 : Nat) : Int) = (1682966192024886791081469329075338606065956085521057042452446280891335846983058745290026581006443640260836965803655180236335264025112553632462393354871149 : Int) * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanH0) + ((q11EdgeS000G006082E2AtanDown * q11EdgeS000G006082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G006082E2AtanUp - q11EdgeS000G006082E2AtanDown)) = q11EdgeS000G006082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_48541dead3342aa2 : q11EdgeS000G006082E2AtanShifted.lo = N3.frac (1682966191970393377603864421952643678928574635305704693531806274809996158852224143813318365434806101179300448900785133961840406744368132540873271675330195) (((143 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G006082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ccba0493867079d9 : q11EdgeS000G006082E2AtanShifted.hi = N3.frac (1682966192024886791081469329075338606065956085521057042452446280891335846983058745290026581006443640260836965803655180236335264025112553632462393354871149) (((143 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G006082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082E2AtanShifted_exact : atanS q11EdgeS000G006082E2AtanReduced = q11EdgeS000G006082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G006082E2AtanReduced q11EdgeS000G006082E2AtanRatio q11EdgeS000G006082E2AtanIndex q11EdgeS000G006082E2AtanSeries q11EdgeS000G006082E2AtanShifted
    q11EdgeS000G006082E2AtanIndex_exact q11EdgeS000G006082E2AtanRatio_exact q11EdgeS000G006082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082E2AtanSeries.lo = N3.frac (1682966191970393377603864421952643678928574635305704693531806274809996158852224143813318365434806101179300448900785133961840406744368132540873271675330195) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_47626f825d9d1c24
  have hBridge5 : q11EdgeS000G006082E2AtanSeries.hi = N3.frac (1682966192024886791081469329075338606065956085521057042452446280891335846983058745290026581006443640260836965803655180236335264025112553632462393354871149) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aad395bf5748ea15
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt8 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt9 : ((0 : Int) * ((143 * 2 ^ 507 : Nat) : Int) + (1682966191970393377603864421952643678928574635305704693531806274809996158852224143813318365434806101179300448900785133961840406744368132540873271675330195 : Int) * 1) * (((143 * 2 ^ 507 : Nat) : Int) : Int) = (1682966191970393377603864421952643678928574635305704693531806274809996158852224143813318365434806101179300448900785133961840406744368132540873271675330195 : Int) * 1 * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G006082E2AtanSeries.lo) = N3.frac (1682966191970393377603864421952643678928574635305704693531806274809996158852224143813318365434806101179300448900785133961840406744368132540873271675330195) (((143 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt13 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt14 : ((0 : Int) * ((143 * 2 ^ 507 : Nat) : Int) + (1682966192024886791081469329075338606065956085521057042452446280891335846983058745290026581006443640260836965803655180236335264025112553632462393354871149 : Int) * 1) * (((143 * 2 ^ 507 : Nat) : Int) : Int) = (1682966192024886791081469329075338606065956085521057042452446280891335846983058745290026581006443640260836965803655180236335264025112553632462393354871149 : Int) * 1 * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G006082E2AtanSeries.hi) = N3.frac (1682966192024886791081469329075338606065956085521057042452446280891335846983058745290026581006443640260836965803655180236335264025112553632462393354871149) (((143 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G006082E2AtanShifted.lo = N3.frac (1682966191970393377603864421952643678928574635305704693531806274809996158852224143813318365434806101179300448900785133961840406744368132540873271675330195) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_48541dead3342aa2
  have hBridge17 : q11EdgeS000G006082E2AtanShifted.hi = N3.frac (1682966192024886791081469329075338606065956085521057042452446280891335846983058745290026581006443640260836965803655180236335264025112553632462393354871149) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ccba0493867079d9
  have hInt18 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt19 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt20 : (1682966191970393377603864421952643678928574635305704693531806274809996158852224143813318365434806101179300448900785133961840406744368132540873271675330195 : Int) * ((143 * 2 ^ 507 : Nat) : Int) = (1682966191970393377603864421952643678928574635305704693531806274809996158852224143813318365434806101179300448900785133961840406744368132540873271675330195 : Int) * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G006082E2AtanSeries.lo) = q11EdgeS000G006082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt23 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt24 : (1682966192024886791081469329075338606065956085521057042452446280891335846983058745290026581006443640260836965803655180236335264025112553632462393354871149 : Int) * ((143 * 2 ^ 507 : Nat) : Int) = (1682966192024886791081469329075338606065956085521057042452446280891335846983058745290026581006443640260836965803655180236335264025112553632462393354871149 : Int) * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G006082E2AtanSeries.hi) = q11EdgeS000G006082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G006082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d150107bbdee3291 : q11EdgeS000G006082E2AtanPositive.lo = N3.frac (8815106304695976115385611702149702515362602668306179054418848673399722134289440158230208514997338813666928819035454577210032080883615471893451985624356562468713638444067) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G006082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eaf868c9eba9ba9c : q11EdgeS000G006082E2AtanPositive.hi = N3.frac (8815106304701173012298871743916570136887507736824723654269647002384478697253340288262258302577694777788218396114515779711037635713413094458755090501696915974061903791069) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G006082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082E2AtanPositive_exact : atanP q11EdgeS000G006082E2AtanMagnitude = q11EdgeS000G006082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G006082E2AtanMagnitude q11EdgeS000G006082E2AtanReduced q11EdgeS000G006082E2AtanShifted q11EdgeS000G006082E2AtanPositive
    q11EdgeS000G006082E2AtanReduced_exact q11EdgeS000G006082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082E2AtanMagnitude = N3.frac (2031732783885760149809) (57083734550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt7 : (1 : Int) * 57083734550000000000 < (2031732783885760149809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1974649049335760149808 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G006082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G006082E2AtanShifted.lo = N3.frac (1682966191970393377603864421952643678928574635305704693531806274809996158852224143813318365434806101179300448900785133961840406744368132540873271675330195) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_48541dead3342aa2
  have hBridge24 : q11EdgeS000G006082E2AtanShifted.hi = N3.frac (1682966192024886791081469329075338606065956085521057042452446280891335846983058745290026581006443640260836965803655180236335264025112553632462393354871149) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ccba0493867079d9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((143 * 2 ^ 507 : Nat) : Int) - (1682966192024886791081469329075338606065956085521057042452446280891335846983058745290026581006443640260836965803655180236335264025112553632462393354871149 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8815106304695976115385611702149702515362602668306179054418848673399722134289440158230208514997338813666928819035454577210032080883615471893451985624356562468713638444067 : Int) * 100000000000000000000 * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082E2AtanShifted.hi) = N3.frac (8815106304695976115385611702149702515362602668306179054418848673399722134289440158230208514997338813666928819035454577210032080883615471893451985624356562468713638444067) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt42 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((143 * 2 ^ 507 : Nat) : Int) - (1682966191970393377603864421952643678928574635305704693531806274809996158852224143813318365434806101179300448900785133961840406744368132540873271675330195 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8815106304701173012298871743916570136887507736824723654269647002384478697253340288262258302577694777788218396114515779711037635713413094458755090501696915974061903791069 : Int) * 200000000000000000000 * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082E2AtanShifted.lo) = N3.frac (8815106304701173012298871743916570136887507736824723654269647002384478697253340288262258302577694777788218396114515779711037635713413094458755090501696915974061903791069) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G006082E2AtanPositive.lo = N3.frac (8815106304695976115385611702149702515362602668306179054418848673399722134289440158230208514997338813666928819035454577210032080883615471893451985624356562468713638444067) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d150107bbdee3291
  have hBridge46 : q11EdgeS000G006082E2AtanPositive.hi = N3.frac (8815106304701173012298871743916570136887507736824723654269647002384478697253340288262258302577694777788218396114515779711037635713413094458755090501696915974061903791069) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eaf868c9eba9ba9c
  have hInt47 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (8815106304695976115385611702149702515362602668306179054418848673399722134289440158230208514997338813666928819035454577210032080883615471893451985624356562468713638444067 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8815106304695976115385611702149702515362602668306179054418848673399722134289440158230208514997338813666928819035454577210032080883615471893451985624356562468713638444067 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082E2AtanShifted.hi) = q11EdgeS000G006082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (8815106304701173012298871743916570136887507736824723654269647002384478697253340288262258302577694777788218396114515779711037635713413094458755090501696915974061903791069 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8815106304701173012298871743916570136887507736824723654269647002384478697253340288262258302577694777788218396114515779711037635713413094458755090501696915974061903791069 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082E2AtanShifted.lo) = q11EdgeS000G006082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G006082E2AtanValue_exact : atanI q11EdgeS000G006082E2AtanArgument = q11EdgeS000G006082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G006082E2AtanArgument q11EdgeS000G006082E2AtanMagnitude q11EdgeS000G006082E2AtanPositive q11EdgeS000G006082E2AtanValue
    q11EdgeS000G006082E2AtanMagnitude_exact q11EdgeS000G006082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082E2AtanArgument = N3.frac (2031732783885760149809) (57083734550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt7 : (0 : Int) * 57083734550000000000 ≤ (2031732783885760149809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2031732783885760149809 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G006082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082E2AtanPositive.lo = N3.frac (8815106304695976115385611702149702515362602668306179054418848673399722134289440158230208514997338813666928819035454577210032080883615471893451985624356562468713638444067) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d150107bbdee3291
  have hBridge10 : q11EdgeS000G006082E2AtanPositive.hi = N3.frac (8815106304701173012298871743916570136887507736824723654269647002384478697253340288262258302577694777788218396114515779711037635713413094458755090501696915974061903791069) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eaf868c9eba9ba9c
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1696224980103 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) ≤ (8815106304695976115385611702149702515362602668306179054418848673399722134289440158230208514997338813666928819035454577210032080883615471893451985624356562468713638444067 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2941585038583169676290594260159197062101917761789512466971037533103922726970784462857371757570984725941618115440254186359699585027259218306904251111961678447639099604992 rfl
  have hInt13 : (8815106304695976115385611702149702515362602668306179054418848673399722134289440158230208514997338813666928819035454577210032080883615471893451985624356562468713638444067 : Int) * 1099511627776 < ((1696224980103 : Int)+1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2772463507915222504030281309254214543940316278544450727561563365794357703764914528210836533476430978069329099284368496188128389656110059117729287038438321552360900395007 rfl
  have hBridge14 : (rdn q11EdgeS000G006082E2AtanPositive.lo) = N3.frac (1696224980103) 1099511627776 := root129_rdn_cert (1696224980103 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1696224980105 : Int)-1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) < (8815106304701173012298871743916570136887507736824723654269647002384478697253340288262258302577694777788218396114515779711037635713413094458755090501696915974061903791069 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2941585076567395897836084338303652666757469545861386707568886669742509393272210464141377979032525412391873108524211371540674225775175643393607613198300431907781601132543 rfl
  have hInt17 : (8815106304701173012298871743916570136887507736824723654269647002384478697253340288262258302577694777788218396114515779711037635713413094458755090501696915974061903791069 : Int) * 1099511627776 ≤ (1696224980105 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2772463469930996282484791231109758939284764494472576486963714229155771037463488526926830312014890291619074106200411311007153748908193634031025924952099568092218398867456 rfl
  have hBridge18 : (rup q11EdgeS000G006082E2AtanPositive.hi) = N3.frac (1696224980105) 1099511627776 := root129_rup_cert (1696224980105 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G006082E2AtanValue.lo = N3.frac (1696224980103) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G006082E2AtanValue.hi = N3.frac (1696224980105) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1696224980103 : Int) * 1099511627776 = (1696224980103 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G006082E2AtanPositive.lo) = q11EdgeS000G006082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1696224980105 : Int) * 1099511627776 = (1696224980105 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G006082E2AtanPositive.hi) = q11EdgeS000G006082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G006082E2 : EV := ⟨⟨((-414790664755 : Rat) / 549755813888), ((-414790664751 : Rat) / 549755813888)⟩, ⟨((-989757509355 : Rat) / 1099511627776), ((-1979515018677 : Rat) / 2199023255552)⟩, ⟨((1696224980103 : Rat) / 1099511627776), ((1696224980105 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G006082E2AtU_exact : edge q11EdgeS000G006082E2U q11EdgeS000G006082Y = q11EdgeS000G006082E2 := by
  refine q11Edge082_exact q11EdgeS000G006082E2U q11EdgeS000G006082Y q11EdgeS000G006082E2LogArgument q11EdgeS000G006082E2AtanArgument q11EdgeS000G006082E2LogValue q11EdgeS000G006082E2AtanValue q11EdgeS000G006082E2
    q11EdgeS000G006082E2LogArgument_exact q11EdgeS000G006082E2AtanArgument_exact q11EdgeS000G006082E2LogValue_exact q11EdgeS000G006082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082E2U = N3.frac (2031732783885760149809) (5000124275004297205000) := rfl
  have hBridge5 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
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
  have hInt17 : 0 < (5000124275004297205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000124275004297204999 rfl
  have hInt18 : (0 : Int) * 5000124275004297205000 ≤ (2031732783885760149809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2031732783885760149809 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G006082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000024855000859441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000024855000859440 rfl
  have hInt22 : (0 : Int) * 1000024855000859441 ≤ (11416746910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11416746910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G006082E2LogValue.lo = N3.frac (-989757509355) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G006082E2LogValue.hi = N3.frac (-1979515018677) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-989757509355 : Int) * (1099511627776 : Int) = (-989757509355 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082E2LogValue.lo) = N3.frac (-989757509355) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1979515018677 : Int) * (2199023255552 : Int) = (-1979515018677 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082E2LogValue.hi) = N3.frac (-1979515018677) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G006082E2AtanValue.lo = N3.frac (1696224980103) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G006082E2AtanValue.hi = N3.frac (1696224980105) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-989757509355 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2089269137131 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2089269137131) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5497694780692266689264437166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2031732783885760149809 : Int) * (-2089269137131 : Int) * (5497694780692266689264437166080000 : Int) = (-4244836600269766609469474724457979 : Int) * 5000124275004297205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082E2LogValue.lo) - (1 : Rat))) = N3.frac (-4244836600269766609469474724457979) (5497694780692266689264437166080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11416746910000000 : Int) * (1696224980103 : Int) * (8590148094831666701975683072 : Int) = (151291963283247943216640625 : Int) * 1000024855000859441 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G006082Y * q11EdgeS000G006082E2AtanValue.lo) = N3.frac (151291963283247943216640625) (8590148094831666701975683072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5497694780692266689264437166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5497694780692266689264437166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4244836600269766609469474724457979 : Int) * 8590148094831666701975683072 + (151291963283247943216640625 : Int) * 5497694780692266689264437166080000) * (5497694780692266689264437166080000 : Int) = (-4148009743768487925810824724457979 : Int) * 5497694780692266689264437166080000 * 8590148094831666701975683072 := rfl
  have hBridge57 : ((q11EdgeS000G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082E2AtanValue.lo)) = N3.frac (-4148009743768487925810824724457979) (5497694780692266689264437166080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1979515018677 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4178538274229 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4178538274229) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10995389561384533378528874332160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2031732783885760149809 : Int) * (-4178538274229 : Int) * (10995389561384533378528874332160000 : Int) = (-8489673200472486037070719363972261 : Int) * 5000124275004297205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082E2LogValue.hi) - (1 : Rat))) = N3.frac (-8489673200472486037070719363972261) (10995389561384533378528874332160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11416746910000000 : Int) * (1696224980105 : Int) * (8590148094831666701975683072 : Int) = (151291963283426329887109375 : Int) * 1000024855000859441 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G006082Y * q11EdgeS000G006082E2AtanValue.hi) = N3.frac (151291963283426329887109375) (8590148094831666701975683072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10995389561384533378528874332160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10995389561384533378528874332160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8489673200472486037070719363972261 : Int) * 8590148094831666701975683072 + (151291963283426329887109375 : Int) * 10995389561384533378528874332160000) * (10995389561384533378528874332160000 : Int) = (-8296019487469700334815219363972261 : Int) * 10995389561384533378528874332160000 * 8590148094831666701975683072 := rfl
  have hBridge77 : ((q11EdgeS000G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082E2AtanValue.hi)) = N3.frac (-8296019487469700334815219363972261) (10995389561384533378528874332160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5497694780692266689264437166080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-829581329510 : Int) * 5497694780692266689264437166080000 ≤ (-4148009743768487925810824724457979 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5279646453016010768683905419575296 rfl
  have hInt80 : (-4148009743768487925810824724457979 : Int) * 1099511627776 < ((-829581329510 : Int)+1) * 5497694780692266689264437166080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218048327676255920580531746504703 rfl
  have hBridge81 : (rdn ((q11EdgeS000G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082E2AtanValue.lo))) = N3.frac (-829581329510) 1099511627776 := root129_rdn_cert (-829581329510 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10995389561384533378528874332160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-829581329502 : Int)-1) * 10995389561384533378528874332160000 < (-8296019487469700334815219363972261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7561778969649875687647928295358463 rfl
  have hInt84 : (-8296019487469700334815219363972261 : Int) * 1099511627776 ≤ (-829581329502 : Int) * 10995389561384533378528874332160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3433610591734657690880946036801536 rfl
  have hBridge85 : (rup ((q11EdgeS000G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082E2AtanValue.hi))) = N3.frac (-829581329502) 1099511627776 := root129_rup_cert (-829581329502 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G006082E2.g.lo = N3.frac (-414790664755) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-829581329510 : Int) * 549755813888 = (-414790664755 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082E2AtanValue.lo))) = q11EdgeS000G006082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G006082E2.g.hi = N3.frac (-414790664751) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-829581329502 : Int) * 549755813888 = (-414790664751 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G006082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082E2AtanValue.hi))) = q11EdgeS000G006082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G006082E2.l.lo = N3.frac (-989757509355) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-989757509355 : Int) * 1099511627776 = (-989757509355 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082E2LogValue.lo) = q11EdgeS000G006082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G006082E2.l.hi = N3.frac (-1979515018677) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1979515018677 : Int) * 2199023255552 = (-1979515018677 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082E2LogValue.hi) = q11EdgeS000G006082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G006082E2.a.lo = N3.frac (1696224980103) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1696224980103 : Int) * 1099511627776 = (1696224980103 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G006082E2AtanValue.lo = q11EdgeS000G006082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G006082E2.a.hi = N3.frac (1696224980105) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1696224980105 : Int) * 1099511627776 = (1696224980105 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G006082E2AtanValue.hi = q11EdgeS000G006082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G006082E2_exact : edge (q11EdgeS000G006082X - 2) q11EdgeS000G006082Y = q11EdgeS000G006082E2 := by
  rw [q11EdgeS000G006082E2U_exact]
  exact q11EdgeS000G006082E2AtU_exact

end Li2Lean.P0.Q11Data
end
