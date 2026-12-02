/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G020.Coordinates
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
def q11EdgeS004G020082P05U : Rat := ((3440123273983305101957 : Rat) / 2878830204854364902500)
def q11EdgeS004G020082P05LogArgument : Rat := ((16801006833393551524371341014056666165229849 : Rat) / 8287663348381824589838969606623834506250000)
def q11EdgeS004G020082P05AtanArgument : Rat := ((3440123273983305101957 : Rat) / 2228577728775000000000)
theorem q11EdgeS004G020082P05U_exact : q11EdgeS004G020082X - pinnedEdge 5 = q11EdgeS004G020082P05U := by
  have hBridge1 : q11EdgeS004G020082X = N3.frac (11918199406461748783289) (5757660409708729805000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5757660409708729805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2878830204854364902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11918199406461748783289 : Int) * 32 - (28 : Int) * 5757660409708729805000) * (2878830204854364902500 : Int) = (3440123273983305101957 : Int) * 5757660409708729805000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G020082X - pinnedEdge 5) = N3.frac (3440123273983305101957) (2878830204854364902500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G020082P05U = N3.frac (3440123273983305101957) (2878830204854364902500) := rfl
  have hInt9 : (2878830204854364902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2878830204854364902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3440123273983305101957 : Int) * 2878830204854364902500 = (3440123273983305101957 : Int) * 2878830204854364902500 := rfl
  have hBridge12 : (q11EdgeS004G020082X - pinnedEdge 5) = q11EdgeS004G020082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G020082P05LogArgument_exact : q11EdgeS004G020082P05U ^ 2 + q11EdgeS004G020082Y ^ 2 = q11EdgeS004G020082P05LogArgument := by
  have hBridge1 : q11EdgeS004G020082P05U = N3.frac (3440123273983305101957) (2878830204854364902500) := rfl
  have hInt2 : (2878830204854364902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2878830204854364902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (8287663348381824589838969606623834506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3440123273983305101957 : Int) * (3440123273983305101957 : Int) * (8287663348381824589838969606623834506250000 : Int) = (11834448140201614061370716014056666165229849 : Int) * 2878830204854364902500 * 2878830204854364902500 := rfl
  have hBridge6 : (q11EdgeS004G020082P05U * q11EdgeS004G020082P05U) = N3.frac (11834448140201614061370716014056666165229849) (8287663348381824589838969606623834506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P05U ^ 2) = (q11EdgeS004G020082P05U * q11EdgeS004G020082P05U) := pow_two q11EdgeS004G020082P05U
  have hBridge8 : (q11EdgeS004G020082P05U ^ 2) = N3.frac (11834448140201614061370716014056666165229849) (8287663348381824589838969606623834506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
  have hInt10 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1326026135741091934374235137059813521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (891431091510000000 : Int) * (891431091510000000 : Int) * (1326026135741091934374235137059813521 : Int) = (794649390910709994080100000000000000 : Int) * 1151532081941745961 * 1151532081941745961 := rfl
  have hBridge14 : (q11EdgeS004G020082Y * q11EdgeS004G020082Y) = N3.frac (794649390910709994080100000000000000) (1326026135741091934374235137059813521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G020082Y ^ 2) = (q11EdgeS004G020082Y * q11EdgeS004G020082Y) := pow_two q11EdgeS004G020082Y
  have hBridge16 : (q11EdgeS004G020082Y ^ 2) = N3.frac (794649390910709994080100000000000000) (1326026135741091934374235137059813521) := hBridge15.trans hBridge14
  have hInt17 : (8287663348381824589838969606623834506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1326026135741091934374235137059813521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8287663348381824589838969606623834506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((11834448140201614061370716014056666165229849 : Int) * 1326026135741091934374235137059813521 + (794649390910709994080100000000000000 : Int) * 8287663348381824589838969606623834506250000) * (8287663348381824589838969606623834506250000 : Int) = (16801006833393551524371341014056666165229849 : Int) * 8287663348381824589838969606623834506250000 * 1326026135741091934374235137059813521 := rfl
  have hBridge21 : ((q11EdgeS004G020082P05U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = N3.frac (16801006833393551524371341014056666165229849) (8287663348381824589838969606623834506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G020082P05LogArgument = N3.frac (16801006833393551524371341014056666165229849) (8287663348381824589838969606623834506250000) := rfl
  have hInt23 : (8287663348381824589838969606623834506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8287663348381824589838969606623834506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16801006833393551524371341014056666165229849 : Int) * 8287663348381824589838969606623834506250000 = (16801006833393551524371341014056666165229849 : Int) * 8287663348381824589838969606623834506250000 := rfl
  have hBridge26 : ((q11EdgeS004G020082P05U ^ 2) + (q11EdgeS004G020082Y ^ 2)) = q11EdgeS004G020082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G020082P05AtanArgument_exact : q11EdgeS004G020082P05U / q11EdgeS004G020082Y = q11EdgeS004G020082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G020082P05U = N3.frac (3440123273983305101957) (2878830204854364902500) := rfl
  have hBridge2 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
  have hInt3 : (2878830204854364902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228577728775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (891431091510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3440123273983305101957 : Int) * 1151532081941745961 * (2228577728775000000000 : Int) = (3440123273983305101957 : Int) * 2878830204854364902500 * (891431091510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G020082P05U / q11EdgeS004G020082Y) = N3.frac (3440123273983305101957) (2228577728775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G020082P05AtanArgument = N3.frac (3440123273983305101957) (2228577728775000000000) := rfl
  have hInt10 : (2228577728775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2228577728775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3440123273983305101957 : Int) * 2228577728775000000000 = (3440123273983305101957 : Int) * 2228577728775000000000 := rfl
  have hBridge13 : (q11EdgeS004G020082P05U / q11EdgeS004G020082Y) = q11EdgeS004G020082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G020082P05LogK : Int := 1
def q11EdgeS004G020082P05LogDown : Rat := ((557240973575 : Rat) / 549755813888)
def q11EdgeS004G020082P05LogUp : Rat := ((1114481947151 : Rat) / 1099511627776)
def q11EdgeS004G020082P05LogY : Rat := ((7485159687 : Rat) / 1106996787463)
theorem q11EdgeS004G020082P05LogK_exact : logRed q11EdgeS004G020082P05LogArgument = q11EdgeS004G020082P05LogK := by
  have hBridge1 : q11EdgeS004G020082P05LogArgument = N3.frac (16801006833393551524371341014056666165229849) (8287663348381824589838969606623834506250000) := rfl
  have hInt2 : (8287663348381824589838969606623834506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3999582271073062133516628065640876242877351 : Int) * 16801006833393551524371341014056666165229849 + (8108076576269052601720005594699734622679285 : Int) * 8287663348381824589838969606623834506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G020082P05LogArgument.num = (16801006833393551524371341014056666165229849 : Int) ∧ q11EdgeS004G020082P05LogArgument.den = (8287663348381824589838969606623834506250000 : Nat) := N3.canonical hInt2 (-3999582271073062133516628065640876242877351) (8108076576269052601720005594699734622679285) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 16801006833393551524371341014056666165229849 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16801006833393551524371341014056666165229849 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16801006833393551524371341014056666165229849 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 8287663348381824589838969606623834506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (8287663348381824589838969606623834506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 8287663348381824589838969606623834506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (8287663348381824589838969606623834506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16575326696763649179677939213247669012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16801006833393551524371341014056666165229849 : Int) * 1 * (16575326696763649179677939213247669012500000 : Int) = (16801006833393551524371341014056666165229849 : Int) * 8287663348381824589838969606623834506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G020082P05LogArgument / pow2z (1 : Int)) = N3.frac (16801006833393551524371341014056666165229849) (16575326696763649179677939213247669012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (16575326696763649179677939213247669012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16575326696763649179677939213247669012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (16801006833393551524371341014056666165229849 : Int) * 3 ≤ (4 : Int) * 16575326696763649179677939213247669012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15898286286873942145597733810820677554310453 rfl
  have hBridge42 : (q11EdgeS004G020082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (16575326696763649179677939213247669012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16575326696763649179677939213247669012499999 rfl
  have hInt45 : (2 : Int) * 16575326696763649179677939213247669012500000 ≤ (16801006833393551524371341014056666165229849 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17252367106653356213758144615674660470689547 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G020082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G020082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G020082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16801006833393551524371341014056666165229849 : Int) - (Nat.log2 8287663348381824589838969606623834506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G020082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G020082P05LogDown_exact : rdn (q11EdgeS004G020082P05LogArgument / pow2z q11EdgeS004G020082P05LogK) = q11EdgeS004G020082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G020082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G020082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G020082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P05LogArgument = N3.frac (16801006833393551524371341014056666165229849) (8287663348381824589838969606623834506250000) := rfl
  have hInt10 : (8287663348381824589838969606623834506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16575326696763649179677939213247669012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16801006833393551524371341014056666165229849 : Int) * 1 * (16575326696763649179677939213247669012500000 : Int) = (16801006833393551524371341014056666165229849 : Int) * 8287663348381824589838969606623834506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P05LogArgument / pow2z q11EdgeS004G020082P05LogK) = N3.frac (16801006833393551524371341014056666165229849) (16575326696763649179677939213247669012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16575326696763649179677939213247669012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1114481947150 : Int) * 16575326696763649179677939213247669012500000 ≤ (16801006833393551524371341014056666165229849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3713729476289389169834276185977357797685824 rfl
  have hInt18 : (16801006833393551524371341014056666165229849 : Int) * 1099511627776 < ((1114481947150 : Int)+1) * 16575326696763649179677939213247669012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12861597220474260009843663027270311214814175 rfl
  have hBridge19 : (rdn (q11EdgeS004G020082P05LogArgument / pow2z q11EdgeS004G020082P05LogK)) = N3.frac (1114481947150) 1099511627776 := root129_rdn_cert (1114481947150 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G020082P05LogDown = N3.frac (557240973575) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1114481947150 : Int) * 549755813888 = (557240973575 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G020082P05LogArgument / pow2z q11EdgeS004G020082P05LogK)) = q11EdgeS004G020082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G020082P05LogUp_exact : rup (q11EdgeS004G020082P05LogArgument / pow2z q11EdgeS004G020082P05LogK) = q11EdgeS004G020082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G020082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G020082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G020082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P05LogArgument = N3.frac (16801006833393551524371341014056666165229849) (8287663348381824589838969606623834506250000) := rfl
  have hInt10 : (8287663348381824589838969606623834506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16575326696763649179677939213247669012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16801006833393551524371341014056666165229849 : Int) * 1 * (16575326696763649179677939213247669012500000 : Int) = (16801006833393551524371341014056666165229849 : Int) * 8287663348381824589838969606623834506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P05LogArgument / pow2z q11EdgeS004G020082P05LogK) = N3.frac (16801006833393551524371341014056666165229849) (16575326696763649179677939213247669012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16575326696763649179677939213247669012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1114481947151 : Int)-1) * 16575326696763649179677939213247669012500000 < (16801006833393551524371341014056666165229849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3713729476289389169834276185977357797685823 rfl
  have hInt18 : (16801006833393551524371341014056666165229849 : Int) * 1099511627776 ≤ (1114481947151 : Int) * 16575326696763649179677939213247669012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12861597220474260009843663027270311214814176 rfl
  have hBridge19 : (rup (q11EdgeS004G020082P05LogArgument / pow2z q11EdgeS004G020082P05LogK)) = N3.frac (1114481947151) 1099511627776 := root129_rup_cert (1114481947151 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G020082P05LogUp = N3.frac (1114481947151) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1114481947151 : Int) * 1099511627776 = (1114481947151 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G020082P05LogArgument / pow2z q11EdgeS004G020082P05LogK)) = q11EdgeS004G020082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G020082P05LogY_exact : logCoordinate q11EdgeS004G020082P05LogDown = q11EdgeS004G020082P05LogY := by
  have hBridge1 : q11EdgeS004G020082P05LogDown = N3.frac (557240973575) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((557240973575 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (7485159687 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G020082P05LogDown - (1 : Rat)) = N3.frac (7485159687) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((557240973575 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1106996787463 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G020082P05LogDown + (1 : Rat)) = N3.frac (1106996787463) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7485159687 : Int) * 549755813888 * (1106996787463 : Int) = (7485159687 : Int) * 549755813888 * (1106996787463 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G020082P05LogDown - (1 : Rat)) / (q11EdgeS004G020082P05LogDown + (1 : Rat))) = N3.frac (7485159687) (1106996787463) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G020082P05LogDown = ((q11EdgeS004G020082P05LogDown - (1 : Rat)) / (q11EdgeS004G020082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G020082P05LogDown = N3.frac (7485159687) (1106996787463) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G020082P05LogY = N3.frac (7485159687) (1106996787463) := rfl
  have hInt23 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7485159687 : Int) * 1106996787463 = (7485159687 : Int) * 1106996787463 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G020082P05LogDown = q11EdgeS004G020082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G020082P05LogH0 : Rat := ((151996264161859063095395136305722153263968578884569456426705610889269310923800517312207835207058089672073589491663159027284 : Rat) / 151993947693497913459165170522275042728731308090988129285117479504885484631334076817021667900592107331756612969128876106695)
def q11EdgeS004G020082P05LogH1 : Rat := ((124035353217934933248603473331229980771744087886865189732099458046720090911227575411397094512153943 : Rat) / 372095851911894529790922718606766889252241438071115777298238802783409888176643503958402968471396965)
def q11EdgeS004G020082P05LogH2 : Rat := ((20243473413178535937320755238588853075128677058738923007780363986693364384 : Rat) / 101214061561947799472204198811289719963291432293110650202389833049935827495)
def q11EdgeS004G020082P05LogH3 : Rat := ((2359910492729641382216554369649779590349948397233 : Rat) / 16518786014778930736645130376401193852608634665771)
def q11EdgeS004G020082P05LogH4 : Rat := ((13480365010527285343181780 : Rat) / 121318746857886837003660531)
def q11EdgeS004G020082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082P05LogP1 : Rat := ((56027615539889937969 : Rat) / 1225441887453402393976369)
def q11EdgeS004G020082P05LogP2 : Rat := ((3139093703085716465283172990170667844961 : Rat) / 1501707819525357339695011852400108532055330424161)
def q11EdgeS004G020082P05LogP3 : Rat := ((175875935140175938753872448603335169993092707554297199224209 : Rat) / 1840255664762687263130985432932540362968935132602011821861633328180651409)
def q11EdgeS004G020082P05LogP4 : Rat := ((9853909276752396241835000203029490055325316492246647113668053120083631933091521 : Rat) / 2255126375223603210854077082465253874256008715582519862413568501717635685919051539141836172553921)
def q11EdgeS004G020082P05LogP5 : Rat := ((552091040522838175142983145676665084812789324028033128639789897658072588807906450801423831089860849 : Rat) / 2763526321699962062893912191314091685976932874381602350638499627361554266024255942127666689101674678759211144893252292849)
def q11EdgeS004G020082P05LogP6 : Rat := ((30932344561431373605329397343231434080820510493117841466035869105289057839592359925118473240063416555328442431451675681 : Rat) / 3386540911691160008256600495053432077413933197419019036040677512783751405475562412574020279768788891503140641257863111628277711521753235573685281)
theorem q11EdgeS004G020082P05LogH6_exact : hsum (q11EdgeS004G020082P05LogY ^ 2) 6 0 = q11EdgeS004G020082P05LogH6 := by
  have hBridge1 : q11EdgeS004G020082P05LogY = N3.frac (7485159687) (1106996787463) := rfl
  have hInt2 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7485159687 : Int) * (7485159687 : Int) * (1225441887453402393976369 : Int) = (56027615539889937969 : Int) * 1106996787463 * 1106996787463 := rfl
  have hBridge6 : (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogY) = N3.frac (56027615539889937969) (1225441887453402393976369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P05LogY ^ 2) = (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogY) := pow_two q11EdgeS004G020082P05LogY
  have hBridge8 : (q11EdgeS004G020082P05LogY ^ 2) = N3.frac (56027615539889937969) (1225441887453402393976369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G020082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G020082P05LogH5_exact : hsum (q11EdgeS004G020082P05LogY ^ 2) 5 1 = q11EdgeS004G020082P05LogH5 := by
  have hBridge1 : q11EdgeS004G020082P05LogY = N3.frac (7485159687) (1106996787463) := rfl
  have hInt2 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7485159687 : Int) * (7485159687 : Int) * (1225441887453402393976369 : Int) = (56027615539889937969 : Int) * 1106996787463 * 1106996787463 := rfl
  have hBridge6 : (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogY) = N3.frac (56027615539889937969) (1225441887453402393976369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P05LogY ^ 2) = (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogY) := pow_two q11EdgeS004G020082P05LogY
  have hBridge8 : (q11EdgeS004G020082P05LogY ^ 2) = N3.frac (56027615539889937969) (1225441887453402393976369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56027615539889937969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1225441887453402393976369 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G020082P05LogY ^ 2) * q11EdgeS004G020082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082P05LogY ^ 2) * q11EdgeS004G020082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G020082P05LogY ^ 2) * q11EdgeS004G020082P05LogH6)) = q11EdgeS004G020082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P05LogY ^ 2) 5 0 q11EdgeS004G020082P05LogH6 q11EdgeS004G020082P05LogH5 q11EdgeS004G020082P05LogH6_exact hBridge32
theorem q11EdgeS004G020082P05LogH4_exact : hsum (q11EdgeS004G020082P05LogY ^ 2) 4 2 = q11EdgeS004G020082P05LogH4 := by
  have hBridge1 : q11EdgeS004G020082P05LogY = N3.frac (7485159687) (1106996787463) := rfl
  have hInt2 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7485159687 : Int) * (7485159687 : Int) * (1225441887453402393976369 : Int) = (56027615539889937969 : Int) * 1106996787463 * 1106996787463 := rfl
  have hBridge6 : (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogY) = N3.frac (56027615539889937969) (1225441887453402393976369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P05LogY ^ 2) = (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogY) := pow_two q11EdgeS004G020082P05LogY
  have hBridge8 : (q11EdgeS004G020082P05LogY ^ 2) = N3.frac (56027615539889937969) (1225441887453402393976369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P05LogH4 = N3.frac (13480365010527285343181780) (121318746857886837003660531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13479860761987426333740059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56027615539889937969 : Int) * (1 : Int) * (13479860761987426333740059 : Int) = (56027615539889937969 : Int) * 1225441887453402393976369 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G020082P05LogY ^ 2) * q11EdgeS004G020082P05LogH5) = N3.frac (56027615539889937969) (13479860761987426333740059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13479860761987426333740059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (121318746857886837003660531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13479860761987426333740059 + (56027615539889937969 : Int) * 9) * (121318746857886837003660531 : Int) = (13480365010527285343181780 : Int) * 9 * 13479860761987426333740059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082P05LogY ^ 2) * q11EdgeS004G020082P05LogH5)) = N3.frac (13480365010527285343181780) (121318746857886837003660531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (121318746857886837003660531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (121318746857886837003660531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13480365010527285343181780 : Int) * 121318746857886837003660531 = (13480365010527285343181780 : Int) * 121318746857886837003660531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G020082P05LogY ^ 2) * q11EdgeS004G020082P05LogH5)) = q11EdgeS004G020082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P05LogY ^ 2) 4 1 q11EdgeS004G020082P05LogH5 q11EdgeS004G020082P05LogH4 q11EdgeS004G020082P05LogH5_exact hBridge32
theorem q11EdgeS004G020082P05LogH3_exact : hsum (q11EdgeS004G020082P05LogY ^ 2) 3 3 = q11EdgeS004G020082P05LogH3 := by
  have hBridge1 : q11EdgeS004G020082P05LogY = N3.frac (7485159687) (1106996787463) := rfl
  have hInt2 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7485159687 : Int) * (7485159687 : Int) * (1225441887453402393976369 : Int) = (56027615539889937969 : Int) * 1106996787463 * 1106996787463 := rfl
  have hBridge6 : (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogY) = N3.frac (56027615539889937969) (1225441887453402393976369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P05LogY ^ 2) = (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogY) := pow_two q11EdgeS004G020082P05LogY
  have hBridge8 : (q11EdgeS004G020082P05LogY ^ 2) = N3.frac (56027615539889937969) (1225441887453402393976369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P05LogH3 = N3.frac (2359910492729641382216554369649779590349948397233) (16518786014778930736645130376401193852608634665771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P05LogH4 = N3.frac (13480365010527285343181780) (121318746857886837003660531) := rfl
  have hInt19 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (121318746857886837003660531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16518786014778930736645130376401193852608634665771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56027615539889937969 : Int) * (13480365010527285343181780 : Int) * (16518786014778930736645130376401193852608634665771 : Int) = (83919189794134124392887306751897120143444980 : Int) * 1225441887453402393976369 * 121318746857886837003660531 := rfl
  have hBridge23 : ((q11EdgeS004G020082P05LogY ^ 2) * q11EdgeS004G020082P05LogH4) = N3.frac (83919189794134124392887306751897120143444980) (16518786014778930736645130376401193852608634665771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16518786014778930736645130376401193852608634665771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16518786014778930736645130376401193852608634665771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16518786014778930736645130376401193852608634665771 + (83919189794134124392887306751897120143444980 : Int) * 7) * (16518786014778930736645130376401193852608634665771 : Int) = (2359910492729641382216554369649779590349948397233 : Int) * 7 * 16518786014778930736645130376401193852608634665771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082P05LogY ^ 2) * q11EdgeS004G020082P05LogH4)) = N3.frac (2359910492729641382216554369649779590349948397233) (16518786014778930736645130376401193852608634665771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16518786014778930736645130376401193852608634665771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16518786014778930736645130376401193852608634665771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2359910492729641382216554369649779590349948397233 : Int) * 16518786014778930736645130376401193852608634665771 = (2359910492729641382216554369649779590349948397233 : Int) * 16518786014778930736645130376401193852608634665771 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G020082P05LogY ^ 2) * q11EdgeS004G020082P05LogH4)) = q11EdgeS004G020082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P05LogY ^ 2) 3 2 q11EdgeS004G020082P05LogH4 q11EdgeS004G020082P05LogH3 q11EdgeS004G020082P05LogH4_exact hBridge32
theorem q11EdgeS004G020082P05LogH2_exact : hsum (q11EdgeS004G020082P05LogY ^ 2) 2 4 = q11EdgeS004G020082P05LogH2 := by
  have hBridge1 : q11EdgeS004G020082P05LogY = N3.frac (7485159687) (1106996787463) := rfl
  have hInt2 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7485159687 : Int) * (7485159687 : Int) * (1225441887453402393976369 : Int) = (56027615539889937969 : Int) * 1106996787463 * 1106996787463 := rfl
  have hBridge6 : (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogY) = N3.frac (56027615539889937969) (1225441887453402393976369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P05LogY ^ 2) = (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogY) := pow_two q11EdgeS004G020082P05LogY
  have hBridge8 : (q11EdgeS004G020082P05LogY ^ 2) = N3.frac (56027615539889937969) (1225441887453402393976369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P05LogH2 = N3.frac (20243473413178535937320755238588853075128677058738923007780363986693364384) (101214061561947799472204198811289719963291432293110650202389833049935827495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P05LogH3 = N3.frac (2359910492729641382216554369649779590349948397233) (16518786014778930736645130376401193852608634665771) := rfl
  have hInt19 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16518786014778930736645130376401193852608634665771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20242812312389559894440839762257943992658286458622130040477966609987165499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56027615539889937969 : Int) * (2359910492729641382216554369649779590349948397233 : Int) * (20242812312389559894440839762257943992658286458622130040477966609987165499 : Int) = (132220157795208575983095266181816494078120023358593460479475341239777 : Int) * 1225441887453402393976369 * 16518786014778930736645130376401193852608634665771 := rfl
  have hBridge23 : ((q11EdgeS004G020082P05LogY ^ 2) * q11EdgeS004G020082P05LogH3) = N3.frac (132220157795208575983095266181816494078120023358593460479475341239777) (20242812312389559894440839762257943992658286458622130040477966609987165499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20242812312389559894440839762257943992658286458622130040477966609987165499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (101214061561947799472204198811289719963291432293110650202389833049935827495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20242812312389559894440839762257943992658286458622130040477966609987165499 + (132220157795208575983095266181816494078120023358593460479475341239777 : Int) * 5) * (101214061561947799472204198811289719963291432293110650202389833049935827495 : Int) = (20243473413178535937320755238588853075128677058738923007780363986693364384 : Int) * 5 * 20242812312389559894440839762257943992658286458622130040477966609987165499 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082P05LogY ^ 2) * q11EdgeS004G020082P05LogH3)) = N3.frac (20243473413178535937320755238588853075128677058738923007780363986693364384) (101214061561947799472204198811289719963291432293110650202389833049935827495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (101214061561947799472204198811289719963291432293110650202389833049935827495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (101214061561947799472204198811289719963291432293110650202389833049935827495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20243473413178535937320755238588853075128677058738923007780363986693364384 : Int) * 101214061561947799472204198811289719963291432293110650202389833049935827495 = (20243473413178535937320755238588853075128677058738923007780363986693364384 : Int) * 101214061561947799472204198811289719963291432293110650202389833049935827495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G020082P05LogY ^ 2) * q11EdgeS004G020082P05LogH3)) = q11EdgeS004G020082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P05LogY ^ 2) 2 3 q11EdgeS004G020082P05LogH3 q11EdgeS004G020082P05LogH2 q11EdgeS004G020082P05LogH3_exact hBridge32
theorem q11EdgeS004G020082P05LogH1_exact : hsum (q11EdgeS004G020082P05LogY ^ 2) 1 5 = q11EdgeS004G020082P05LogH1 := by
  have hBridge1 : q11EdgeS004G020082P05LogY = N3.frac (7485159687) (1106996787463) := rfl
  have hInt2 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7485159687 : Int) * (7485159687 : Int) * (1225441887453402393976369 : Int) = (56027615539889937969 : Int) * 1106996787463 * 1106996787463 := rfl
  have hBridge6 : (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogY) = N3.frac (56027615539889937969) (1225441887453402393976369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P05LogY ^ 2) = (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogY) := pow_two q11EdgeS004G020082P05LogY
  have hBridge8 : (q11EdgeS004G020082P05LogY ^ 2) = N3.frac (56027615539889937969) (1225441887453402393976369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P05LogH1 = N3.frac (124035353217934933248603473331229980771744087886865189732099458046720090911227575411397094512153943) (372095851911894529790922718606766889252241438071115777298238802783409888176643503958402968471396965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P05LogH2 = N3.frac (20243473413178535937320755238588853075128677058738923007780363986693364384) (101214061561947799472204198811289719963291432293110650202389833049935827495) := rfl
  have hInt19 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (101214061561947799472204198811289719963291432293110650202389833049935827495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124031950637298176596974239535588963084080479357038592432746267594469962725547834652800989490465655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56027615539889937969 : Int) * (20243473413178535937320755238588853075128677058738923007780363986693364384 : Int) * (124031950637298176596974239535588963084080479357038592432746267594469962725547834652800989490465655 : Int) = (1134193545585550543077931880339229221202843275532433117730150750042728559913586198701673896096 : Int) * 1225441887453402393976369 * 101214061561947799472204198811289719963291432293110650202389833049935827495 := rfl
  have hBridge23 : ((q11EdgeS004G020082P05LogY ^ 2) * q11EdgeS004G020082P05LogH2) = N3.frac (1134193545585550543077931880339229221202843275532433117730150750042728559913586198701673896096) (124031950637298176596974239535588963084080479357038592432746267594469962725547834652800989490465655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124031950637298176596974239535588963084080479357038592432746267594469962725547834652800989490465655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (372095851911894529790922718606766889252241438071115777298238802783409888176643503958402968471396965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124031950637298176596974239535588963084080479357038592432746267594469962725547834652800989490465655 + (1134193545585550543077931880339229221202843275532433117730150750042728559913586198701673896096 : Int) * 3) * (372095851911894529790922718606766889252241438071115777298238802783409888176643503958402968471396965 : Int) = (124035353217934933248603473331229980771744087886865189732099458046720090911227575411397094512153943 : Int) * 3 * 124031950637298176596974239535588963084080479357038592432746267594469962725547834652800989490465655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082P05LogY ^ 2) * q11EdgeS004G020082P05LogH2)) = N3.frac (124035353217934933248603473331229980771744087886865189732099458046720090911227575411397094512153943) (372095851911894529790922718606766889252241438071115777298238802783409888176643503958402968471396965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (372095851911894529790922718606766889252241438071115777298238802783409888176643503958402968471396965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (372095851911894529790922718606766889252241438071115777298238802783409888176643503958402968471396965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (124035353217934933248603473331229980771744087886865189732099458046720090911227575411397094512153943 : Int) * 372095851911894529790922718606766889252241438071115777298238802783409888176643503958402968471396965 = (124035353217934933248603473331229980771744087886865189732099458046720090911227575411397094512153943 : Int) * 372095851911894529790922718606766889252241438071115777298238802783409888176643503958402968471396965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G020082P05LogY ^ 2) * q11EdgeS004G020082P05LogH2)) = q11EdgeS004G020082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P05LogY ^ 2) 1 4 q11EdgeS004G020082P05LogH2 q11EdgeS004G020082P05LogH1 q11EdgeS004G020082P05LogH2_exact hBridge32
theorem q11EdgeS004G020082P05LogH0_exact : hsum (q11EdgeS004G020082P05LogY ^ 2) 0 6 = q11EdgeS004G020082P05LogH0 := by
  have hBridge1 : q11EdgeS004G020082P05LogY = N3.frac (7485159687) (1106996787463) := rfl
  have hInt2 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7485159687 : Int) * (7485159687 : Int) * (1225441887453402393976369 : Int) = (56027615539889937969 : Int) * 1106996787463 * 1106996787463 := rfl
  have hBridge6 : (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogY) = N3.frac (56027615539889937969) (1225441887453402393976369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P05LogY ^ 2) = (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogY) := pow_two q11EdgeS004G020082P05LogY
  have hBridge8 : (q11EdgeS004G020082P05LogY ^ 2) = N3.frac (56027615539889937969) (1225441887453402393976369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G020082P05LogH0 = N3.frac (151996264161859063095395136305722153263968578884569456426705610889269310923800517312207835207058089672073589491663159027284) (151993947693497913459165170522275042728731308090988129285117479504885484631334076817021667900592107331756612969128876106695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G020082P05LogH1 = N3.frac (124035353217934933248603473331229980771744087886865189732099458046720090911227575411397094512153943) (372095851911894529790922718606766889252241438071115777298238802783409888176643503958402968471396965) := rfl
  have hInt19 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (372095851911894529790922718606766889252241438071115777298238802783409888176643503958402968471396965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (151993947693497913459165170522275042728731308090988129285117479504885484631334076817021667900592107331756612969128876106695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56027615539889937969 : Int) * (124035353217934933248603473331229980771744087886865189732099458046720090911227575411397094512153943 : Int) * (151993947693497913459165170522275042728731308090988129285117479504885484631334076817021667900592107331756612969128876106695 : Int) = (2316468361149636229965783447110535237270793581327141588131384383826292466440495186167306465982340316976522534282920589 : Int) * 1225441887453402393976369 * 372095851911894529790922718606766889252241438071115777298238802783409888176643503958402968471396965 := rfl
  have hBridge23 : ((q11EdgeS004G020082P05LogY ^ 2) * q11EdgeS004G020082P05LogH1) = N3.frac (2316468361149636229965783447110535237270793581327141588131384383826292466440495186167306465982340316976522534282920589) (151993947693497913459165170522275042728731308090988129285117479504885484631334076817021667900592107331756612969128876106695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (151993947693497913459165170522275042728731308090988129285117479504885484631334076817021667900592107331756612969128876106695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (151993947693497913459165170522275042728731308090988129285117479504885484631334076817021667900592107331756612969128876106695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 151993947693497913459165170522275042728731308090988129285117479504885484631334076817021667900592107331756612969128876106695 + (2316468361149636229965783447110535237270793581327141588131384383826292466440495186167306465982340316976522534282920589 : Int) * 1) * (151993947693497913459165170522275042728731308090988129285117479504885484631334076817021667900592107331756612969128876106695 : Int) = (151996264161859063095395136305722153263968578884569456426705610889269310923800517312207835207058089672073589491663159027284 : Int) * 1 * 151993947693497913459165170522275042728731308090988129285117479504885484631334076817021667900592107331756612969128876106695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082P05LogY ^ 2) * q11EdgeS004G020082P05LogH1)) = N3.frac (151996264161859063095395136305722153263968578884569456426705610889269310923800517312207835207058089672073589491663159027284) (151993947693497913459165170522275042728731308090988129285117479504885484631334076817021667900592107331756612969128876106695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (151993947693497913459165170522275042728731308090988129285117479504885484631334076817021667900592107331756612969128876106695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (151993947693497913459165170522275042728731308090988129285117479504885484631334076817021667900592107331756612969128876106695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151996264161859063095395136305722153263968578884569456426705610889269310923800517312207835207058089672073589491663159027284 : Int) * 151993947693497913459165170522275042728731308090988129285117479504885484631334076817021667900592107331756612969128876106695 = (151996264161859063095395136305722153263968578884569456426705610889269310923800517312207835207058089672073589491663159027284 : Int) * 151993947693497913459165170522275042728731308090988129285117479504885484631334076817021667900592107331756612969128876106695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G020082P05LogY ^ 2) * q11EdgeS004G020082P05LogH1)) = q11EdgeS004G020082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G020082P05LogY ^ 2) 0 5 q11EdgeS004G020082P05LogH1 q11EdgeS004G020082P05LogH0 q11EdgeS004G020082P05LogH1_exact hBridge32
theorem q11EdgeS004G020082P05LogP0_exact : (q11EdgeS004G020082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G020082P05LogP0 := by
  have hBridge1 : q11EdgeS004G020082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G020082P05LogP1_exact : (q11EdgeS004G020082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G020082P05LogP1 := by
  have hBridge1 : q11EdgeS004G020082P05LogP1 = N3.frac (56027615539889937969) (1225441887453402393976369) := rfl
  have hBridge2 : q11EdgeS004G020082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082P05LogY = N3.frac (7485159687) (1106996787463) := rfl
  have hInt4 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7485159687 : Int) * (7485159687 : Int) * (1225441887453402393976369 : Int) = (56027615539889937969 : Int) * 1106996787463 * 1106996787463 := rfl
  have hBridge8 : (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogY) = N3.frac (56027615539889937969) (1225441887453402393976369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P05LogY ^ 2) = (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogY) := pow_two q11EdgeS004G020082P05LogY
  have hBridge10 : (q11EdgeS004G020082P05LogY ^ 2) = N3.frac (56027615539889937969) (1225441887453402393976369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (56027615539889937969 : Int) * (1225441887453402393976369 : Int) = (56027615539889937969 : Int) * 1 * 1225441887453402393976369 := rfl
  have hBridge15 : (q11EdgeS004G020082P05LogP0 * (q11EdgeS004G020082P05LogY ^ 2)) = N3.frac (56027615539889937969) (1225441887453402393976369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56027615539889937969 : Int) * 1225441887453402393976369 = (56027615539889937969 : Int) * 1225441887453402393976369 := rfl
  have hBridge19 : (q11EdgeS004G020082P05LogP0 * (q11EdgeS004G020082P05LogY ^ 2)) = q11EdgeS004G020082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P05LogY ^ 2) 0 q11EdgeS004G020082P05LogP0 q11EdgeS004G020082P05LogP1 q11EdgeS004G020082P05LogP0_exact hBridge19
theorem q11EdgeS004G020082P05LogP2_exact : (q11EdgeS004G020082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G020082P05LogP2 := by
  have hBridge1 : q11EdgeS004G020082P05LogP2 = N3.frac (3139093703085716465283172990170667844961) (1501707819525357339695011852400108532055330424161) := rfl
  have hBridge2 : q11EdgeS004G020082P05LogP1 = N3.frac (56027615539889937969) (1225441887453402393976369) := rfl
  have hBridge3 : q11EdgeS004G020082P05LogY = N3.frac (7485159687) (1106996787463) := rfl
  have hInt4 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7485159687 : Int) * (7485159687 : Int) * (1225441887453402393976369 : Int) = (56027615539889937969 : Int) * 1106996787463 * 1106996787463 := rfl
  have hBridge8 : (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogY) = N3.frac (56027615539889937969) (1225441887453402393976369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P05LogY ^ 2) = (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogY) := pow_two q11EdgeS004G020082P05LogY
  have hBridge10 : (q11EdgeS004G020082P05LogY ^ 2) = N3.frac (56027615539889937969) (1225441887453402393976369) := hBridge9.trans hBridge8
  have hInt11 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1501707819525357339695011852400108532055330424161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56027615539889937969 : Int) * (56027615539889937969 : Int) * (1501707819525357339695011852400108532055330424161 : Int) = (3139093703085716465283172990170667844961 : Int) * 1225441887453402393976369 * 1225441887453402393976369 := rfl
  have hBridge15 : (q11EdgeS004G020082P05LogP1 * (q11EdgeS004G020082P05LogY ^ 2)) = N3.frac (3139093703085716465283172990170667844961) (1501707819525357339695011852400108532055330424161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1501707819525357339695011852400108532055330424161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1501707819525357339695011852400108532055330424161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3139093703085716465283172990170667844961 : Int) * 1501707819525357339695011852400108532055330424161 = (3139093703085716465283172990170667844961 : Int) * 1501707819525357339695011852400108532055330424161 := rfl
  have hBridge19 : (q11EdgeS004G020082P05LogP1 * (q11EdgeS004G020082P05LogY ^ 2)) = q11EdgeS004G020082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P05LogY ^ 2) 1 q11EdgeS004G020082P05LogP1 q11EdgeS004G020082P05LogP2 q11EdgeS004G020082P05LogP1_exact hBridge19
theorem q11EdgeS004G020082P05LogP3_exact : (q11EdgeS004G020082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G020082P05LogP3 := by
  have hBridge1 : q11EdgeS004G020082P05LogP3 = N3.frac (175875935140175938753872448603335169993092707554297199224209) (1840255664762687263130985432932540362968935132602011821861633328180651409) := rfl
  have hBridge2 : q11EdgeS004G020082P05LogP2 = N3.frac (3139093703085716465283172990170667844961) (1501707819525357339695011852400108532055330424161) := rfl
  have hBridge3 : q11EdgeS004G020082P05LogY = N3.frac (7485159687) (1106996787463) := rfl
  have hInt4 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7485159687 : Int) * (7485159687 : Int) * (1225441887453402393976369 : Int) = (56027615539889937969 : Int) * 1106996787463 * 1106996787463 := rfl
  have hBridge8 : (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogY) = N3.frac (56027615539889937969) (1225441887453402393976369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P05LogY ^ 2) = (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogY) := pow_two q11EdgeS004G020082P05LogY
  have hBridge10 : (q11EdgeS004G020082P05LogY ^ 2) = N3.frac (56027615539889937969) (1225441887453402393976369) := hBridge9.trans hBridge8
  have hInt11 : (1501707819525357339695011852400108532055330424161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1840255664762687263130985432932540362968935132602011821861633328180651409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3139093703085716465283172990170667844961 : Int) * (56027615539889937969 : Int) * (1840255664762687263130985432932540362968935132602011821861633328180651409 : Int) = (175875935140175938753872448603335169993092707554297199224209 : Int) * 1501707819525357339695011852400108532055330424161 * 1225441887453402393976369 := rfl
  have hBridge15 : (q11EdgeS004G020082P05LogP2 * (q11EdgeS004G020082P05LogY ^ 2)) = N3.frac (175875935140175938753872448603335169993092707554297199224209) (1840255664762687263130985432932540362968935132602011821861633328180651409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1840255664762687263130985432932540362968935132602011821861633328180651409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1840255664762687263130985432932540362968935132602011821861633328180651409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175875935140175938753872448603335169993092707554297199224209 : Int) * 1840255664762687263130985432932540362968935132602011821861633328180651409 = (175875935140175938753872448603335169993092707554297199224209 : Int) * 1840255664762687263130985432932540362968935132602011821861633328180651409 := rfl
  have hBridge19 : (q11EdgeS004G020082P05LogP2 * (q11EdgeS004G020082P05LogY ^ 2)) = q11EdgeS004G020082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P05LogY ^ 2) 2 q11EdgeS004G020082P05LogP2 q11EdgeS004G020082P05LogP3 q11EdgeS004G020082P05LogP2_exact hBridge19
theorem q11EdgeS004G020082P05LogP4_exact : (q11EdgeS004G020082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G020082P05LogP4 := by
  have hBridge1 : q11EdgeS004G020082P05LogP4 = N3.frac (9853909276752396241835000203029490055325316492246647113668053120083631933091521) (2255126375223603210854077082465253874256008715582519862413568501717635685919051539141836172553921) := rfl
  have hBridge2 : q11EdgeS004G020082P05LogP3 = N3.frac (175875935140175938753872448603335169993092707554297199224209) (1840255664762687263130985432932540362968935132602011821861633328180651409) := rfl
  have hBridge3 : q11EdgeS004G020082P05LogY = N3.frac (7485159687) (1106996787463) := rfl
  have hInt4 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7485159687 : Int) * (7485159687 : Int) * (1225441887453402393976369 : Int) = (56027615539889937969 : Int) * 1106996787463 * 1106996787463 := rfl
  have hBridge8 : (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogY) = N3.frac (56027615539889937969) (1225441887453402393976369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P05LogY ^ 2) = (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogY) := pow_two q11EdgeS004G020082P05LogY
  have hBridge10 : (q11EdgeS004G020082P05LogY ^ 2) = N3.frac (56027615539889937969) (1225441887453402393976369) := hBridge9.trans hBridge8
  have hInt11 : (1840255664762687263130985432932540362968935132602011821861633328180651409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2255126375223603210854077082465253874256008715582519862413568501717635685919051539141836172553921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175875935140175938753872448603335169993092707554297199224209 : Int) * (56027615539889937969 : Int) * (2255126375223603210854077082465253874256008715582519862413568501717635685919051539141836172553921 : Int) = (9853909276752396241835000203029490055325316492246647113668053120083631933091521 : Int) * 1840255664762687263130985432932540362968935132602011821861633328180651409 * 1225441887453402393976369 := rfl
  have hBridge15 : (q11EdgeS004G020082P05LogP3 * (q11EdgeS004G020082P05LogY ^ 2)) = N3.frac (9853909276752396241835000203029490055325316492246647113668053120083631933091521) (2255126375223603210854077082465253874256008715582519862413568501717635685919051539141836172553921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2255126375223603210854077082465253874256008715582519862413568501717635685919051539141836172553921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2255126375223603210854077082465253874256008715582519862413568501717635685919051539141836172553921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9853909276752396241835000203029490055325316492246647113668053120083631933091521 : Int) * 2255126375223603210854077082465253874256008715582519862413568501717635685919051539141836172553921 = (9853909276752396241835000203029490055325316492246647113668053120083631933091521 : Int) * 2255126375223603210854077082465253874256008715582519862413568501717635685919051539141836172553921 := rfl
  have hBridge19 : (q11EdgeS004G020082P05LogP3 * (q11EdgeS004G020082P05LogY ^ 2)) = q11EdgeS004G020082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P05LogY ^ 2) 3 q11EdgeS004G020082P05LogP3 q11EdgeS004G020082P05LogP4 q11EdgeS004G020082P05LogP3_exact hBridge19
theorem q11EdgeS004G020082P05LogP5_exact : (q11EdgeS004G020082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G020082P05LogP5 := by
  have hBridge1 : q11EdgeS004G020082P05LogP5 = N3.frac (552091040522838175142983145676665084812789324028033128639789897658072588807906450801423831089860849) (2763526321699962062893912191314091685976932874381602350638499627361554266024255942127666689101674678759211144893252292849) := rfl
  have hBridge2 : q11EdgeS004G020082P05LogP4 = N3.frac (9853909276752396241835000203029490055325316492246647113668053120083631933091521) (2255126375223603210854077082465253874256008715582519862413568501717635685919051539141836172553921) := rfl
  have hBridge3 : q11EdgeS004G020082P05LogY = N3.frac (7485159687) (1106996787463) := rfl
  have hInt4 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7485159687 : Int) * (7485159687 : Int) * (1225441887453402393976369 : Int) = (56027615539889937969 : Int) * 1106996787463 * 1106996787463 := rfl
  have hBridge8 : (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogY) = N3.frac (56027615539889937969) (1225441887453402393976369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P05LogY ^ 2) = (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogY) := pow_two q11EdgeS004G020082P05LogY
  have hBridge10 : (q11EdgeS004G020082P05LogY ^ 2) = N3.frac (56027615539889937969) (1225441887453402393976369) := hBridge9.trans hBridge8
  have hInt11 : (2255126375223603210854077082465253874256008715582519862413568501717635685919051539141836172553921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2763526321699962062893912191314091685976932874381602350638499627361554266024255942127666689101674678759211144893252292849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9853909276752396241835000203029490055325316492246647113668053120083631933091521 : Int) * (56027615539889937969 : Int) * (2763526321699962062893912191314091685976932874381602350638499627361554266024255942127666689101674678759211144893252292849 : Int) = (552091040522838175142983145676665084812789324028033128639789897658072588807906450801423831089860849 : Int) * 2255126375223603210854077082465253874256008715582519862413568501717635685919051539141836172553921 * 1225441887453402393976369 := rfl
  have hBridge15 : (q11EdgeS004G020082P05LogP4 * (q11EdgeS004G020082P05LogY ^ 2)) = N3.frac (552091040522838175142983145676665084812789324028033128639789897658072588807906450801423831089860849) (2763526321699962062893912191314091685976932874381602350638499627361554266024255942127666689101674678759211144893252292849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2763526321699962062893912191314091685976932874381602350638499627361554266024255942127666689101674678759211144893252292849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2763526321699962062893912191314091685976932874381602350638499627361554266024255942127666689101674678759211144893252292849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (552091040522838175142983145676665084812789324028033128639789897658072588807906450801423831089860849 : Int) * 2763526321699962062893912191314091685976932874381602350638499627361554266024255942127666689101674678759211144893252292849 = (552091040522838175142983145676665084812789324028033128639789897658072588807906450801423831089860849 : Int) * 2763526321699962062893912191314091685976932874381602350638499627361554266024255942127666689101674678759211144893252292849 := rfl
  have hBridge19 : (q11EdgeS004G020082P05LogP4 * (q11EdgeS004G020082P05LogY ^ 2)) = q11EdgeS004G020082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P05LogY ^ 2) 4 q11EdgeS004G020082P05LogP4 q11EdgeS004G020082P05LogP5 q11EdgeS004G020082P05LogP4_exact hBridge19
theorem q11EdgeS004G020082P05LogP6_exact : (q11EdgeS004G020082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G020082P05LogP6 := by
  have hBridge1 : q11EdgeS004G020082P05LogP6 = N3.frac (30932344561431373605329397343231434080820510493117841466035869105289057839592359925118473240063416555328442431451675681) (3386540911691160008256600495053432077413933197419019036040677512783751405475562412574020279768788891503140641257863111628277711521753235573685281) := rfl
  have hBridge2 : q11EdgeS004G020082P05LogP5 = N3.frac (552091040522838175142983145676665084812789324028033128639789897658072588807906450801423831089860849) (2763526321699962062893912191314091685976932874381602350638499627361554266024255942127666689101674678759211144893252292849) := rfl
  have hBridge3 : q11EdgeS004G020082P05LogY = N3.frac (7485159687) (1106996787463) := rfl
  have hInt4 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7485159687 : Int) * (7485159687 : Int) * (1225441887453402393976369 : Int) = (56027615539889937969 : Int) * 1106996787463 * 1106996787463 := rfl
  have hBridge8 : (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogY) = N3.frac (56027615539889937969) (1225441887453402393976369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P05LogY ^ 2) = (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogY) := pow_two q11EdgeS004G020082P05LogY
  have hBridge10 : (q11EdgeS004G020082P05LogY ^ 2) = N3.frac (56027615539889937969) (1225441887453402393976369) := hBridge9.trans hBridge8
  have hInt11 : (2763526321699962062893912191314091685976932874381602350638499627361554266024255942127666689101674678759211144893252292849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3386540911691160008256600495053432077413933197419019036040677512783751405475562412574020279768788891503140641257863111628277711521753235573685281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (552091040522838175142983145676665084812789324028033128639789897658072588807906450801423831089860849 : Int) * (56027615539889937969 : Int) * (3386540911691160008256600495053432077413933197419019036040677512783751405475562412574020279768788891503140641257863111628277711521753235573685281 : Int) = (30932344561431373605329397343231434080820510493117841466035869105289057839592359925118473240063416555328442431451675681 : Int) * 2763526321699962062893912191314091685976932874381602350638499627361554266024255942127666689101674678759211144893252292849 * 1225441887453402393976369 := rfl
  have hBridge15 : (q11EdgeS004G020082P05LogP5 * (q11EdgeS004G020082P05LogY ^ 2)) = N3.frac (30932344561431373605329397343231434080820510493117841466035869105289057839592359925118473240063416555328442431451675681) (3386540911691160008256600495053432077413933197419019036040677512783751405475562412574020279768788891503140641257863111628277711521753235573685281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3386540911691160008256600495053432077413933197419019036040677512783751405475562412574020279768788891503140641257863111628277711521753235573685281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3386540911691160008256600495053432077413933197419019036040677512783751405475562412574020279768788891503140641257863111628277711521753235573685281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30932344561431373605329397343231434080820510493117841466035869105289057839592359925118473240063416555328442431451675681 : Int) * 3386540911691160008256600495053432077413933197419019036040677512783751405475562412574020279768788891503140641257863111628277711521753235573685281 = (30932344561431373605329397343231434080820510493117841466035869105289057839592359925118473240063416555328442431451675681 : Int) * 3386540911691160008256600495053432077413933197419019036040677512783751405475562412574020279768788891503140641257863111628277711521753235573685281 := rfl
  have hBridge19 : (q11EdgeS004G020082P05LogP5 * (q11EdgeS004G020082P05LogY ^ 2)) = q11EdgeS004G020082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P05LogY ^ 2) 5 q11EdgeS004G020082P05LogP5 q11EdgeS004G020082P05LogP6 q11EdgeS004G020082P05LogP5_exact hBridge19
def q11EdgeS004G020082P05LogPositive : QI := ⟨((776992706241 : Rat) / 1099511627776), ((776992706243 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G020082P05LogPositive_exact : logPos q11EdgeS004G020082P05LogArgument q11EdgeS004G020082P05LogK = q11EdgeS004G020082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G020082P05LogArgument q11EdgeS004G020082P05LogK q11EdgeS004G020082P05LogDown q11EdgeS004G020082P05LogUp q11EdgeS004G020082P05LogY q11EdgeS004G020082P05LogH0 q11EdgeS004G020082P05LogP6 q11EdgeS004G020082P05LogPositive
    q11EdgeS004G020082P05LogDown_exact q11EdgeS004G020082P05LogUp_exact q11EdgeS004G020082P05LogY_exact q11EdgeS004G020082P05LogH0_exact q11EdgeS004G020082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P05LogDown = N3.frac (557240973575) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G020082P05LogUp = N3.frac (1114481947151) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G020082P05LogY = N3.frac (7485159687) (1106996787463) := rfl
  have hBridge7 : q11EdgeS004G020082P05LogH0 = N3.frac (151996264161859063095395136305722153263968578884569456426705610889269310923800517312207835207058089672073589491663159027284) (151993947693497913459165170522275042728731308090988129285117479504885484631334076817021667900592107331756612969128876106695) := rfl
  have hBridge8 : q11EdgeS004G020082P05LogP6 = N3.frac (30932344561431373605329397343231434080820510493117841466035869105289057839592359925118473240063416555328442431451675681) (3386540911691160008256600495053432077413933197419019036040677512783751405475562412574020279768788891503140641257863111628277711521753235573685281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (557240973575 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 557240973574 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G020082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1106996787463 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1106996787462 rfl
  have hInt15 : (0 : Int) * 1106996787463 ≤ (7485159687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7485159687 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G020082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (151993947693497913459165170522275042728731308090988129285117479504885484631334076817021667900592107331756612969128876106695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (168256811810521448772589433402059058182806615426433558419893160588455975300586681944361850841617530451787859317431507843739103826364785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7485159687 : Int) * (151996264161859063095395136305722153263968578884569456426705610889269310923800517312207835207058089672073589491663159027284 : Int) * (168256811810521448772589433402059058182806615426433558419893160588455975300586681944361850841617530451787859317431507843739103826364785 : Int) = (1137716309078950302057241109611461569034293076301458721596679908845066867013100361015083681057410510680636281760383900534096329900108 : Int) * 1106996787463 * 151993947693497913459165170522275042728731308090988129285117479504885484631334076817021667900592107331756612969128876106695 := rfl
  have hBridge21 : (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogH0) = N3.frac (1137716309078950302057241109611461569034293076301458721596679908845066867013100361015083681057410510680636281760383900534096329900108) (168256811810521448772589433402059058182806615426433558419893160588455975300586681944361850841617530451787859317431507843739103826364785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (168256811810521448772589433402059058182806615426433558419893160588455975300586681944361850841617530451787859317431507843739103826364785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (168256811810521448772589433402059058182806615426433558419893160588455975300586681944361850841617530451787859317431507843739103826364785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1137716309078950302057241109611461569034293076301458721596679908845066867013100361015083681057410510680636281760383900534096329900108 : Int) * (168256811810521448772589433402059058182806615426433558419893160588455975300586681944361850841617530451787859317431507843739103826364785 : Int) = (2275432618157900604114482219222923138068586152602917443193359817690133734026200722030167362114821021361272563520767801068192659800216 : Int) * 1 * 168256811810521448772589433402059058182806615426433558419893160588455975300586681944361850841617530451787859317431507843739103826364785 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogH0)) = N3.frac (2275432618157900604114482219222923138068586152602917443193359817690133734026200722030167362114821021361272563520767801068192659800216) (168256811810521448772589433402059058182806615426433558419893160588455975300586681944361850841617530451787859317431507843739103826364785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3386540911691160008256600495053432077413933197419019036040677512783751405475562412574020279768788891503140641257863111628277711521753235573685281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3748889909854133307555957303389564732229698370418141835993873021641597920087058698472594246398661795308217547047528219960716385682186292821495455886808432103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7485159687 : Int) * (30932344561431373605329397343231434080820510493117841466035869105289057839592359925118473240063416555328442431451675681 : Int) * (3748889909854133307555957303389564732229698370418141835993873021641597920087058698472594246398661795308217547047528219960716385682186292821495455886808432103 : Int) = (231533538535619812727647453349560832692955585025846157882028667122918414223128045024691134595510958923432862332402343696019471847 : Int) * 1106996787463 * 3386540911691160008256600495053432077413933197419019036040677512783751405475562412574020279768788891503140641257863111628277711521753235573685281 := rfl
  have hBridge31 : (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogP6) = N3.frac (231533538535619812727647453349560832692955585025846157882028667122918414223128045024691134595510958923432862332402343696019471847) (3748889909854133307555957303389564732229698370418141835993873021641597920087058698472594246398661795308217547047528219960716385682186292821495455886808432103) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1106996787463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (7485159687 : Int) * (7485159687 : Int) * (1225441887453402393976369 : Int) = (56027615539889937969 : Int) * 1106996787463 * 1106996787463 := rfl
  have hBridge36 : (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogY) = N3.frac (56027615539889937969) (1225441887453402393976369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G020082P05LogY ^ 2) = (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogY) := pow_two q11EdgeS004G020082P05LogY
  have hBridge38 : (q11EdgeS004G020082P05LogY ^ 2) = N3.frac (56027615539889937969) (1225441887453402393976369) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1225441887453402393976369 - (56027615539889937969 : Int) * 1) * (1225441887453402393976369 : Int) = (1225385859837862504038400 : Int) * 1 * 1225441887453402393976369 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G020082P05LogY ^ 2)) = N3.frac (1225385859837862504038400) (1225441887453402393976369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3748889909854133307555957303389564732229698370418141835993873021641597920087058698472594246398661795308217547047528219960716385682186292821495455886808432103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1225441887453402393976369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3748718509345695352858278812573435713584133435686728103162979751920128842978798705164728295543318329400334374952932766665764133134553728553615937535528140800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1225385859837862504038400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (231533538535619812727647453349560832692955585025846157882028667122918414223128045024691134595510958923432862332402343696019471847 : Int) * 1225441887453402393976369 * (3748718509345695352858278812573435713584133435686728103162979751920128842978798705164728295543318329400334374952932766665764133134553728553615937535528140800 : Int) = (231533538535619812727647453349560832692955585025846157882028667122918414223128045024691134595510958923432862332402343696019471847 : Int) * 3748889909854133307555957303389564732229698370418141835993873021641597920087058698472594246398661795308217547047528219960716385682186292821495455886808432103 * (1225385859837862504038400 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogP6) / ((1 : Rat) - (q11EdgeS004G020082P05LogY ^ 2))) = N3.frac (231533538535619812727647453349560832692955585025846157882028667122918414223128045024691134595510958923432862332402343696019471847) (3748718509345695352858278812573435713584133435686728103162979751920128842978798705164728295543318329400334374952932766665764133134553728553615937535528140800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3748718509345695352858278812573435713584133435686728103162979751920128842978798705164728295543318329400334374952932766665764133134553728553615937535528140800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1874359254672847676429139406286717856792066717843364051581489875960064421489399352582364147771659164700167187476466383332882066567276864276807968767764070400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (231533538535619812727647453349560832692955585025846157882028667122918414223128045024691134595510958923432862332402343696019471847 : Int) * (1874359254672847676429139406286717856792066717843364051581489875960064421489399352582364147771659164700167187476466383332882066567276864276807968767764070400 : Int) = (231533538535619812727647453349560832692955585025846157882028667122918414223128045024691134595510958923432862332402343696019471847 : Int) * 1 * 3748718509345695352858278812573435713584133435686728103162979751920128842978798705164728295543318329400334374952932766665764133134553728553615937535528140800 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogP6) / ((1 : Rat) - (q11EdgeS004G020082P05LogY ^ 2)))) = N3.frac (231533538535619812727647453349560832692955585025846157882028667122918414223128045024691134595510958923432862332402343696019471847) (1874359254672847676429139406286717856792066717843364051581489875960064421489399352582364147771659164700167187476466383332882066567276864276807968767764070400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G020082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G020082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G020082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G020082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1114481947151 : Int) * 549755813888 - (557240973575 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G020082P05LogUp - q11EdgeS004G020082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1114481947150 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (557240973575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1114481947150 : Int) = (1 : Int) * 1099511627776 * (557240973575 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G020082P05LogUp - q11EdgeS004G020082P05LogDown) / q11EdgeS004G020082P05LogDown) = N3.frac (1) (1114481947150) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (168256811810521448772589433402059058182806615426433558419893160588455975300586681944361850841617530451787859317431507843739103826364785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1874359254672847676429139406286717856792066717843364051581489875960064421489399352582364147771659164700167187476466383332882066567276864276807968767764070400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1874359254672847676429139406286717856792066717843364051581489875960064421489399352582364147771659164700167187476466383332882066567276864276807968767764070400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2275432618157900604114482219222923138068586152602917443193359817690133734026200722030167362114821021361272563520767801068192659800216 : Int) * 1874359254672847676429139406286717856792066717843364051581489875960064421489399352582364147771659164700167187476466383332882066567276864276807968767764070400 - (231533538535619812727647453349560832692955585025846157882028667122918414223128045024691134595510958923432862332402343696019471847 : Int) * 168256811810521448772589433402059058182806615426433558419893160588455975300586681944361850841617530451787859317431507843739103826364785) * (1874359254672847676429139406286717856792066717843364051581489875960064421489399352582364147771659164700167187476466383332882066567276864276807968767764070400 : Int) = (25348026866404888187544316210525044556132382503285952496757523290821925559026909970305155885192895878495568000380052333305139369763044138517580991591367193 : Int) * 168256811810521448772589433402059058182806615426433558419893160588455975300586681944361850841617530451787859317431507843739103826364785 * 1874359254672847676429139406286717856792066717843364051581489875960064421489399352582364147771659164700167187476466383332882066567276864276807968767764070400 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogP6) / ((1 : Rat) - (q11EdgeS004G020082P05LogY ^ 2))))) = N3.frac (25348026866404888187544316210525044556132382503285952496757523290821925559026909970305155885192895878495568000380052333305139369763044138517580991591367193) (1874359254672847676429139406286717856792066717843364051581489875960064421489399352582364147771659164700167187476466383332882066567276864276807968767764070400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G020082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1874359254672847676429139406286717856792066717843364051581489875960064421489399352582364147771659164700167187476466383332882066567276864276807968767764070400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (35750565617997125176031864286169392715302786213748246223096654433442390851772296001097948985512908262255996465234115282685891467423951421295318007808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((25348026866404888187544316210525044556132382503285952496757523290821925559026909970305155885192895878495568000380052333305139369763044138517580991591367193 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1874359254672847676429139406286717856792066717843364051581489875960064421489399352582364147771659164700167187476466383332882066567276864276807968767764070400) * (35750565617997125176031864286169392715302786213748246223096654433442390851772296001097948985512908262255996465234115282685891467423951421295318007808000000000000000000000 : Int) = (25263879005419344911391448226769671649464439004651686094618833347588776945439275618223789350765859613665412932772119944161071043101746814071922278577382268997924740131061 : Int) * 1874359254672847676429139406286717856792066717843364051581489875960064421489399352582364147771659164700167187476466383332882066567276864276807968767764070400 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogP6) / ((1 : Rat) - (q11EdgeS004G020082P05LogY ^ 2))))) + ((q11EdgeS004G020082P05LogK : Rat) * L2.lo)) = N3.frac (25263879005419344911391448226769671649464439004651686094618833347588776945439275618223789350765859613665412932772119944161071043101746814071922278577382268997924740131061) (35750565617997125176031864286169392715302786213748246223096654433442390851772296001097948985512908262255996465234115282685891467423951421295318007808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (168256811810521448772589433402059058182806615426433558419893160588455975300586681944361850841617530451787859317431507843739103826364785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1874359254672847676429139406286717856792066717843364051581489875960064421489399352582364147771659164700167187476466383332882066567276864276807968767764070400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1874359254672847676429139406286717856792066717843364051581489875960064421489399352582364147771659164700167187476466383332882066567276864276807968767764070400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2275432618157900604114482219222923138068586152602917443193359817690133734026200722030167362114821021361272563520767801068192659800216 : Int) * 1874359254672847676429139406286717856792066717843364051581489875960064421489399352582364147771659164700167187476466383332882066567276864276807968767764070400 + (231533538535619812727647453349560832692955585025846157882028667122918414223128045024691134595510958923432862332402343696019471847 : Int) * 168256811810521448772589433402059058182806615426433558419893160588455975300586681944361850841617530451787859317431507843739103826364785) * (1874359254672847676429139406286717856792066717843364051581489875960064421489399352582364147771659164700167187476466383332882066567276864276807968767764070400 : Int) = (25348026866404888187544316673592121627372007958580859195879188676733095610719225734362490131029724324751658049762321524327057216628768803322268383630310887 : Int) * 168256811810521448772589433402059058182806615426433558419893160588455975300586681944361850841617530451787859317431507843739103826364785 * 1874359254672847676429139406286717856792066717843364051581489875960064421489399352582364147771659164700167187476466383332882066567276864276807968767764070400 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogP6) / ((1 : Rat) - (q11EdgeS004G020082P05LogY ^ 2))))) = N3.frac (25348026866404888187544316673592121627372007958580859195879188676733095610719225734362490131029724324751658049762321524327057216628768803322268383630310887) (1874359254672847676429139406286717856792066717843364051581489875960064421489399352582364147771659164700167187476466383332882066567276864276807968767764070400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1874359254672847676429139406286717856792066717843364051581489875960064421489399352582364147771659164700167187476466383332882066567276864276807968767764070400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1114481947150 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1874359254672847676429139406286717856792066717843364051581489875960064421489399352582364147771659164700167187476466383332882066567276864276807968767764070400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((25348026866404888187544316673592121627372007958580859195879188676733095610719225734362490131029724324751658049762321524327057216628768803322268383630310887 : Int) * 1114481947150 + (1 : Int) * 1874359254672847676429139406286717856792066717843364051581489875960064421489399352582364147771659164700167187476466383332882066567276864276807968767764070400) * (1874359254672847676429139406286717856792066717843364051581489875960064421489399352582364147771659164700167187476466383332882066567276864276807968767764070400 : Int) = (25348026868086709287891467035622227128921421599786888235004090442156447606161249365610323890597288754610049017688344414213817266452947838762175791085895143 : Int) * 1874359254672847676429139406286717856792066717843364051581489875960064421489399352582364147771659164700167187476466383332882066567276864276807968767764070400 * 1114481947150 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogP6) / ((1 : Rat) - (q11EdgeS004G020082P05LogY ^ 2))))) + ((q11EdgeS004G020082P05LogUp - q11EdgeS004G020082P05LogDown) / q11EdgeS004G020082P05LogDown)) = N3.frac (25348026868086709287891467035622227128921421599786888235004090442156447606161249365610323890597288754610049017688344414213817266452947838762175791085895143) (1874359254672847676429139406286717856792066717843364051581489875960064421489399352582364147771659164700167187476466383332882066567276864276807968767764070400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G020082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1874359254672847676429139406286717856792066717843364051581489875960064421489399352582364147771659164700167187476466383332882066567276864276807968767764070400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (35750565617997125176031864286169392715302786213748246223096654433442390851772296001097948985512908262255996465234115282685891467423951421295318007808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((25348026868086709287891467035622227128921421599786888235004090442156447606161249365610323890597288754610049017688344414213817266452947838762175791085895143 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1874359254672847676429139406286717856792066717843364051581489875960064421489399352582364147771659164700167187476466383332882066567276864276807968767764070400) * (35750565617997125176031864286169392715302786213748246223096654433442390851772296001097948985512908262255996465234115282685891467423951421295318007808000000000000000000000 : Int) = (25263879005451423103191022317341457199567019618794822187663851236023718925776720481948788443380868773300896582313592402916732913756165188773946297171395574934295741732619 : Int) * 1874359254672847676429139406286717856792066717843364051581489875960064421489399352582364147771659164700167187476466383332882066567276864276807968767764070400 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogP6) / ((1 : Rat) - (q11EdgeS004G020082P05LogY ^ 2))))) + ((q11EdgeS004G020082P05LogUp - q11EdgeS004G020082P05LogDown) / q11EdgeS004G020082P05LogDown)) + ((q11EdgeS004G020082P05LogK : Rat) * L2.hi)) = N3.frac (25263879005451423103191022317341457199567019618794822187663851236023718925776720481948788443380868773300896582313592402916732913756165188773946297171395574934295741732619) (35750565617997125176031864286169392715302786213748246223096654433442390851772296001097948985512908262255996465234115282685891467423951421295318007808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (35750565617997125176031864286169392715302786213748246223096654433442390851772296001097948985512908262255996465234115282685891467423951421295318007808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (776992706241 : Int) * 35750565617997125176031864286169392715302786213748246223096654433442390851772296001097948985512908262255996465234115282685891467423951421295318007808000000000000000000000 ≤ (25263879005419344911391448226769671649464439004651686094618833347588776945439275618223789350765859613665412932772119944161071043101746814071922278577382268997924740131061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10500944320561983582356340325061094683524900645861240719813462461101713352349669339269441940501418091090350743365906909033187835273830706537823833180531387444671687950336 rfl
  have hInt114 : (25263879005419344911391448226769671649464439004651686094618833347588776945439275618223789350765859613665412932772119944161071043101746814071922278577382268997924740131061 : Int) * 1099511627776 < ((776992706241 : Int)+1) * 35750565617997125176031864286169392715302786213748246223096654433442390851772296001097948985512908262255996465234115282685891467423951421295318007808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25249621297435141593675523961108298031777885567887005503283191972340677499422626661828507045011490171165645721868208373652703632150120714757494174627468612555328312049663 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogP6) / ((1 : Rat) - (q11EdgeS004G020082P05LogY ^ 2))))) + ((q11EdgeS004G020082P05LogK : Rat) * L2.lo))) = N3.frac (776992706241) 1099511627776 := root129_rdn_cert (776992706241 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (35750565617997125176031864286169392715302786213748246223096654433442390851772296001097948985512908262255996465234115282685891467423951421295318007808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((776992706243 : Int)-1) * 35750565617997125176031864286169392715302786213748246223096654433442390851772296001097948985512908262255996465234115282685891467423951421295318007808000000000000000000000 < (25263879005451423103191022317341457199567019618794822187663851236023718925776720481948788443380868773300896582313592402916732913756165188773946297171395574934295741732619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10020723584225301474423260810975716803003447553537605456858229904600310379501620483423194554948972145211853424442598485844009902996606931394966724074895240617211245625343 rfl
  have hInt118 : (25263879005451423103191022317341457199567019618794822187663851236023718925776720481948788443380868773300896582313592402916732913756165188773946297171395574934295741732619 : Int) * 1099511627776 ≤ (776992706243 : Int) * 35750565617997125176031864286169392715302786213748246223096654433442390851772296001097948985512908262255996465234115282685891467423951421295318007808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25729842033771823701608603475193675912299338660210640766238424528842080472270675517674754430563936117044143040791516796841881564427344489900351283733104759382788754374656 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogP6) / ((1 : Rat) - (q11EdgeS004G020082P05LogY ^ 2))))) + ((q11EdgeS004G020082P05LogUp - q11EdgeS004G020082P05LogDown) / q11EdgeS004G020082P05LogDown)) + ((q11EdgeS004G020082P05LogK : Rat) * L2.hi))) = N3.frac (776992706243) 1099511627776 := root129_rup_cert (776992706243 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G020082P05LogPositive.lo = N3.frac (776992706241) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G020082P05LogPositive.hi = N3.frac (776992706243) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (776992706241 : Int) * 1099511627776 = (776992706241 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogP6) / ((1 : Rat) - (q11EdgeS004G020082P05LogY ^ 2))))) + ((q11EdgeS004G020082P05LogK : Rat) * L2.lo))) = q11EdgeS004G020082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (776992706243 : Int) * 1099511627776 = (776992706243 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G020082P05LogY * q11EdgeS004G020082P05LogP6) / ((1 : Rat) - (q11EdgeS004G020082P05LogY ^ 2))))) + ((q11EdgeS004G020082P05LogUp - q11EdgeS004G020082P05LogDown) / q11EdgeS004G020082P05LogDown)) + ((q11EdgeS004G020082P05LogK : Rat) * L2.hi))) = q11EdgeS004G020082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G020082P05LogValue : QI := ⟨((776992706241 : Rat) / 1099511627776), ((776992706243 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G020082P05LogValue_exact : logI q11EdgeS004G020082P05LogArgument = q11EdgeS004G020082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G020082P05LogArgument q11EdgeS004G020082P05LogK q11EdgeS004G020082P05LogPositive q11EdgeS004G020082P05LogValue q11EdgeS004G020082P05LogK_exact q11EdgeS004G020082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P05LogArgument = N3.frac (16801006833393551524371341014056666165229849) (8287663348381824589838969606623834506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8287663348381824589838969606623834506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8287663348381824589838969606623834506249999 rfl
  have hInt7 : (0 : Int) * 8287663348381824589838969606623834506250000 < (16801006833393551524371341014056666165229849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16801006833393551524371341014056666165229848 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G020082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082P05LogPositive.lo = N3.frac (776992706241) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G020082P05LogPositive.hi = N3.frac (776992706243) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G020082P05LogValue.lo = N3.frac (776992706241) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G020082P05LogValue.hi = N3.frac (776992706243) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (776992706241 : Int) * 1099511627776 = (776992706241 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G020082P05LogPositive.lo = q11EdgeS004G020082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (776992706243 : Int) * 1099511627776 = (776992706243 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G020082P05LogPositive.hi = q11EdgeS004G020082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G020082P05AtanMagnitude : Rat := ((3440123273983305101957 : Rat) / 2228577728775000000000)
def q11EdgeS004G020082P05AtanReduced : Rat := ((2228577728775000000000 : Rat) / 3440123273983305101957)
def q11EdgeS004G020082P05AtanRatio : Rat := ((-1406058906849915305871 : Rat) / 20446226282258220407828)
def q11EdgeS004G020082P05AtanDown : Rat := ((-37805952455 : Rat) / 549755813888)
def q11EdgeS004G020082P05AtanUp : Rat := ((-75611904909 : Rat) / 1099511627776)
def q11EdgeS004G020082P05AtanIndex : Nat := 3
theorem q11EdgeS004G020082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G020082P05AtanArgument = q11EdgeS004G020082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G020082P05AtanArgument = N3.frac (3440123273983305101957) (2228577728775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2228577728775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2228577728774999999999 rfl
  have hInt5 : (0 : Int) * 2228577728775000000000 ≤ (3440123273983305101957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3440123273983305101957 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G020082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G020082P05AtanMagnitude = N3.frac (3440123273983305101957) (2228577728775000000000) := rfl
  have hInt8 : (2228577728775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2228577728775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3440123273983305101957 : Int) * 2228577728775000000000 = (3440123273983305101957 : Int) * 2228577728775000000000 := rfl
  have hBridge11 : q11EdgeS004G020082P05AtanArgument = q11EdgeS004G020082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G020082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G020082P05AtanMagnitude = q11EdgeS004G020082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G020082P05AtanMagnitude = N3.frac (3440123273983305101957) (2228577728775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2228577728775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2228577728774999999999 rfl
  have hInt5 : (1 : Int) * 2228577728775000000000 < (3440123273983305101957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1211545545208305101956 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G020082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2228577728775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3440123273983305101957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3440123273983305101957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2228577728775000000000 * (3440123273983305101957 : Int) = (2228577728775000000000 : Int) * 1 * (3440123273983305101957 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G020082P05AtanMagnitude) = N3.frac (2228577728775000000000) (3440123273983305101957) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G020082P05AtanReduced = N3.frac (2228577728775000000000) (3440123273983305101957) := rfl
  have hInt14 : (3440123273983305101957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3440123273983305101957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2228577728775000000000 : Int) * 3440123273983305101957 = (2228577728775000000000 : Int) * 3440123273983305101957 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G020082P05AtanMagnitude) = q11EdgeS004G020082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G020082P05AtanIndex_exact : atIdx q11EdgeS004G020082P05AtanReduced = q11EdgeS004G020082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G020082P05AtanReduced = N3.frac (2228577728775000000000) (3440123273983305101957) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3440123273983305101957 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3440123273983305101956 rfl
  have hInt12 : (1 : Int) * 3440123273983305101957 ≤ (2228577728775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14388498556216694898043 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G020082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (3440123273983305101957 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3440123273983305101956 rfl
  have hInt24 : (3 : Int) * 3440123273983305101957 ≤ (2228577728775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7508252008250084694129 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G020082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (3440123273983305101957 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3440123273983305101956 rfl
  have hInt36 : (5 : Int) * 3440123273983305101957 ≤ (2228577728775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 628005460283474490215 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G020082P05AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G020082P05AtanIndex]
theorem q11EdgeS004G020082P05AtanRatio_exact : (q11EdgeS004G020082P05AtanReduced - (q11EdgeS004G020082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G020082P05AtanReduced * ((q11EdgeS004G020082P05AtanIndex : Rat) / 4)) = q11EdgeS004G020082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G020082P05AtanReduced = N3.frac (2228577728775000000000) (3440123273983305101957) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G020082P05AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G020082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G020082P05AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G020082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3440123273983305101957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13760493095933220407828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2228577728775000000000 : Int) * 4 - (3 : Int) * 3440123273983305101957) * (13760493095933220407828 : Int) = (-1406058906849915305871 : Int) * 3440123273983305101957 * 4 := rfl
  have hBridge16 : (q11EdgeS004G020082P05AtanReduced - ((q11EdgeS004G020082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1406058906849915305871) (13760493095933220407828) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3440123273983305101957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3440123273983305101957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2228577728775000000000 : Int) * (3 : Int) * (3440123273983305101957 : Int) = (1671433296581250000000 : Int) * 3440123273983305101957 * 4 := rfl
  have hBridge22 : (q11EdgeS004G020082P05AtanReduced * ((q11EdgeS004G020082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (1671433296581250000000) (3440123273983305101957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3440123273983305101957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3440123273983305101957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3440123273983305101957 + (1671433296581250000000 : Int) * 1) * (3440123273983305101957 : Int) = (5111556570564555101957 : Int) * 1 * 3440123273983305101957 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G020082P05AtanReduced * ((q11EdgeS004G020082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5111556570564555101957) (3440123273983305101957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (13760493095933220407828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3440123273983305101957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20446226282258220407828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5111556570564555101957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1406058906849915305871 : Int) * 3440123273983305101957 * (20446226282258220407828 : Int) = (-1406058906849915305871 : Int) * 13760493095933220407828 * (5111556570564555101957 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G020082P05AtanReduced - ((q11EdgeS004G020082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082P05AtanReduced * ((q11EdgeS004G020082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1406058906849915305871) (20446226282258220407828) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G020082P05AtanRatio = N3.frac (-1406058906849915305871) (20446226282258220407828) := rfl
  have hInt35 : (20446226282258220407828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (20446226282258220407828 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1406058906849915305871 : Int) * 20446226282258220407828 = (-1406058906849915305871 : Int) * 20446226282258220407828 := rfl
  have hBridge38 : ((q11EdgeS004G020082P05AtanReduced - ((q11EdgeS004G020082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G020082P05AtanReduced * ((q11EdgeS004G020082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G020082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G020082P05AtanDown_exact : rdn q11EdgeS004G020082P05AtanRatio = q11EdgeS004G020082P05AtanDown := by
  have hBridge1 : q11EdgeS004G020082P05AtanRatio = N3.frac (-1406058906849915305871) (20446226282258220407828) := rfl
  have hInt2 : 0 < (20446226282258220407828 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-75611904910 : Int) * 20446226282258220407828 ≤ (-1406058906849915305871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2957847056552016162584 rfl
  have hInt4 : (-1406058906849915305871 : Int) * 1099511627776 < ((-75611904910 : Int)+1) * 20446226282258220407828 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17488379225706204245243 rfl
  have hBridge5 : (rdn q11EdgeS004G020082P05AtanRatio) = N3.frac (-75611904910) 1099511627776 := root129_rdn_cert (-75611904910 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082P05AtanDown = N3.frac (-37805952455) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-75611904910 : Int) * 549755813888 = (-37805952455 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G020082P05AtanRatio) = q11EdgeS004G020082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G020082P05AtanUp_exact : rup q11EdgeS004G020082P05AtanRatio = q11EdgeS004G020082P05AtanUp := by
  have hBridge1 : q11EdgeS004G020082P05AtanRatio = N3.frac (-1406058906849915305871) (20446226282258220407828) := rfl
  have hInt2 : 0 < (20446226282258220407828 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-75611904909 : Int)-1) * 20446226282258220407828 < (-1406058906849915305871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2957847056552016162583 rfl
  have hInt4 : (-1406058906849915305871 : Int) * 1099511627776 ≤ (-75611904909 : Int) * 20446226282258220407828 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17488379225706204245244 rfl
  have hBridge5 : (rup q11EdgeS004G020082P05AtanRatio) = N3.frac (-75611904909) 1099511627776 := root129_rup_cert (-75611904909 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G020082P05AtanUp = N3.frac (-75611904909) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-75611904909 : Int) * 1099511627776 = (-75611904909 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G020082P05AtanRatio) = q11EdgeS004G020082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G020082P05AtanH0 : Rat := ((1744810763367765469900657481993680936574730921535963480807215080636908500876879191177065163240205276859656081266145841457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS004G020082P05AtanH1 : Rat := ((1921944025261245721503764673427473106243964288483015724552042871963663382420460864321619854776191 : Rat) / (693 * 2 ^ 312))
def q11EdgeS004G020082P05AtanH2 : Rat := ((19067252015155011849713203875566517587640731618361043683530079139713903637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G020082P05AtanH3 : Rat := ((9009907898335670695408300742266915693935503375839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G020082P05AtanH4 : Rat := ((3311682393570962745698759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G020082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G020082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G020082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G020082P05AtanP1 : Rat := ((1429290041029720527025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G020082P05AtanP2 : Rat := ((2042870021386740187581091025776643755350625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G020082P05AtanP3 : Rat := ((2919853776686239933243312222778688595138068487970320738663140625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G020082P05AtanP4 : Rat := ((4173317924280660311400222698752745012888729144817767983450013354006371458316687890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G020082P05AtanP5 : Rat := ((5964881747225173080140797336979256802643576599782975986460218520250620050543045881124699549086810556640625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G020082P05AtanP6 : Rat := ((8525546077228898697115871486832399829658706540357833848566248720618485020934606182682774405662750543403751595735317988525390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G020082P05AtanH6_exact : hsum (-q11EdgeS004G020082P05AtanDown ^ 2) 6 0 = q11EdgeS004G020082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G020082P05AtanDown = N3.frac (-37805952455) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37805952455 : Int) * (-37805952455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1429290041029720527025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanDown) = N3.frac (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P05AtanDown ^ 2) = (q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanDown) := pow_two q11EdgeS004G020082P05AtanDown
  have hBridge8 : (q11EdgeS004G020082P05AtanDown ^ 2) = N3.frac (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P05AtanDown ^ 2)) = N3.frac (-1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G020082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G020082P05AtanH5_exact : hsum (-q11EdgeS004G020082P05AtanDown ^ 2) 5 1 = q11EdgeS004G020082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G020082P05AtanDown = N3.frac (-37805952455) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37805952455 : Int) * (-37805952455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1429290041029720527025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanDown) = N3.frac (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P05AtanDown ^ 2) = (q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanDown) := pow_two q11EdgeS004G020082P05AtanDown
  have hBridge8 : (q11EdgeS004G020082P05AtanDown ^ 2) = N3.frac (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P05AtanDown ^ 2)) = N3.frac (-1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1429290041029720527025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P05AtanDown ^ 2)) * q11EdgeS004G020082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082P05AtanDown ^ 2)) * q11EdgeS004G020082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G020082P05AtanDown ^ 2)) * q11EdgeS004G020082P05AtanH6)) = q11EdgeS004G020082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P05AtanDown ^ 2) 5 0 q11EdgeS004G020082P05AtanH6 q11EdgeS004G020082P05AtanH5 q11EdgeS004G020082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6c53572afb63b99c : q11EdgeS004G020082P05AtanH4 = N3.frac (3311682393570962745698759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G020082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P05AtanH4_exact : hsum (-q11EdgeS004G020082P05AtanDown ^ 2) 4 2 = q11EdgeS004G020082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G020082P05AtanDown = N3.frac (-37805952455) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37805952455 : Int) * (-37805952455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1429290041029720527025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanDown) = N3.frac (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P05AtanDown ^ 2) = (q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanDown) := pow_two q11EdgeS004G020082P05AtanDown
  have hBridge8 : (q11EdgeS004G020082P05AtanDown ^ 2) = N3.frac (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P05AtanDown ^ 2)) = N3.frac (-1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P05AtanH4 = N3.frac (3311682393570962745698759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6c53572afb63b99c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1429290041029720527025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1429290041029720527025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P05AtanDown ^ 2)) * q11EdgeS004G020082P05AtanH5) = N3.frac (-1429290041029720527025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1429290041029720527025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3311682393570962745698759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082P05AtanDown ^ 2)) * q11EdgeS004G020082P05AtanH5)) = N3.frac (3311682393570962745698759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3311682393570962745698759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3311682393570962745698759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G020082P05AtanDown ^ 2)) * q11EdgeS004G020082P05AtanH5)) = q11EdgeS004G020082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P05AtanDown ^ 2) 4 1 q11EdgeS004G020082P05AtanH5 q11EdgeS004G020082P05AtanH4 q11EdgeS004G020082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1a5a9f5cf64dd354 : q11EdgeS004G020082P05AtanH3 = N3.frac (9009907898335670695408300742266915693935503375839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G020082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P05AtanH3_exact : hsum (-q11EdgeS004G020082P05AtanDown ^ 2) 3 3 = q11EdgeS004G020082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G020082P05AtanDown = N3.frac (-37805952455) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37805952455 : Int) * (-37805952455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1429290041029720527025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanDown) = N3.frac (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P05AtanDown ^ 2) = (q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanDown) := pow_two q11EdgeS004G020082P05AtanDown
  have hBridge8 : (q11EdgeS004G020082P05AtanDown ^ 2) = N3.frac (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P05AtanDown ^ 2)) = N3.frac (-1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P05AtanH3 = N3.frac (9009907898335670695408300742266915693935503375839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1a5a9f5cf64dd354
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P05AtanH4 = N3.frac (3311682393570962745698759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6c53572afb63b99c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1429290041029720527025 : Int) * (3311682393570962745698759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4733354664184444425285594309297927169368461975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P05AtanDown ^ 2)) * q11EdgeS004G020082P05AtanH4) = N3.frac (-4733354664184444425285594309297927169368461975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4733354664184444425285594309297927169368461975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9009907898335670695408300742266915693935503375839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082P05AtanDown ^ 2)) * q11EdgeS004G020082P05AtanH4)) = N3.frac (9009907898335670695408300742266915693935503375839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9009907898335670695408300742266915693935503375839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9009907898335670695408300742266915693935503375839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G020082P05AtanDown ^ 2)) * q11EdgeS004G020082P05AtanH4)) = q11EdgeS004G020082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P05AtanDown ^ 2) 3 2 q11EdgeS004G020082P05AtanH4 q11EdgeS004G020082P05AtanH3 q11EdgeS004G020082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_63f44441504bafa6 : q11EdgeS004G020082P05AtanH2 = N3.frac (19067252015155011849713203875566517587640731618361043683530079139713903637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G020082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P05AtanH2_exact : hsum (-q11EdgeS004G020082P05AtanDown ^ 2) 2 4 = q11EdgeS004G020082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G020082P05AtanDown = N3.frac (-37805952455) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37805952455 : Int) * (-37805952455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1429290041029720527025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanDown) = N3.frac (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P05AtanDown ^ 2) = (q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanDown) := pow_two q11EdgeS004G020082P05AtanDown
  have hBridge8 : (q11EdgeS004G020082P05AtanDown ^ 2) = N3.frac (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P05AtanDown ^ 2)) = N3.frac (-1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P05AtanH2 = N3.frac (19067252015155011849713203875566517587640731618361043683530079139713903637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_63f44441504bafa6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P05AtanH3 = N3.frac (9009907898335670695408300742266915693935503375839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1a5a9f5cf64dd354
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1429290041029720527025 : Int) * (9009907898335670695408300742266915693935503375839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-12877771629686193811187874933079393310748490499053569476087601731548975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P05AtanDown ^ 2)) * q11EdgeS004G020082P05AtanH3) = N3.frac (-12877771629686193811187874933079393310748490499053569476087601731548975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-12877771629686193811187874933079393310748490499053569476087601731548975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19067252015155011849713203875566517587640731618361043683530079139713903637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082P05AtanDown ^ 2)) * q11EdgeS004G020082P05AtanH3)) = N3.frac (19067252015155011849713203875566517587640731618361043683530079139713903637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19067252015155011849713203875566517587640731618361043683530079139713903637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19067252015155011849713203875566517587640731618361043683530079139713903637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G020082P05AtanDown ^ 2)) * q11EdgeS004G020082P05AtanH3)) = q11EdgeS004G020082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P05AtanDown ^ 2) 2 3 q11EdgeS004G020082P05AtanH3 q11EdgeS004G020082P05AtanH2 q11EdgeS004G020082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_91d6b15d3c6e387f : q11EdgeS004G020082P05AtanH1 = N3.frac (1921944025261245721503764673427473106243964288483015724552042871963663382420460864321619854776191) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G020082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P05AtanH1_exact : hsum (-q11EdgeS004G020082P05AtanDown ^ 2) 1 5 = q11EdgeS004G020082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G020082P05AtanDown = N3.frac (-37805952455) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37805952455 : Int) * (-37805952455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1429290041029720527025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanDown) = N3.frac (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P05AtanDown ^ 2) = (q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanDown) := pow_two q11EdgeS004G020082P05AtanDown
  have hBridge8 : (q11EdgeS004G020082P05AtanDown ^ 2) = N3.frac (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P05AtanDown ^ 2)) = N3.frac (-1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P05AtanH1 = N3.frac (1921944025261245721503764673427473106243964288483015724552042871963663382420460864321619854776191) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_91d6b15d3c6e387f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P05AtanH2 = N3.frac (19067252015155011849713203875566517587640731618361043683530079139713903637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_63f44441504bafa6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1429290041029720527025 : Int) * (19067252015155011849713203875566517587640731618361043683530079139713903637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-5450526683012985657368194248958684667069870362245173329857953844667698264414006988162340857985 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P05AtanDown ^ 2)) * q11EdgeS004G020082P05AtanH2) = N3.frac (-5450526683012985657368194248958684667069870362245173329857953844667698264414006988162340857985) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-5450526683012985657368194248958684667069870362245173329857953844667698264414006988162340857985 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1921944025261245721503764673427473106243964288483015724552042871963663382420460864321619854776191 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082P05AtanDown ^ 2)) * q11EdgeS004G020082P05AtanH2)) = N3.frac (1921944025261245721503764673427473106243964288483015724552042871963663382420460864321619854776191) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1921944025261245721503764673427473106243964288483015724552042871963663382420460864321619854776191 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1921944025261245721503764673427473106243964288483015724552042871963663382420460864321619854776191 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G020082P05AtanDown ^ 2)) * q11EdgeS004G020082P05AtanH2)) = q11EdgeS004G020082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P05AtanDown ^ 2) 1 4 q11EdgeS004G020082P05AtanH2 q11EdgeS004G020082P05AtanH1 q11EdgeS004G020082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d1723bfa66ab7280 : q11EdgeS004G020082P05AtanH0 = N3.frac (1744810763367765469900657481993680936574730921535963480807215080636908500876879191177065163240205276859656081266145841457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G020082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P05AtanH0_exact : hsum (-q11EdgeS004G020082P05AtanDown ^ 2) 0 6 = q11EdgeS004G020082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G020082P05AtanDown = N3.frac (-37805952455) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37805952455 : Int) * (-37805952455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1429290041029720527025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanDown) = N3.frac (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G020082P05AtanDown ^ 2) = (q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanDown) := pow_two q11EdgeS004G020082P05AtanDown
  have hBridge8 : (q11EdgeS004G020082P05AtanDown ^ 2) = N3.frac (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G020082P05AtanDown ^ 2)) = N3.frac (-1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G020082P05AtanH0 = N3.frac (1744810763367765469900657481993680936574730921535963480807215080636908500876879191177065163240205276859656081266145841457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d1723bfa66ab7280
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G020082P05AtanH1 = N3.frac (1921944025261245721503764673427473106243964288483015724552042871963663382420460864321619854776191) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_91d6b15d3c6e387f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1429290041029720527025 : Int) * (1921944025261245721503764673427473106243964288483015724552042871963663382420460864321619854776191 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-2747015454722472122342504527888622908165674587720009809627628428197751132565093860380373696450501641399483359942061775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G020082P05AtanDown ^ 2)) * q11EdgeS004G020082P05AtanH1) = N3.frac (-2747015454722472122342504527888622908165674587720009809627628428197751132565093860380373696450501641399483359942061775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-2747015454722472122342504527888622908165674587720009809627628428197751132565093860380373696450501641399483359942061775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1744810763367765469900657481993680936574730921535963480807215080636908500876879191177065163240205276859656081266145841457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082P05AtanDown ^ 2)) * q11EdgeS004G020082P05AtanH1)) = N3.frac (1744810763367765469900657481993680936574730921535963480807215080636908500876879191177065163240205276859656081266145841457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1744810763367765469900657481993680936574730921535963480807215080636908500876879191177065163240205276859656081266145841457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1744810763367765469900657481993680936574730921535963480807215080636908500876879191177065163240205276859656081266145841457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G020082P05AtanDown ^ 2)) * q11EdgeS004G020082P05AtanH1)) = q11EdgeS004G020082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G020082P05AtanDown ^ 2) 0 5 q11EdgeS004G020082P05AtanH1 q11EdgeS004G020082P05AtanH0 q11EdgeS004G020082P05AtanH1_exact hBridge33
theorem q11EdgeS004G020082P05AtanP0_exact : (q11EdgeS004G020082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G020082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G020082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G020082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_04ee308f594b91fa : q11EdgeS004G020082P05AtanP1 = N3.frac (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G020082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P05AtanP1_exact : (q11EdgeS004G020082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G020082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G020082P05AtanP1 = N3.frac (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_04ee308f594b91fa
  have hBridge2 : q11EdgeS004G020082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G020082P05AtanDown = N3.frac (-37805952455) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37805952455 : Int) * (-37805952455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1429290041029720527025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanDown) = N3.frac (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P05AtanDown ^ 2) = (q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanDown) := pow_two q11EdgeS004G020082P05AtanDown
  have hBridge10 : (q11EdgeS004G020082P05AtanDown ^ 2) = N3.frac (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1429290041029720527025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1429290041029720527025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P05AtanP0 * (q11EdgeS004G020082P05AtanDown ^ 2)) = N3.frac (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1429290041029720527025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1429290041029720527025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P05AtanP0 * (q11EdgeS004G020082P05AtanDown ^ 2)) = q11EdgeS004G020082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P05AtanDown ^ 2) 0 q11EdgeS004G020082P05AtanP0 q11EdgeS004G020082P05AtanP1 q11EdgeS004G020082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6bc24ad016186c90 : q11EdgeS004G020082P05AtanP2 = N3.frac (2042870021386740187581091025776643755350625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G020082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P05AtanP2_exact : (q11EdgeS004G020082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G020082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G020082P05AtanP2 = N3.frac (2042870021386740187581091025776643755350625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6bc24ad016186c90
  have hBridge2 : q11EdgeS004G020082P05AtanP1 = N3.frac (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_04ee308f594b91fa
  have hBridge3 : q11EdgeS004G020082P05AtanDown = N3.frac (-37805952455) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37805952455 : Int) * (-37805952455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1429290041029720527025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanDown) = N3.frac (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P05AtanDown ^ 2) = (q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanDown) := pow_two q11EdgeS004G020082P05AtanDown
  have hBridge10 : (q11EdgeS004G020082P05AtanDown ^ 2) = N3.frac (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1429290041029720527025 : Int) * (1429290041029720527025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2042870021386740187581091025776643755350625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P05AtanP1 * (q11EdgeS004G020082P05AtanDown ^ 2)) = N3.frac (2042870021386740187581091025776643755350625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2042870021386740187581091025776643755350625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2042870021386740187581091025776643755350625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P05AtanP1 * (q11EdgeS004G020082P05AtanDown ^ 2)) = q11EdgeS004G020082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P05AtanDown ^ 2) 1 q11EdgeS004G020082P05AtanP1 q11EdgeS004G020082P05AtanP2 q11EdgeS004G020082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_592f8c521ed372b9 : q11EdgeS004G020082P05AtanP3 = N3.frac (2919853776686239933243312222778688595138068487970320738663140625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G020082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P05AtanP3_exact : (q11EdgeS004G020082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G020082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G020082P05AtanP3 = N3.frac (2919853776686239933243312222778688595138068487970320738663140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_592f8c521ed372b9
  have hBridge2 : q11EdgeS004G020082P05AtanP2 = N3.frac (2042870021386740187581091025776643755350625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6bc24ad016186c90
  have hBridge3 : q11EdgeS004G020082P05AtanDown = N3.frac (-37805952455) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37805952455 : Int) * (-37805952455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1429290041029720527025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanDown) = N3.frac (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P05AtanDown ^ 2) = (q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanDown) := pow_two q11EdgeS004G020082P05AtanDown
  have hBridge10 : (q11EdgeS004G020082P05AtanDown ^ 2) = N3.frac (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2042870021386740187581091025776643755350625 : Int) * (1429290041029720527025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2919853776686239933243312222778688595138068487970320738663140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P05AtanP2 * (q11EdgeS004G020082P05AtanDown ^ 2)) = N3.frac (2919853776686239933243312222778688595138068487970320738663140625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2919853776686239933243312222778688595138068487970320738663140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2919853776686239933243312222778688595138068487970320738663140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P05AtanP2 * (q11EdgeS004G020082P05AtanDown ^ 2)) = q11EdgeS004G020082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P05AtanDown ^ 2) 2 q11EdgeS004G020082P05AtanP2 q11EdgeS004G020082P05AtanP3 q11EdgeS004G020082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7f767076662b63ff : q11EdgeS004G020082P05AtanP4 = N3.frac (4173317924280660311400222698752745012888729144817767983450013354006371458316687890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G020082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P05AtanP4_exact : (q11EdgeS004G020082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G020082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G020082P05AtanP4 = N3.frac (4173317924280660311400222698752745012888729144817767983450013354006371458316687890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7f767076662b63ff
  have hBridge2 : q11EdgeS004G020082P05AtanP3 = N3.frac (2919853776686239933243312222778688595138068487970320738663140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_592f8c521ed372b9
  have hBridge3 : q11EdgeS004G020082P05AtanDown = N3.frac (-37805952455) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37805952455 : Int) * (-37805952455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1429290041029720527025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanDown) = N3.frac (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P05AtanDown ^ 2) = (q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanDown) := pow_two q11EdgeS004G020082P05AtanDown
  have hBridge10 : (q11EdgeS004G020082P05AtanDown ^ 2) = N3.frac (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2919853776686239933243312222778688595138068487970320738663140625 : Int) * (1429290041029720527025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (4173317924280660311400222698752745012888729144817767983450013354006371458316687890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P05AtanP3 * (q11EdgeS004G020082P05AtanDown ^ 2)) = N3.frac (4173317924280660311400222698752745012888729144817767983450013354006371458316687890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4173317924280660311400222698752745012888729144817767983450013354006371458316687890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (4173317924280660311400222698752745012888729144817767983450013354006371458316687890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P05AtanP3 * (q11EdgeS004G020082P05AtanDown ^ 2)) = q11EdgeS004G020082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P05AtanDown ^ 2) 3 q11EdgeS004G020082P05AtanP3 q11EdgeS004G020082P05AtanP4 q11EdgeS004G020082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c96d6a74bdad293c : q11EdgeS004G020082P05AtanP5 = N3.frac (5964881747225173080140797336979256802643576599782975986460218520250620050543045881124699549086810556640625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G020082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P05AtanP5_exact : (q11EdgeS004G020082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G020082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G020082P05AtanP5 = N3.frac (5964881747225173080140797336979256802643576599782975986460218520250620050543045881124699549086810556640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c96d6a74bdad293c
  have hBridge2 : q11EdgeS004G020082P05AtanP4 = N3.frac (4173317924280660311400222698752745012888729144817767983450013354006371458316687890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7f767076662b63ff
  have hBridge3 : q11EdgeS004G020082P05AtanDown = N3.frac (-37805952455) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37805952455 : Int) * (-37805952455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1429290041029720527025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanDown) = N3.frac (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P05AtanDown ^ 2) = (q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanDown) := pow_two q11EdgeS004G020082P05AtanDown
  have hBridge10 : (q11EdgeS004G020082P05AtanDown ^ 2) = N3.frac (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4173317924280660311400222698752745012888729144817767983450013354006371458316687890625 : Int) * (1429290041029720527025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (5964881747225173080140797336979256802643576599782975986460218520250620050543045881124699549086810556640625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P05AtanP4 * (q11EdgeS004G020082P05AtanDown ^ 2)) = N3.frac (5964881747225173080140797336979256802643576599782975986460218520250620050543045881124699549086810556640625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5964881747225173080140797336979256802643576599782975986460218520250620050543045881124699549086810556640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (5964881747225173080140797336979256802643576599782975986460218520250620050543045881124699549086810556640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P05AtanP4 * (q11EdgeS004G020082P05AtanDown ^ 2)) = q11EdgeS004G020082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P05AtanDown ^ 2) 4 q11EdgeS004G020082P05AtanP4 q11EdgeS004G020082P05AtanP5 q11EdgeS004G020082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e84627e8662c23ba : q11EdgeS004G020082P05AtanP6 = N3.frac (8525546077228898697115871486832399829658706540357833848566248720618485020934606182682774405662750543403751595735317988525390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G020082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P05AtanP6_exact : (q11EdgeS004G020082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G020082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G020082P05AtanP6 = N3.frac (8525546077228898697115871486832399829658706540357833848566248720618485020934606182682774405662750543403751595735317988525390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e84627e8662c23ba
  have hBridge2 : q11EdgeS004G020082P05AtanP5 = N3.frac (5964881747225173080140797336979256802643576599782975986460218520250620050543045881124699549086810556640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c96d6a74bdad293c
  have hBridge3 : q11EdgeS004G020082P05AtanDown = N3.frac (-37805952455) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37805952455 : Int) * (-37805952455 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1429290041029720527025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanDown) = N3.frac (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G020082P05AtanDown ^ 2) = (q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanDown) := pow_two q11EdgeS004G020082P05AtanDown
  have hBridge10 : (q11EdgeS004G020082P05AtanDown ^ 2) = N3.frac (1429290041029720527025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5964881747225173080140797336979256802643576599782975986460218520250620050543045881124699549086810556640625 : Int) * (1429290041029720527025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (8525546077228898697115871486832399829658706540357833848566248720618485020934606182682774405662750543403751595735317988525390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G020082P05AtanP5 * (q11EdgeS004G020082P05AtanDown ^ 2)) = N3.frac (8525546077228898697115871486832399829658706540357833848566248720618485020934606182682774405662750543403751595735317988525390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8525546077228898697115871486832399829658706540357833848566248720618485020934606182682774405662750543403751595735317988525390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (8525546077228898697115871486832399829658706540357833848566248720618485020934606182682774405662750543403751595735317988525390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G020082P05AtanP5 * (q11EdgeS004G020082P05AtanDown ^ 2)) = q11EdgeS004G020082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G020082P05AtanDown ^ 2) 5 q11EdgeS004G020082P05AtanP5 q11EdgeS004G020082P05AtanP6 q11EdgeS004G020082P05AtanP5_exact hBridge19
def q11EdgeS004G020082P05AtanSeries : QI := ⟨((-259174058513771413393792463497015998039471389018624431133761634145428564347099124103996976037756603571889768431591102066932385802589869703402246761667986195 : Rat) / (9009 * 2 ^ 507)), ((-259174058510337881618135202734098011087957086944616861133816470941022147547982118354985890650805406288575090046308151520594557869044732090476519439606906093 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS004G020082P05AtanShifted : QI := ⟨((1034670099699989476210620578108761998728974358868822766166138148769715048308383573589169333140058189883600042339656043591932676604532058480708914817351658997916333728212177 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1034670099701626711746925041347094098043284314370037608780084151926894436854010806215471040534916950982284081960431624750077001486619862208779244588337014820846780304448303 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G020082P05AtanPositive : QI := ⟨((1792645937708101917400165855609131299531109339674387019868326776622009024350176407237727927690166954228491897775634426813671682041179465843845727577021254727918468686292177 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1792645937709739152945469945308198366529424674197427985761789298392714404927192486279794426763434441238108365454809687705633248786458550296928886408132917162792713085115183 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G020082P05AtanValue : QI := ⟨((547532461929 : Rat) / 549755813888), ((273766230965 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_acca4c57158e4ee4 : q11EdgeS004G020082P05AtanSeries.lo = N3.frac (-259174058513771413393792463497015998039471389018624431133761634145428564347099124103996976037756603571889768431591102066932385802589869703402246761667986195) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G020082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b767b599f16a5f49 : q11EdgeS004G020082P05AtanSeries.hi = N3.frac (-259174058510337881618135202734098011087957086944616861133816470941022147547982118354985890650805406288575090046308151520594557869044732090476519439606906093) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G020082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P05AtanSeries_exact : atser q11EdgeS004G020082P05AtanRatio = q11EdgeS004G020082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G020082P05AtanRatio q11EdgeS004G020082P05AtanDown q11EdgeS004G020082P05AtanUp q11EdgeS004G020082P05AtanH0 q11EdgeS004G020082P05AtanP6 q11EdgeS004G020082P05AtanSeries
    q11EdgeS004G020082P05AtanDown_exact q11EdgeS004G020082P05AtanUp_exact q11EdgeS004G020082P05AtanH0_exact q11EdgeS004G020082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P05AtanDown = N3.frac (-37805952455) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G020082P05AtanUp = N3.frac (-75611904909) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G020082P05AtanH0 = N3.frac (1744810763367765469900657481993680936574730921535963480807215080636908500876879191177065163240205276859656081266145841457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d1723bfa66ab7280
  have hBridge7 : q11EdgeS004G020082P05AtanP6 = N3.frac (8525546077228898697115871486832399829658706540357833848566248720618485020934606182682774405662750543403751595735317988525390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e84627e8662c23ba
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-37805952455 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37805952454 rfl
  have hBridge11 : q11EdgeS004G020082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-37805952455 : Int) * (1744810763367765469900657481993680936574730921535963480807215080636908500876879191177065163240205276859656081266145841457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (-65964232762853997034654990337493120098584147774006970928013878359517953902336620510418981047896014441396269515999525883219309926935 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanH0) = N3.frac (-65964232762853997034654990337493120098584147774006970928013878359517953902336620510418981047896014441396269515999525883219309926935) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G020082P05AtanDown) = N3.frac (37805952455) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-37805952455) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (37805952455 : Int) * (8525546077228898697115871486832399829658706540357833848566248720618485020934606182682774405662750543403751595735317988525390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (322316389648627502295174083057075866513627158341565805165685269049407022895583401006654013527976829808447646696999812638497153529052734375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G020082P05AtanDown) * q11EdgeS004G020082P05AtanP6) = N3.frac (322316389648627502295174083057075866513627158341565805165685269049407022895583401006654013527976829808447646696999812638497153529052734375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (322316389648627502295174083057075866513627158341565805165685269049407022895583401006654013527976829808447646696999812638497153529052734375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (322316389648627502295174083057075866513627158341565805165685269049407022895583401006654013527976829808447646696999812638497153529052734375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G020082P05AtanDown) * q11EdgeS004G020082P05AtanP6) / (13 : Rat)) = N3.frac (322316389648627502295174083057075866513627158341565805165685269049407022895583401006654013527976829808447646696999812638497153529052734375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-65964232762853997034654990337493120098584147774006970928013878359517953902336620510418981047896014441396269515999525883219309926935 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (322316389648627502295174083057075866513627158341565805165685269049407022895583401006654013527976829808447646696999812638497153529052734375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-259174058513771413393792463497015998039471389018624431133761634145428564347099124103996976037756603571889768431591102066932385802589869703402246761667986195 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanH0) - (((-q11EdgeS004G020082P05AtanDown) * q11EdgeS004G020082P05AtanP6) / (13 : Rat))) = N3.frac (-259174058513771413393792463497015998039471389018624431133761634145428564347099124103996976037756603571889768431591102066932385802589869703402246761667986195) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-65964232762853997034654990337493120098584147774006970928013878359517953902336620510418981047896014441396269515999525883219309926935 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (322316389648627502295174083057075866513627158341565805165685269049407022895583401006654013527976829808447646696999812638497153529052734375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-259174058513770966663276410499297816928192271911473443246520172735222604707316221625863242759162808349427018655704987558494063760849552746347455494578142445 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanH0) + (((-q11EdgeS004G020082P05AtanDown) * q11EdgeS004G020082P05AtanP6) / (13 : Rat))) = N3.frac (-259174058513770966663276410499297816928192271911473443246520172735222604707316221625863242759162808349427018655704987558494063760849552746347455494578142445) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-75611904909 : Int) * 549755813888 - (-37805952455 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G020082P05AtanUp - q11EdgeS004G020082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-259174058513770966663276410499297816928192271911473443246520172735222604707316221625863242759162808349427018655704987558494063760849552746347455494578142445 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-259174058510337881618135202734098011087957086944616861133816470941022147547982118354985890650805406288575090046308151520594557869044732090476519439606906093 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanH0) + (((-q11EdgeS004G020082P05AtanDown) * q11EdgeS004G020082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G020082P05AtanUp - q11EdgeS004G020082P05AtanDown)) = N3.frac (-259174058510337881618135202734098011087957086944616861133816470941022147547982118354985890650805406288575090046308151520594557869044732090476519439606906093) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G020082P05AtanSeries.lo = N3.frac (-259174058513771413393792463497015998039471389018624431133761634145428564347099124103996976037756603571889768431591102066932385802589869703402246761667986195) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_acca4c57158e4ee4
  have hBridge53 : q11EdgeS004G020082P05AtanSeries.hi = N3.frac (-259174058510337881618135202734098011087957086944616861133816470941022147547982118354985890650805406288575090046308151520594557869044732090476519439606906093) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b767b599f16a5f49
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-259174058513771413393792463497015998039471389018624431133761634145428564347099124103996976037756603571889768431591102066932385802589869703402246761667986195 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-259174058513771413393792463497015998039471389018624431133761634145428564347099124103996976037756603571889768431591102066932385802589869703402246761667986195 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanH0) - (((-q11EdgeS004G020082P05AtanDown) * q11EdgeS004G020082P05AtanP6) / (13 : Rat))) = q11EdgeS004G020082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-259174058510337881618135202734098011087957086944616861133816470941022147547982118354985890650805406288575090046308151520594557869044732090476519439606906093 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-259174058510337881618135202734098011087957086944616861133816470941022147547982118354985890650805406288575090046308151520594557869044732090476519439606906093 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G020082P05AtanDown * q11EdgeS004G020082P05AtanH0) + (((-q11EdgeS004G020082P05AtanDown) * q11EdgeS004G020082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G020082P05AtanUp - q11EdgeS004G020082P05AtanDown)) = q11EdgeS004G020082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_1df1dc8b8f4a648b : q11EdgeS004G020082P05AtanShifted.lo = N3.frac (1034670099699989476210620578108761998728974358868822766166138148769715048308383573589169333140058189883600042339656043591932676604532058480708914817351658997916333728212177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G020082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a70482fd8f67b95 : q11EdgeS004G020082P05AtanShifted.hi = N3.frac (1034670099701626711746925041347094098043284314370037608780084151926894436854010806215471040534916950982284081960431624750077001486619862208779244588337014820846780304448303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G020082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P05AtanShifted_exact : atanS q11EdgeS004G020082P05AtanReduced = q11EdgeS004G020082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G020082P05AtanReduced q11EdgeS004G020082P05AtanRatio q11EdgeS004G020082P05AtanIndex q11EdgeS004G020082P05AtanSeries q11EdgeS004G020082P05AtanShifted
    q11EdgeS004G020082P05AtanIndex_exact q11EdgeS004G020082P05AtanRatio_exact q11EdgeS004G020082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G020082P05AtanSeries.lo = N3.frac (-259174058513771413393792463497015998039471389018624431133761634145428564347099124103996976037756603571889768431591102066932385802589869703402246761667986195) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_acca4c57158e4ee4
  have hBridge9 : q11EdgeS004G020082P05AtanSeries.hi = N3.frac (-259174058510337881618135202734098011087957086944616861133816470941022147547982118354985890650805406288575090046308151520594557869044732090476519439606906093) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b767b599f16a5f49
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-259174058513771413393792463497015998039471389018624431133761634145428564347099124103996976037756603571889768431591102066932385802589869703402246761667986195 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1034670099699989476210620578108761998728974358868822766166138148769715048308383573589169333140058189883600042339656043591932676604532058480708914817351658997916333728212177 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G020082P05AtanSeries.lo) = N3.frac (1034670099699989476210620578108761998728974358868822766166138148769715048308383573589169333140058189883600042339656043591932676604532058480708914817351658997916333728212177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-259174058510337881618135202734098011087957086944616861133816470941022147547982118354985890650805406288575090046308151520594557869044732090476519439606906093 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1034670099701626711746925041347094098043284314370037608780084151926894436854010806215471040534916950982284081960431624750077001486619862208779244588337014820846780304448303 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G020082P05AtanSeries.hi) = N3.frac (1034670099701626711746925041347094098043284314370037608780084151926894436854010806215471040534916950982284081960431624750077001486619862208779244588337014820846780304448303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G020082P05AtanShifted.lo = N3.frac (1034670099699989476210620578108761998728974358868822766166138148769715048308383573589169333140058189883600042339656043591932676604532058480708914817351658997916333728212177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1df1dc8b8f4a648b
  have hBridge21 : q11EdgeS004G020082P05AtanShifted.hi = N3.frac (1034670099701626711746925041347094098043284314370037608780084151926894436854010806215471040534916950982284081960431624750077001486619862208779244588337014820846780304448303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a70482fd8f67b95
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1034670099699989476210620578108761998728974358868822766166138148769715048308383573589169333140058189883600042339656043591932676604532058480708914817351658997916333728212177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1034670099699989476210620578108761998728974358868822766166138148769715048308383573589169333140058189883600042339656043591932676604532058480708914817351658997916333728212177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G020082P05AtanSeries.lo) = q11EdgeS004G020082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1034670099701626711746925041347094098043284314370037608780084151926894436854010806215471040534916950982284081960431624750077001486619862208779244588337014820846780304448303 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1034670099701626711746925041347094098043284314370037608780084151926894436854010806215471040534916950982284081960431624750077001486619862208779244588337014820846780304448303 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G020082P05AtanSeries.hi) = q11EdgeS004G020082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G020082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3b79f5ffcafb691c : q11EdgeS004G020082P05AtanPositive.lo = N3.frac (1792645937708101917400165855609131299531109339674387019868326776622009024350176407237727927690166954228491897775634426813671682041179465843845727577021254727918468686292177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G020082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_533a6de8423be91e : q11EdgeS004G020082P05AtanPositive.hi = N3.frac (1792645937709739152945469945308198366529424674197427985761789298392714404927192486279794426763434441238108365454809687705633248786458550296928886408132917162792713085115183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G020082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G020082P05AtanPositive_exact : atanP q11EdgeS004G020082P05AtanMagnitude = q11EdgeS004G020082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G020082P05AtanMagnitude q11EdgeS004G020082P05AtanReduced q11EdgeS004G020082P05AtanShifted q11EdgeS004G020082P05AtanPositive
    q11EdgeS004G020082P05AtanReduced_exact q11EdgeS004G020082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P05AtanMagnitude = N3.frac (3440123273983305101957) (2228577728775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2228577728775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2228577728774999999999 rfl
  have hInt7 : (1 : Int) * 2228577728775000000000 < (3440123273983305101957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1211545545208305101956 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G020082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G020082P05AtanShifted.lo = N3.frac (1034670099699989476210620578108761998728974358868822766166138148769715048308383573589169333140058189883600042339656043591932676604532058480708914817351658997916333728212177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1df1dc8b8f4a648b
  have hBridge24 : q11EdgeS004G020082P05AtanShifted.hi = N3.frac (1034670099701626711746925041347094098043284314370037608780084151926894436854010806215471040534916950982284081960431624750077001486619862208779244588337014820846780304448303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a70482fd8f67b95
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1034670099701626711746925041347094098043284314370037608780084151926894436854010806215471040534916950982284081960431624750077001486619862208779244588337014820846780304448303 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1792645937708101917400165855609131299531109339674387019868326776622009024350176407237727927690166954228491897775634426813671682041179465843845727577021254727918468686292177 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G020082P05AtanShifted.hi) = N3.frac (1792645937708101917400165855609131299531109339674387019868326776622009024350176407237727927690166954228491897775634426813671682041179465843845727577021254727918468686292177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1034670099699989476210620578108761998728974358868822766166138148769715048308383573589169333140058189883600042339656043591932676604532058480708914817351658997916333728212177 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1792645937709739152945469945308198366529424674197427985761789298392714404927192486279794426763434441238108365454809687705633248786458550296928886408132917162792713085115183 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G020082P05AtanShifted.lo) = N3.frac (1792645937709739152945469945308198366529424674197427985761789298392714404927192486279794426763434441238108365454809687705633248786458550296928886408132917162792713085115183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G020082P05AtanPositive.lo = N3.frac (1792645937708101917400165855609131299531109339674387019868326776622009024350176407237727927690166954228491897775634426813671682041179465843845727577021254727918468686292177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3b79f5ffcafb691c
  have hBridge46 : q11EdgeS004G020082P05AtanPositive.hi = N3.frac (1792645937709739152945469945308198366529424674197427985761789298392714404927192486279794426763434441238108365454809687705633248786458550296928886408132917162792713085115183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_533a6de8423be91e
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (1792645937708101917400165855609131299531109339674387019868326776622009024350176407237727927690166954228491897775634426813671682041179465843845727577021254727918468686292177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1792645937708101917400165855609131299531109339674387019868326776622009024350176407237727927690166954228491897775634426813671682041179465843845727577021254727918468686292177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G020082P05AtanShifted.hi) = q11EdgeS004G020082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1792645937709739152945469945308198366529424674197427985761789298392714404927192486279794426763434441238108365454809687705633248786458550296928886408132917162792713085115183 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1792645937709739152945469945308198366529424674197427985761789298392714404927192486279794426763434441238108365454809687705633248786458550296928886408132917162792713085115183 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G020082P05AtanShifted.lo) = q11EdgeS004G020082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G020082P05AtanValue_exact : atanI q11EdgeS004G020082P05AtanArgument = q11EdgeS004G020082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G020082P05AtanArgument q11EdgeS004G020082P05AtanMagnitude q11EdgeS004G020082P05AtanPositive q11EdgeS004G020082P05AtanValue
    q11EdgeS004G020082P05AtanMagnitude_exact q11EdgeS004G020082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P05AtanArgument = N3.frac (3440123273983305101957) (2228577728775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2228577728775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2228577728774999999999 rfl
  have hInt7 : (0 : Int) * 2228577728775000000000 ≤ (3440123273983305101957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3440123273983305101957 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G020082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G020082P05AtanPositive.lo = N3.frac (1792645937708101917400165855609131299531109339674387019868326776622009024350176407237727927690166954228491897775634426813671682041179465843845727577021254727918468686292177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3b79f5ffcafb691c
  have hBridge10 : q11EdgeS004G020082P05AtanPositive.hi = N3.frac (1792645937709739152945469945308198366529424674197427985761789298392714404927192486279794426763434441238108365454809687705633248786458550296928886408132917162792713085115183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_533a6de8423be91e
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1095064923858 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1792645937708101917400165855609131299531109339674387019868326776622009024350176407237727927690166954228491897775634426813671682041179465843845727577021254727918468686292177 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 433155223274861273480893316944714301605731479081258095166722999847389703103497263529078624140479040289226251869554012256409978713626166744104241286963497478395831204708352 rfl
  have hInt13 : (1792645937708101917400165855609131299531109339674387019868326776622009024350176407237727927690166954228491897775634426813671682041179465843845727577021254727918468686292177 : Int) * 1099511627776 < ((1095064923858 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1366770068872132263320182487420510354297572243623940311111046283305568632578247918657406987539456906474222120768702132746155833311635155644655323230412502521604168795291647 rfl
  have hBridge14 : (rdn q11EdgeS004G020082P05AtanPositive.lo) = N3.frac (1095064923858) 1099511627776 := root129_rdn_cert (1095064923858 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1095064923860 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1792645937709739152945469945308198366529424674197427985761789298392714404927192486279794426763434441238108365454809687705633248786458550296928886408132917162792713085115183 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 433389450597894394610962336491233356873168743428335197847064546650954567889367256228523141460880036911061919741433792986920677104803512642878112155599546286329696782123007 rfl
  have hInt17 : (1792645937709739152945469945308198366529424674197427985761789298392714404927192486279794426763434441238108365454809687705633248786458550296928886408132917162792713085115183 : Int) * 1099511627776 ≤ (1095064923860 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1366535841549099142190113467873991299030134979276863208430704736502003767792377925957962470219055909852386452896822352015645134920457809745881452361776453713670303217876992 rfl
  have hBridge18 : (rup q11EdgeS004G020082P05AtanPositive.hi) = N3.frac (1095064923860) 1099511627776 := root129_rup_cert (1095064923860 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G020082P05AtanValue.lo = N3.frac (547532461929) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G020082P05AtanValue.hi = N3.frac (273766230965) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1095064923858 : Int) * 549755813888 = (547532461929 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G020082P05AtanPositive.lo) = q11EdgeS004G020082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1095064923860 : Int) * 274877906944 = (273766230965 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G020082P05AtanPositive.hi) = q11EdgeS004G020082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G020082P05 : EV := ⟨⟨((-1925397899 : Rat) / 1099511627776), ((-240674737 : Rat) / 137438953472)⟩, ⟨((776992706241 : Rat) / 2199023255552), ((776992706243 : Rat) / 2199023255552)⟩, ⟨((547532461929 : Rat) / 549755813888), ((273766230965 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G020082P05AtU_exact : edge q11EdgeS004G020082P05U q11EdgeS004G020082Y = q11EdgeS004G020082P05 := by
  refine q11Edge082_exact q11EdgeS004G020082P05U q11EdgeS004G020082Y q11EdgeS004G020082P05LogArgument q11EdgeS004G020082P05AtanArgument q11EdgeS004G020082P05LogValue q11EdgeS004G020082P05AtanValue q11EdgeS004G020082P05
    q11EdgeS004G020082P05LogArgument_exact q11EdgeS004G020082P05AtanArgument_exact q11EdgeS004G020082P05LogValue_exact q11EdgeS004G020082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G020082P05U = N3.frac (3440123273983305101957) (2878830204854364902500) := rfl
  have hBridge5 : q11EdgeS004G020082Y = N3.frac (891431091510000000) (1151532081941745961) := rfl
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
  have hInt17 : 0 < (2878830204854364902500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2878830204854364902499 rfl
  have hInt18 : (0 : Int) * 2878830204854364902500 ≤ (3440123273983305101957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3440123273983305101957 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G020082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1151532081941745961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1151532081941745960 rfl
  have hInt22 : (0 : Int) * 1151532081941745961 ≤ (891431091510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 891431091510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G020082P05LogValue.lo = N3.frac (776992706241) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G020082P05LogValue.hi = N3.frac (776992706243) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (776992706241 : Int) * (2199023255552 : Int) = (776992706241 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P05LogValue.lo) = N3.frac (776992706241) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (776992706243 : Int) * (2199023255552 : Int) = (776992706243 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P05LogValue.hi) = N3.frac (776992706243) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G020082P05AtanValue.lo = N3.frac (547532461929) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G020082P05AtanValue.hi = N3.frac (273766230965) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((776992706241 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1422030549311 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1422030549311) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2878830204854364902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6330614569260276581932917063680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3440123273983305101957 : Int) * (-1422030549311 : Int) * (6330614569260276581932917063680000 : Int) = (-4891960389000035109179221571101627 : Int) * 2878830204854364902500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4891960389000035109179221571101627) (6330614569260276581932917063680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4945792632234591079635091456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (891431091510000000 : Int) * (547532461929 : Int) * (4945792632234591079635091456 : Int) = (3813183282613484297834296875 : Int) * 1151532081941745961 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G020082Y * q11EdgeS004G020082P05AtanValue.lo) = N3.frac (3813183282613484297834296875) (4945792632234591079635091456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6330614569260276581932917063680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4945792632234591079635091456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6330614569260276581932917063680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4891960389000035109179221571101627 : Int) * 4945792632234591079635091456 + (3813183282613484297834296875 : Int) * 6330614569260276581932917063680000) * (6330614569260276581932917063680000 : Int) = (-11085787254775207951321571101627 : Int) * 6330614569260276581932917063680000 * 4945792632234591079635091456 := rfl
  have hBridge57 : ((q11EdgeS004G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P05AtanValue.lo)) = N3.frac (-11085787254775207951321571101627) (6330614569260276581932917063680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((776992706243 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1422030549309 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1422030549309) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2878830204854364902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6330614569260276581932917063680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3440123273983305101957 : Int) * (-1422030549309 : Int) * (6330614569260276581932917063680000 : Int) = (-4891960388993154862631254960897713 : Int) * 2878830204854364902500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4891960388993154862631254960897713) (6330614569260276581932917063680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1151532081941745961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2472896316117295539817545728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (891431091510000000 : Int) * (273766230965 : Int) * (2472896316117295539817545728 : Int) = (1906591641310224301618359375 : Int) * 1151532081941745961 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G020082Y * q11EdgeS004G020082P05AtanValue.hi) = N3.frac (1906591641310224301618359375) (2472896316117295539817545728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6330614569260276581932917063680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2472896316117295539817545728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6330614569260276581932917063680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4891960388993154862631254960897713 : Int) * 2472896316117295539817545728 + (1906591641310224301618359375 : Int) * 6330614569260276581932917063680000) * (6330614569260276581932917063680000 : Int) = (-11085787238980650488254960897713 : Int) * 6330614569260276581932917063680000 * 2472896316117295539817545728 := rfl
  have hBridge77 : ((q11EdgeS004G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P05AtanValue.hi)) = N3.frac (-11085787238980650488254960897713) (6330614569260276581932917063680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6330614569260276581932917063680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1925397899 : Int) * 6330614569260276581932917063680000 ≤ (-11085787254775207951321571101627 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1356203191486061060979096916328448 rfl
  have hInt80 : (-11085787254775207951321571101627 : Int) * 1099511627776 < ((-1925397899 : Int)+1) * 6330614569260276581932917063680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4974411377774215520953820147351551 rfl
  have hBridge81 : (rdn ((q11EdgeS004G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P05AtanValue.lo))) = N3.frac (-1925397899) 1099511627776 := root129_rdn_cert (-1925397899 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6330614569260276581932917063680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1925397896 : Int)-1) * 6330614569260276581932917063680000 < (-11085787238980650488254960897713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6061273639183445483133236215283711 rfl
  have hInt84 : (-11085787238980650488254960897713 : Int) * 1099511627776 ≤ (-1925397896 : Int) * 6330614569260276581932917063680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 269340930076831098799680848396288 rfl
  have hBridge85 : (rup ((q11EdgeS004G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P05AtanValue.hi))) = N3.frac (-1925397896) 1099511627776 := root129_rup_cert (-1925397896 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G020082P05.g.lo = N3.frac (-1925397899) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1925397899 : Int) * 1099511627776 = (-1925397899 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P05AtanValue.lo))) = q11EdgeS004G020082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G020082P05.g.hi = N3.frac (-240674737) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1925397896 : Int) * 137438953472 = (-240674737 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G020082Y * q11EdgeS004G020082P05AtanValue.hi))) = q11EdgeS004G020082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G020082P05.l.lo = N3.frac (776992706241) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (776992706241 : Int) * 2199023255552 = (776992706241 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P05LogValue.lo) = q11EdgeS004G020082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G020082P05.l.hi = N3.frac (776992706243) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (776992706243 : Int) * 2199023255552 = (776992706243 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G020082P05LogValue.hi) = q11EdgeS004G020082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G020082P05.a.lo = N3.frac (547532461929) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (547532461929 : Int) * 549755813888 = (547532461929 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G020082P05AtanValue.lo = q11EdgeS004G020082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G020082P05.a.hi = N3.frac (273766230965) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (273766230965 : Int) * 274877906944 = (273766230965 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G020082P05AtanValue.hi = q11EdgeS004G020082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G020082P05_exact : edge (q11EdgeS004G020082X - pinnedEdge 5) q11EdgeS004G020082Y = q11EdgeS004G020082P05 := by
  rw [q11EdgeS004G020082P05U_exact]
  exact q11EdgeS004G020082P05AtU_exact

end Li2Lean.P0.Q11Data
end
