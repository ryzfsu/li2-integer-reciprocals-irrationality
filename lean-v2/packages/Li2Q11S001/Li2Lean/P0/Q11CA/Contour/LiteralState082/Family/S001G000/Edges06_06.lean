/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G000.Coordinates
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
def q11EdgeS001G000082P06U : Rat := ((1756611797860570476441 : Rat) / 1251206922395609045000)
def q11EdgeS001G000082P06LogArgument : Rat := ((3093596535551462452978548893875889736026481 : Rat) / 1565518762650691635176125496485812025000000)
def q11EdgeS001G000082P06AtanArgument : Rat := ((585537265953523492147 : Rat) / 29648921975000000000)
theorem q11EdgeS001G000082P06U_exact : q11EdgeS001G000082X - pinnedEdge 6 = q11EdgeS001G000082P06U := by
  have hBridge1 : q11EdgeS001G000082X = N3.frac (3007818720256179521441) (1251206922395609045000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007818720256179521441 : Int) * 32 - (32 : Int) * 1251206922395609045000) * (1251206922395609045000 : Int) = (1756611797860570476441 : Int) * 1251206922395609045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G000082X - pinnedEdge 6) = N3.frac (1756611797860570476441) (1251206922395609045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G000082P06U = N3.frac (1756611797860570476441) (1251206922395609045000) := rfl
  have hInt9 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1756611797860570476441 : Int) * 1251206922395609045000 = (1756611797860570476441 : Int) * 1251206922395609045000 := rfl
  have hBridge12 : (q11EdgeS001G000082X - pinnedEdge 6) = q11EdgeS001G000082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G000082P06LogArgument_exact : q11EdgeS001G000082P06U ^ 2 + q11EdgeS001G000082Y ^ 2 = q11EdgeS001G000082P06LogArgument := by
  have hBridge1 : q11EdgeS001G000082P06U = N3.frac (1756611797860570476441) (1251206922395609045000) := rfl
  have hInt2 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1756611797860570476441 : Int) * (1756611797860570476441 : Int) * (1565518762650691635176125496485812025000000 : Int) = (3085685008382945711872923893875889736026481 : Int) * 1251206922395609045000 * 1251206922395609045000 := rfl
  have hBridge6 : (q11EdgeS001G000082P06U * q11EdgeS001G000082P06U) = N3.frac (3085685008382945711872923893875889736026481) (1565518762650691635176125496485812025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P06U ^ 2) = (q11EdgeS001G000082P06U * q11EdgeS001G000082P06U) := pow_two q11EdgeS001G000082P06U
  have hBridge8 : (q11EdgeS001G000082P06U ^ 2) = N3.frac (3085685008382945711872923893875889736026481) (1565518762650691635176125496485812025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
  have hInt10 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62620750506027665407045019859432481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17789353185000000 : Int) * (17789353185000000 : Int) * (62620750506027665407045019859432481 : Int) = (316461086740669644225000000000000 : Int) * 250241384479121809 * 250241384479121809 := rfl
  have hBridge14 : (q11EdgeS001G000082Y * q11EdgeS001G000082Y) = N3.frac (316461086740669644225000000000000) (62620750506027665407045019859432481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G000082Y ^ 2) = (q11EdgeS001G000082Y * q11EdgeS001G000082Y) := pow_two q11EdgeS001G000082Y
  have hBridge16 : (q11EdgeS001G000082Y ^ 2) = N3.frac (316461086740669644225000000000000) (62620750506027665407045019859432481) := hBridge15.trans hBridge14
  have hInt17 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62620750506027665407045019859432481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3085685008382945711872923893875889736026481 : Int) * 62620750506027665407045019859432481 + (316461086740669644225000000000000 : Int) * 1565518762650691635176125496485812025000000) * (1565518762650691635176125496485812025000000 : Int) = (3093596535551462452978548893875889736026481 : Int) * 1565518762650691635176125496485812025000000 * 62620750506027665407045019859432481 := rfl
  have hBridge21 : ((q11EdgeS001G000082P06U ^ 2) + (q11EdgeS001G000082Y ^ 2)) = N3.frac (3093596535551462452978548893875889736026481) (1565518762650691635176125496485812025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G000082P06LogArgument = N3.frac (3093596535551462452978548893875889736026481) (1565518762650691635176125496485812025000000) := rfl
  have hInt23 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3093596535551462452978548893875889736026481 : Int) * 1565518762650691635176125496485812025000000 = (3093596535551462452978548893875889736026481 : Int) * 1565518762650691635176125496485812025000000 := rfl
  have hBridge26 : ((q11EdgeS001G000082P06U ^ 2) + (q11EdgeS001G000082Y ^ 2)) = q11EdgeS001G000082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G000082P06AtanArgument_exact : q11EdgeS001G000082P06U / q11EdgeS001G000082Y = q11EdgeS001G000082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G000082P06U = N3.frac (1756611797860570476441) (1251206922395609045000) := rfl
  have hBridge2 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29648921975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17789353185000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1756611797860570476441 : Int) * 250241384479121809 * (29648921975000000000 : Int) = (585537265953523492147 : Int) * 1251206922395609045000 * (17789353185000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G000082P06U / q11EdgeS001G000082Y) = N3.frac (585537265953523492147) (29648921975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G000082P06AtanArgument = N3.frac (585537265953523492147) (29648921975000000000) := rfl
  have hInt10 : (29648921975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29648921975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (585537265953523492147 : Int) * 29648921975000000000 = (585537265953523492147 : Int) * 29648921975000000000 := rfl
  have hBridge13 : (q11EdgeS001G000082P06U / q11EdgeS001G000082Y) = q11EdgeS001G000082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G000082P06LogK : Int := 1
def q11EdgeS001G000082P06LogDown : Rat := ((1086363652623 : Rat) / 1099511627776)
def q11EdgeS001G000082P06LogUp : Rat := ((67897728289 : Rat) / 68719476736)
def q11EdgeS001G000082P06LogY : Rat := ((-13147975153 : Rat) / 2185875280399)
theorem q11EdgeS001G000082P06LogK_exact : logRed q11EdgeS001G000082P06LogArgument = q11EdgeS001G000082P06LogK := by
  have hBridge1 : q11EdgeS001G000082P06LogArgument = N3.frac (3093596535551462452978548893875889736026481) (1565518762650691635176125496485812025000000) := rfl
  have hInt2 : (1565518762650691635176125496485812025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-302370143599907766770480059784367322268079 : Int) * 3093596535551462452978548893875889736026481 + (597508794535979441777584013678180664939925 : Int) * 1565518762650691635176125496485812025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G000082P06LogArgument.num = (3093596535551462452978548893875889736026481 : Int) ∧ q11EdgeS001G000082P06LogArgument.den = (1565518762650691635176125496485812025000000 : Nat) := N3.canonical hInt2 (-302370143599907766770480059784367322268079) (597508794535979441777584013678180664939925) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3093596535551462452978548893875889736026481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3093596535551462452978548893875889736026481 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3093596535551462452978548893875889736026481 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1565518762650691635176125496485812025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1565518762650691635176125496485812025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1565518762650691635176125496485812025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3131037525301383270352250992971624050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3093596535551462452978548893875889736026481 : Int) * 1 * (3131037525301383270352250992971624050000000 : Int) = (3093596535551462452978548893875889736026481 : Int) * 1565518762650691635176125496485812025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G000082P06LogArgument / pow2z (1 : Int)) = N3.frac (3093596535551462452978548893875889736026481) (3131037525301383270352250992971624050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3131037525301383270352250992971624050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3131037525301383270352250992971624049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3093596535551462452978548893875889736026481 : Int) * 3 ≤ (4 : Int) * 3131037525301383270352250992971624050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3243360494551145722473357290258826991920557 rfl
  have hBridge42 : (q11EdgeS001G000082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3131037525301383270352250992971624050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3131037525301383270352250992971624049999999 rfl
  have hInt45 : (2 : Int) * 3131037525301383270352250992971624050000000 ≤ (3093596535551462452978548893875889736026481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3018714556051620818231144695684421108079443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G000082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G000082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G000082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3093596535551462452978548893875889736026481 : Int) - (Nat.log2 1565518762650691635176125496485812025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G000082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G000082P06LogDown_exact : rdn (q11EdgeS001G000082P06LogArgument / pow2z q11EdgeS001G000082P06LogK) = q11EdgeS001G000082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G000082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G000082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G000082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P06LogArgument = N3.frac (3093596535551462452978548893875889736026481) (1565518762650691635176125496485812025000000) := rfl
  have hInt10 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3131037525301383270352250992971624050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3093596535551462452978548893875889736026481 : Int) * 1 * (3131037525301383270352250992971624050000000 : Int) = (3093596535551462452978548893875889736026481 : Int) * 1565518762650691635176125496485812025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P06LogArgument / pow2z q11EdgeS001G000082P06LogK) = N3.frac (3093596535551462452978548893875889736026481) (3131037525301383270352250992971624050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3131037525301383270352250992971624050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1086363652623 : Int) * 3131037525301383270352250992971624050000000 ≤ (3093596535551462452978548893875889736026481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293226997453661341151597428414691401136256 rfl
  have hInt18 : (3093596535551462452978548893875889736026481 : Int) * 1099511627776 < ((1086363652623 : Int)+1) * 3131037525301383270352250992971624050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2837810527847721929200653564556932648863743 rfl
  have hBridge19 : (rdn (q11EdgeS001G000082P06LogArgument / pow2z q11EdgeS001G000082P06LogK)) = N3.frac (1086363652623) 1099511627776 := root129_rdn_cert (1086363652623 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G000082P06LogDown = N3.frac (1086363652623) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086363652623 : Int) * 1099511627776 = (1086363652623 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G000082P06LogArgument / pow2z q11EdgeS001G000082P06LogK)) = q11EdgeS001G000082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G000082P06LogUp_exact : rup (q11EdgeS001G000082P06LogArgument / pow2z q11EdgeS001G000082P06LogK) = q11EdgeS001G000082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G000082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G000082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G000082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P06LogArgument = N3.frac (3093596535551462452978548893875889736026481) (1565518762650691635176125496485812025000000) := rfl
  have hInt10 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3131037525301383270352250992971624050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3093596535551462452978548893875889736026481 : Int) * 1 * (3131037525301383270352250992971624050000000 : Int) = (3093596535551462452978548893875889736026481 : Int) * 1565518762650691635176125496485812025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P06LogArgument / pow2z q11EdgeS001G000082P06LogK) = N3.frac (3093596535551462452978548893875889736026481) (3131037525301383270352250992971624050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3131037525301383270352250992971624050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1086363652624 : Int)-1) * 3131037525301383270352250992971624050000000 < (3093596535551462452978548893875889736026481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293226997453661341151597428414691401136255 rfl
  have hInt18 : (3093596535551462452978548893875889736026481 : Int) * 1099511627776 ≤ (1086363652624 : Int) * 3131037525301383270352250992971624050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2837810527847721929200653564556932648863744 rfl
  have hBridge19 : (rup (q11EdgeS001G000082P06LogArgument / pow2z q11EdgeS001G000082P06LogK)) = N3.frac (1086363652624) 1099511627776 := root129_rup_cert (1086363652624 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G000082P06LogUp = N3.frac (67897728289) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086363652624 : Int) * 68719476736 = (67897728289 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G000082P06LogArgument / pow2z q11EdgeS001G000082P06LogK)) = q11EdgeS001G000082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G000082P06LogY_exact : logCoordinate q11EdgeS001G000082P06LogDown = q11EdgeS001G000082P06LogY := by
  have hBridge1 : q11EdgeS001G000082P06LogDown = N3.frac (1086363652623) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1086363652623 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-13147975153 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G000082P06LogDown - (1 : Rat)) = N3.frac (-13147975153) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1086363652623 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2185875280399 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G000082P06LogDown + (1 : Rat)) = N3.frac (2185875280399) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-13147975153 : Int) * 1099511627776 * (2185875280399 : Int) = (-13147975153 : Int) * 1099511627776 * (2185875280399 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G000082P06LogDown - (1 : Rat)) / (q11EdgeS001G000082P06LogDown + (1 : Rat))) = N3.frac (-13147975153) (2185875280399) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G000082P06LogDown = ((q11EdgeS001G000082P06LogDown - (1 : Rat)) / (q11EdgeS001G000082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G000082P06LogDown = N3.frac (-13147975153) (2185875280399) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G000082P06LogY = N3.frac (-13147975153) (2185875280399) := rfl
  have hInt23 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-13147975153 : Int) * 2185875280399 = (-13147975153 : Int) * 2185875280399 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G000082P06LogDown = q11EdgeS001G000082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G000082P06LogH0 : Rat := ((8629035668672762708460964575214165544881417733765991924142944168846104273140823834193768379560874917027954727290509592438194668 : Rat) / 8628931601874922594145191980958558021057510397066180839613033242774919955128578801384315536381313409228055892699983902482143465)
def q11EdgeS001G000082P06LogH1 : Rat := ((601997159497857792435184156133435168748781366396760350354120585059197880721183260247105227567757639267 : Rat) / 1805952274010238625482353510967597923061835337839865112122832401834426252370690819129163698738670515465)
def q11EdgeS001G000082P06LogH2 : Rat := ((75595636959259191331953699966206322130774235721558768307928706212548249084768 : Rat) / 377968416772951414919570461120748330337574942071025455712342593236248436487465)
def q11EdgeS001G000082P06LogH3 : Rat := ((2260210722100732162407516563136908374954923022280495 : Rat) / 15821029839356825936289382655758869451629759572011893)
def q11EdgeS001G000082P06LogH4 : Rat := ((52560113979309090757951892 : Rat) / 473027023404481280486320899)
def q11EdgeS001G000082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G000082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G000082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G000082P06LogP1 : Rat := ((172869250623905373409 : Rat) / 4778050741459406873599201)
def q11EdgeS001G000082P06LogP2 : Rat := ((29883777811270608333625461468623724281281 : Rat) / 22829768887960787786853366025626074244775987838401)
def q11EdgeS001G000082P06LogP3 : Rat := ((5165986276045641163889960926122062537043461744278882453856929 : Rat) / 109081794162467940813728848808296776432200560482258428777010849418830717601)
def q11EdgeS001G000082P06LogP4 : Rat := ((893040176273389550352809730111613797830405338624533095062729550340075500007000961 : Rat) / 521198347477702345016552239817488578084223762724347795706445137614553030987212357613034256490236801)
def q11EdgeS001G000082P06LogP5 : Rat := ((154379186049421211174415742920085455878208715866994744592039171443516871013288718646469566686926846049 : Rat) / 2490312150613253273923576329280969125846323346916646706959028352893194792244900086979600443400090449993666924300139654396001)
def q11EdgeS001G000082P06LogP6 : Rat := ((26687414204291911428554492952886880207538096451274284150603106841398961482636323787613395349246764744717614132868001311041 : Rat) / 11898837817703024929290557107380849146348216744456772731950908929266935049120645784630913762336393365569376299794004171313206572283676504168611195201)
theorem q11EdgeS001G000082P06LogH6_exact : hsum (q11EdgeS001G000082P06LogY ^ 2) 6 0 = q11EdgeS001G000082P06LogH6 := by
  have hBridge1 : q11EdgeS001G000082P06LogY = N3.frac (-13147975153) (2185875280399) := rfl
  have hInt2 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13147975153 : Int) * (-13147975153 : Int) * (4778050741459406873599201 : Int) = (172869250623905373409 : Int) * 2185875280399 * 2185875280399 := rfl
  have hBridge6 : (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogY) = N3.frac (172869250623905373409) (4778050741459406873599201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P06LogY ^ 2) = (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogY) := pow_two q11EdgeS001G000082P06LogY
  have hBridge8 : (q11EdgeS001G000082P06LogY ^ 2) = N3.frac (172869250623905373409) (4778050741459406873599201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G000082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G000082P06LogH5_exact : hsum (q11EdgeS001G000082P06LogY ^ 2) 5 1 = q11EdgeS001G000082P06LogH5 := by
  have hBridge1 : q11EdgeS001G000082P06LogY = N3.frac (-13147975153) (2185875280399) := rfl
  have hInt2 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13147975153 : Int) * (-13147975153 : Int) * (4778050741459406873599201 : Int) = (172869250623905373409 : Int) * 2185875280399 * 2185875280399 := rfl
  have hBridge6 : (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogY) = N3.frac (172869250623905373409) (4778050741459406873599201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P06LogY ^ 2) = (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogY) := pow_two q11EdgeS001G000082P06LogY
  have hBridge8 : (q11EdgeS001G000082P06LogY ^ 2) = N3.frac (172869250623905373409) (4778050741459406873599201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (172869250623905373409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4778050741459406873599201 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G000082P06LogY ^ 2) * q11EdgeS001G000082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G000082P06LogY ^ 2) * q11EdgeS001G000082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G000082P06LogY ^ 2) * q11EdgeS001G000082P06LogH6)) = q11EdgeS001G000082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P06LogY ^ 2) 5 0 q11EdgeS001G000082P06LogH6 q11EdgeS001G000082P06LogH5 q11EdgeS001G000082P06LogH6_exact hBridge32
theorem q11EdgeS001G000082P06LogH4_exact : hsum (q11EdgeS001G000082P06LogY ^ 2) 4 2 = q11EdgeS001G000082P06LogH4 := by
  have hBridge1 : q11EdgeS001G000082P06LogY = N3.frac (-13147975153) (2185875280399) := rfl
  have hInt2 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13147975153 : Int) * (-13147975153 : Int) * (4778050741459406873599201 : Int) = (172869250623905373409 : Int) * 2185875280399 * 2185875280399 := rfl
  have hBridge6 : (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogY) = N3.frac (172869250623905373409) (4778050741459406873599201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P06LogY ^ 2) = (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogY) := pow_two q11EdgeS001G000082P06LogY
  have hBridge8 : (q11EdgeS001G000082P06LogY ^ 2) = N3.frac (172869250623905373409) (4778050741459406873599201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P06LogH4 = N3.frac (52560113979309090757951892) (473027023404481280486320899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52558558156053475609591211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (172869250623905373409 : Int) * (1 : Int) * (52558558156053475609591211 : Int) = (172869250623905373409 : Int) * 4778050741459406873599201 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G000082P06LogY ^ 2) * q11EdgeS001G000082P06LogH5) = N3.frac (172869250623905373409) (52558558156053475609591211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52558558156053475609591211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (473027023404481280486320899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52558558156053475609591211 + (172869250623905373409 : Int) * 9) * (473027023404481280486320899 : Int) = (52560113979309090757951892 : Int) * 9 * 52558558156053475609591211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G000082P06LogY ^ 2) * q11EdgeS001G000082P06LogH5)) = N3.frac (52560113979309090757951892) (473027023404481280486320899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (473027023404481280486320899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (473027023404481280486320899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52560113979309090757951892 : Int) * 473027023404481280486320899 = (52560113979309090757951892 : Int) * 473027023404481280486320899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G000082P06LogY ^ 2) * q11EdgeS001G000082P06LogH5)) = q11EdgeS001G000082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P06LogY ^ 2) 4 1 q11EdgeS001G000082P06LogH5 q11EdgeS001G000082P06LogH4 q11EdgeS001G000082P06LogH5_exact hBridge32
theorem q11EdgeS001G000082P06LogH3_exact : hsum (q11EdgeS001G000082P06LogY ^ 2) 3 3 = q11EdgeS001G000082P06LogH3 := by
  have hBridge1 : q11EdgeS001G000082P06LogY = N3.frac (-13147975153) (2185875280399) := rfl
  have hInt2 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13147975153 : Int) * (-13147975153 : Int) * (4778050741459406873599201 : Int) = (172869250623905373409 : Int) * 2185875280399 * 2185875280399 := rfl
  have hBridge6 : (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogY) = N3.frac (172869250623905373409) (4778050741459406873599201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P06LogY ^ 2) = (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogY) := pow_two q11EdgeS001G000082P06LogY
  have hBridge8 : (q11EdgeS001G000082P06LogY ^ 2) = N3.frac (172869250623905373409) (4778050741459406873599201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P06LogH3 = N3.frac (2260210722100732162407516563136908374954923022280495) (15821029839356825936289382655758869451629759572011893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P06LogH4 = N3.frac (52560113979309090757951892) (473027023404481280486320899) := rfl
  have hInt19 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (473027023404481280486320899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2260147119908117990898483236536981350232822796001699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (172869250623905373409 : Int) * (52560113979309090757951892 : Int) * (2260147119908117990898483236536981350232822796001699 : Int) = (9086027516310215576189514275289246014318039828 : Int) * 4778050741459406873599201 * 473027023404481280486320899 := rfl
  have hBridge23 : ((q11EdgeS001G000082P06LogY ^ 2) * q11EdgeS001G000082P06LogH4) = N3.frac (9086027516310215576189514275289246014318039828) (2260147119908117990898483236536981350232822796001699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2260147119908117990898483236536981350232822796001699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15821029839356825936289382655758869451629759572011893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2260147119908117990898483236536981350232822796001699 + (9086027516310215576189514275289246014318039828 : Int) * 7) * (15821029839356825936289382655758869451629759572011893 : Int) = (2260210722100732162407516563136908374954923022280495 : Int) * 7 * 2260147119908117990898483236536981350232822796001699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G000082P06LogY ^ 2) * q11EdgeS001G000082P06LogH4)) = N3.frac (2260210722100732162407516563136908374954923022280495) (15821029839356825936289382655758869451629759572011893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15821029839356825936289382655758869451629759572011893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15821029839356825936289382655758869451629759572011893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2260210722100732162407516563136908374954923022280495 : Int) * 15821029839356825936289382655758869451629759572011893 = (2260210722100732162407516563136908374954923022280495 : Int) * 15821029839356825936289382655758869451629759572011893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G000082P06LogY ^ 2) * q11EdgeS001G000082P06LogH4)) = q11EdgeS001G000082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P06LogY ^ 2) 3 2 q11EdgeS001G000082P06LogH4 q11EdgeS001G000082P06LogH3 q11EdgeS001G000082P06LogH4_exact hBridge32
theorem q11EdgeS001G000082P06LogH2_exact : hsum (q11EdgeS001G000082P06LogY ^ 2) 2 4 = q11EdgeS001G000082P06LogH2 := by
  have hBridge1 : q11EdgeS001G000082P06LogY = N3.frac (-13147975153) (2185875280399) := rfl
  have hInt2 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13147975153 : Int) * (-13147975153 : Int) * (4778050741459406873599201 : Int) = (172869250623905373409 : Int) * 2185875280399 * 2185875280399 := rfl
  have hBridge6 : (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogY) = N3.frac (172869250623905373409) (4778050741459406873599201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P06LogY ^ 2) = (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogY) := pow_two q11EdgeS001G000082P06LogY
  have hBridge8 : (q11EdgeS001G000082P06LogY ^ 2) = N3.frac (172869250623905373409) (4778050741459406873599201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P06LogH2 = N3.frac (75595636959259191331953699966206322130774235721558768307928706212548249084768) (377968416772951414919570461120748330337574942071025455712342593236248436487465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P06LogH3 = N3.frac (2260210722100732162407516563136908374954923022280495) (15821029839356825936289382655758869451629759572011893) := rfl
  have hInt19 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15821029839356825936289382655758869451629759572011893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75593683354590282983914092224149666067514988414205091142468518647249687297493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (172869250623905373409 : Int) * (2260210722100732162407516563136908374954923022280495 : Int) * (75593683354590282983914092224149666067514988414205091142468518647249687297493 : Int) = (390720933781669607921548411331212651849461470735433092037513059712357455 : Int) * 4778050741459406873599201 * 15821029839356825936289382655758869451629759572011893 := rfl
  have hBridge23 : ((q11EdgeS001G000082P06LogY ^ 2) * q11EdgeS001G000082P06LogH3) = N3.frac (390720933781669607921548411331212651849461470735433092037513059712357455) (75593683354590282983914092224149666067514988414205091142468518647249687297493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75593683354590282983914092224149666067514988414205091142468518647249687297493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (377968416772951414919570461120748330337574942071025455712342593236248436487465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 75593683354590282983914092224149666067514988414205091142468518647249687297493 + (390720933781669607921548411331212651849461470735433092037513059712357455 : Int) * 5) * (377968416772951414919570461120748330337574942071025455712342593236248436487465 : Int) = (75595636959259191331953699966206322130774235721558768307928706212548249084768 : Int) * 5 * 75593683354590282983914092224149666067514988414205091142468518647249687297493 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G000082P06LogY ^ 2) * q11EdgeS001G000082P06LogH3)) = N3.frac (75595636959259191331953699966206322130774235721558768307928706212548249084768) (377968416772951414919570461120748330337574942071025455712342593236248436487465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (377968416772951414919570461120748330337574942071025455712342593236248436487465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (377968416772951414919570461120748330337574942071025455712342593236248436487465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (75595636959259191331953699966206322130774235721558768307928706212548249084768 : Int) * 377968416772951414919570461120748330337574942071025455712342593236248436487465 = (75595636959259191331953699966206322130774235721558768307928706212548249084768 : Int) * 377968416772951414919570461120748330337574942071025455712342593236248436487465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G000082P06LogY ^ 2) * q11EdgeS001G000082P06LogH3)) = q11EdgeS001G000082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P06LogY ^ 2) 2 3 q11EdgeS001G000082P06LogH3 q11EdgeS001G000082P06LogH2 q11EdgeS001G000082P06LogH3_exact hBridge32
theorem q11EdgeS001G000082P06LogH1_exact : hsum (q11EdgeS001G000082P06LogY ^ 2) 1 5 = q11EdgeS001G000082P06LogH1 := by
  have hBridge1 : q11EdgeS001G000082P06LogY = N3.frac (-13147975153) (2185875280399) := rfl
  have hInt2 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13147975153 : Int) * (-13147975153 : Int) * (4778050741459406873599201 : Int) = (172869250623905373409 : Int) * 2185875280399 * 2185875280399 := rfl
  have hBridge6 : (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogY) = N3.frac (172869250623905373409) (4778050741459406873599201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P06LogY ^ 2) = (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogY) := pow_two q11EdgeS001G000082P06LogY
  have hBridge8 : (q11EdgeS001G000082P06LogY ^ 2) = N3.frac (172869250623905373409) (4778050741459406873599201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P06LogH1 = N3.frac (601997159497857792435184156133435168748781366396760350354120585059197880721183260247105227567757639267) (1805952274010238625482353510967597923061835337839865112122832401834426252370690819129163698738670515465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P06LogH2 = N3.frac (75595636959259191331953699966206322130774235721558768307928706212548249084768) (377968416772951414919570461120748330337574942071025455712342593236248436487465) := rfl
  have hInt19 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (377968416772951414919570461120748330337574942071025455712342593236248436487465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1805952274010238625482353510967597923061835337839865112122832401834426252370690819129163698738670515465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (172869250623905373409 : Int) * (75595636959259191331953699966206322130774235721558768307928706212548249084768 : Int) * (1805952274010238625482353510967597923061835337839865112122832401834426252370690819129163698738670515465 : Int) = (13068161111583941066319144235861061502920450138646313176451114389129930952987204050661321534134112 : Int) * 4778050741459406873599201 * 377968416772951414919570461120748330337574942071025455712342593236248436487465 := rfl
  have hBridge23 : ((q11EdgeS001G000082P06LogY ^ 2) * q11EdgeS001G000082P06LogH2) = N3.frac (13068161111583941066319144235861061502920450138646313176451114389129930952987204050661321534134112) (1805952274010238625482353510967597923061835337839865112122832401834426252370690819129163698738670515465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1805952274010238625482353510967597923061835337839865112122832401834426252370690819129163698738670515465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1805952274010238625482353510967597923061835337839865112122832401834426252370690819129163698738670515465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1805952274010238625482353510967597923061835337839865112122832401834426252370690819129163698738670515465 + (13068161111583941066319144235861061502920450138646313176451114389129930952987204050661321534134112 : Int) * 3) * (1805952274010238625482353510967597923061835337839865112122832401834426252370690819129163698738670515465 : Int) = (601997159497857792435184156133435168748781366396760350354120585059197880721183260247105227567757639267 : Int) * 3 * 1805952274010238625482353510967597923061835337839865112122832401834426252370690819129163698738670515465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G000082P06LogY ^ 2) * q11EdgeS001G000082P06LogH2)) = N3.frac (601997159497857792435184156133435168748781366396760350354120585059197880721183260247105227567757639267) (1805952274010238625482353510967597923061835337839865112122832401834426252370690819129163698738670515465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1805952274010238625482353510967597923061835337839865112122832401834426252370690819129163698738670515465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1805952274010238625482353510967597923061835337839865112122832401834426252370690819129163698738670515465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (601997159497857792435184156133435168748781366396760350354120585059197880721183260247105227567757639267 : Int) * 1805952274010238625482353510967597923061835337839865112122832401834426252370690819129163698738670515465 = (601997159497857792435184156133435168748781366396760350354120585059197880721183260247105227567757639267 : Int) * 1805952274010238625482353510967597923061835337839865112122832401834426252370690819129163698738670515465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G000082P06LogY ^ 2) * q11EdgeS001G000082P06LogH2)) = q11EdgeS001G000082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P06LogY ^ 2) 1 4 q11EdgeS001G000082P06LogH2 q11EdgeS001G000082P06LogH1 q11EdgeS001G000082P06LogH2_exact hBridge32
theorem q11EdgeS001G000082P06LogH0_exact : hsum (q11EdgeS001G000082P06LogY ^ 2) 0 6 = q11EdgeS001G000082P06LogH0 := by
  have hBridge1 : q11EdgeS001G000082P06LogY = N3.frac (-13147975153) (2185875280399) := rfl
  have hInt2 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13147975153 : Int) * (-13147975153 : Int) * (4778050741459406873599201 : Int) = (172869250623905373409 : Int) * 2185875280399 * 2185875280399 := rfl
  have hBridge6 : (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogY) = N3.frac (172869250623905373409) (4778050741459406873599201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P06LogY ^ 2) = (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogY) := pow_two q11EdgeS001G000082P06LogY
  have hBridge8 : (q11EdgeS001G000082P06LogY ^ 2) = N3.frac (172869250623905373409) (4778050741459406873599201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P06LogH0 = N3.frac (8629035668672762708460964575214165544881417733765991924142944168846104273140823834193768379560874917027954727290509592438194668) (8628931601874922594145191980958558021057510397066180839613033242774919955128578801384315536381313409228055892699983902482143465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P06LogH1 = N3.frac (601997159497857792435184156133435168748781366396760350354120585059197880721183260247105227567757639267) (1805952274010238625482353510967597923061835337839865112122832401834426252370690819129163698738670515465) := rfl
  have hInt19 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1805952274010238625482353510967597923061835337839865112122832401834426252370690819129163698738670515465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8628931601874922594145191980958558021057510397066180839613033242774919955128578801384315536381313409228055892699983902482143465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (172869250623905373409 : Int) * (601997159497857792435184156133435168748781366396760350354120585059197880721183260247105227567757639267 : Int) * (8628931601874922594145191980958558021057510397066180839613033242774919955128578801384315536381313409228055892699983902482143465 : Int) = (104066797840114315772594255607523823907336699811084529910926071184318012245032809452843179561507799898834590525689956051203 : Int) * 4778050741459406873599201 * 1805952274010238625482353510967597923061835337839865112122832401834426252370690819129163698738670515465 := rfl
  have hBridge23 : ((q11EdgeS001G000082P06LogY ^ 2) * q11EdgeS001G000082P06LogH1) = N3.frac (104066797840114315772594255607523823907336699811084529910926071184318012245032809452843179561507799898834590525689956051203) (8628931601874922594145191980958558021057510397066180839613033242774919955128578801384315536381313409228055892699983902482143465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8628931601874922594145191980958558021057510397066180839613033242774919955128578801384315536381313409228055892699983902482143465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8628931601874922594145191980958558021057510397066180839613033242774919955128578801384315536381313409228055892699983902482143465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8628931601874922594145191980958558021057510397066180839613033242774919955128578801384315536381313409228055892699983902482143465 + (104066797840114315772594255607523823907336699811084529910926071184318012245032809452843179561507799898834590525689956051203 : Int) * 1) * (8628931601874922594145191980958558021057510397066180839613033242774919955128578801384315536381313409228055892699983902482143465 : Int) = (8629035668672762708460964575214165544881417733765991924142944168846104273140823834193768379560874917027954727290509592438194668 : Int) * 1 * 8628931601874922594145191980958558021057510397066180839613033242774919955128578801384315536381313409228055892699983902482143465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G000082P06LogY ^ 2) * q11EdgeS001G000082P06LogH1)) = N3.frac (8629035668672762708460964575214165544881417733765991924142944168846104273140823834193768379560874917027954727290509592438194668) (8628931601874922594145191980958558021057510397066180839613033242774919955128578801384315536381313409228055892699983902482143465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8628931601874922594145191980958558021057510397066180839613033242774919955128578801384315536381313409228055892699983902482143465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8628931601874922594145191980958558021057510397066180839613033242774919955128578801384315536381313409228055892699983902482143465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8629035668672762708460964575214165544881417733765991924142944168846104273140823834193768379560874917027954727290509592438194668 : Int) * 8628931601874922594145191980958558021057510397066180839613033242774919955128578801384315536381313409228055892699983902482143465 = (8629035668672762708460964575214165544881417733765991924142944168846104273140823834193768379560874917027954727290509592438194668 : Int) * 8628931601874922594145191980958558021057510397066180839613033242774919955128578801384315536381313409228055892699983902482143465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G000082P06LogY ^ 2) * q11EdgeS001G000082P06LogH1)) = q11EdgeS001G000082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P06LogY ^ 2) 0 5 q11EdgeS001G000082P06LogH1 q11EdgeS001G000082P06LogH0 q11EdgeS001G000082P06LogH1_exact hBridge32
theorem q11EdgeS001G000082P06LogP0_exact : (q11EdgeS001G000082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G000082P06LogP0 := by
  have hBridge1 : q11EdgeS001G000082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G000082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G000082P06LogP1_exact : (q11EdgeS001G000082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G000082P06LogP1 := by
  have hBridge1 : q11EdgeS001G000082P06LogP1 = N3.frac (172869250623905373409) (4778050741459406873599201) := rfl
  have hBridge2 : q11EdgeS001G000082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G000082P06LogY = N3.frac (-13147975153) (2185875280399) := rfl
  have hInt4 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13147975153 : Int) * (-13147975153 : Int) * (4778050741459406873599201 : Int) = (172869250623905373409 : Int) * 2185875280399 * 2185875280399 := rfl
  have hBridge8 : (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogY) = N3.frac (172869250623905373409) (4778050741459406873599201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P06LogY ^ 2) = (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogY) := pow_two q11EdgeS001G000082P06LogY
  have hBridge10 : (q11EdgeS001G000082P06LogY ^ 2) = N3.frac (172869250623905373409) (4778050741459406873599201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (172869250623905373409 : Int) * (4778050741459406873599201 : Int) = (172869250623905373409 : Int) * 1 * 4778050741459406873599201 := rfl
  have hBridge15 : (q11EdgeS001G000082P06LogP0 * (q11EdgeS001G000082P06LogY ^ 2)) = N3.frac (172869250623905373409) (4778050741459406873599201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (172869250623905373409 : Int) * 4778050741459406873599201 = (172869250623905373409 : Int) * 4778050741459406873599201 := rfl
  have hBridge19 : (q11EdgeS001G000082P06LogP0 * (q11EdgeS001G000082P06LogY ^ 2)) = q11EdgeS001G000082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P06LogY ^ 2) 0 q11EdgeS001G000082P06LogP0 q11EdgeS001G000082P06LogP1 q11EdgeS001G000082P06LogP0_exact hBridge19
theorem q11EdgeS001G000082P06LogP2_exact : (q11EdgeS001G000082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G000082P06LogP2 := by
  have hBridge1 : q11EdgeS001G000082P06LogP2 = N3.frac (29883777811270608333625461468623724281281) (22829768887960787786853366025626074244775987838401) := rfl
  have hBridge2 : q11EdgeS001G000082P06LogP1 = N3.frac (172869250623905373409) (4778050741459406873599201) := rfl
  have hBridge3 : q11EdgeS001G000082P06LogY = N3.frac (-13147975153) (2185875280399) := rfl
  have hInt4 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13147975153 : Int) * (-13147975153 : Int) * (4778050741459406873599201 : Int) = (172869250623905373409 : Int) * 2185875280399 * 2185875280399 := rfl
  have hBridge8 : (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogY) = N3.frac (172869250623905373409) (4778050741459406873599201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P06LogY ^ 2) = (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogY) := pow_two q11EdgeS001G000082P06LogY
  have hBridge10 : (q11EdgeS001G000082P06LogY ^ 2) = N3.frac (172869250623905373409) (4778050741459406873599201) := hBridge9.trans hBridge8
  have hInt11 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22829768887960787786853366025626074244775987838401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (172869250623905373409 : Int) * (172869250623905373409 : Int) * (22829768887960787786853366025626074244775987838401 : Int) = (29883777811270608333625461468623724281281 : Int) * 4778050741459406873599201 * 4778050741459406873599201 := rfl
  have hBridge15 : (q11EdgeS001G000082P06LogP1 * (q11EdgeS001G000082P06LogY ^ 2)) = N3.frac (29883777811270608333625461468623724281281) (22829768887960787786853366025626074244775987838401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22829768887960787786853366025626074244775987838401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22829768887960787786853366025626074244775987838401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29883777811270608333625461468623724281281 : Int) * 22829768887960787786853366025626074244775987838401 = (29883777811270608333625461468623724281281 : Int) * 22829768887960787786853366025626074244775987838401 := rfl
  have hBridge19 : (q11EdgeS001G000082P06LogP1 * (q11EdgeS001G000082P06LogY ^ 2)) = q11EdgeS001G000082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P06LogY ^ 2) 1 q11EdgeS001G000082P06LogP1 q11EdgeS001G000082P06LogP2 q11EdgeS001G000082P06LogP1_exact hBridge19
theorem q11EdgeS001G000082P06LogP3_exact : (q11EdgeS001G000082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G000082P06LogP3 := by
  have hBridge1 : q11EdgeS001G000082P06LogP3 = N3.frac (5165986276045641163889960926122062537043461744278882453856929) (109081794162467940813728848808296776432200560482258428777010849418830717601) := rfl
  have hBridge2 : q11EdgeS001G000082P06LogP2 = N3.frac (29883777811270608333625461468623724281281) (22829768887960787786853366025626074244775987838401) := rfl
  have hBridge3 : q11EdgeS001G000082P06LogY = N3.frac (-13147975153) (2185875280399) := rfl
  have hInt4 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13147975153 : Int) * (-13147975153 : Int) * (4778050741459406873599201 : Int) = (172869250623905373409 : Int) * 2185875280399 * 2185875280399 := rfl
  have hBridge8 : (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogY) = N3.frac (172869250623905373409) (4778050741459406873599201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P06LogY ^ 2) = (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogY) := pow_two q11EdgeS001G000082P06LogY
  have hBridge10 : (q11EdgeS001G000082P06LogY ^ 2) = N3.frac (172869250623905373409) (4778050741459406873599201) := hBridge9.trans hBridge8
  have hInt11 : (22829768887960787786853366025626074244775987838401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109081794162467940813728848808296776432200560482258428777010849418830717601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29883777811270608333625461468623724281281 : Int) * (172869250623905373409 : Int) * (109081794162467940813728848808296776432200560482258428777010849418830717601 : Int) = (5165986276045641163889960926122062537043461744278882453856929 : Int) * 22829768887960787786853366025626074244775987838401 * 4778050741459406873599201 := rfl
  have hBridge15 : (q11EdgeS001G000082P06LogP2 * (q11EdgeS001G000082P06LogY ^ 2)) = N3.frac (5165986276045641163889960926122062537043461744278882453856929) (109081794162467940813728848808296776432200560482258428777010849418830717601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109081794162467940813728848808296776432200560482258428777010849418830717601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109081794162467940813728848808296776432200560482258428777010849418830717601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5165986276045641163889960926122062537043461744278882453856929 : Int) * 109081794162467940813728848808296776432200560482258428777010849418830717601 = (5165986276045641163889960926122062537043461744278882453856929 : Int) * 109081794162467940813728848808296776432200560482258428777010849418830717601 := rfl
  have hBridge19 : (q11EdgeS001G000082P06LogP2 * (q11EdgeS001G000082P06LogY ^ 2)) = q11EdgeS001G000082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P06LogY ^ 2) 2 q11EdgeS001G000082P06LogP2 q11EdgeS001G000082P06LogP3 q11EdgeS001G000082P06LogP2_exact hBridge19
theorem q11EdgeS001G000082P06LogP4_exact : (q11EdgeS001G000082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G000082P06LogP4 := by
  have hBridge1 : q11EdgeS001G000082P06LogP4 = N3.frac (893040176273389550352809730111613797830405338624533095062729550340075500007000961) (521198347477702345016552239817488578084223762724347795706445137614553030987212357613034256490236801) := rfl
  have hBridge2 : q11EdgeS001G000082P06LogP3 = N3.frac (5165986276045641163889960926122062537043461744278882453856929) (109081794162467940813728848808296776432200560482258428777010849418830717601) := rfl
  have hBridge3 : q11EdgeS001G000082P06LogY = N3.frac (-13147975153) (2185875280399) := rfl
  have hInt4 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13147975153 : Int) * (-13147975153 : Int) * (4778050741459406873599201 : Int) = (172869250623905373409 : Int) * 2185875280399 * 2185875280399 := rfl
  have hBridge8 : (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogY) = N3.frac (172869250623905373409) (4778050741459406873599201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P06LogY ^ 2) = (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogY) := pow_two q11EdgeS001G000082P06LogY
  have hBridge10 : (q11EdgeS001G000082P06LogY ^ 2) = N3.frac (172869250623905373409) (4778050741459406873599201) := hBridge9.trans hBridge8
  have hInt11 : (109081794162467940813728848808296776432200560482258428777010849418830717601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (521198347477702345016552239817488578084223762724347795706445137614553030987212357613034256490236801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5165986276045641163889960926122062537043461744278882453856929 : Int) * (172869250623905373409 : Int) * (521198347477702345016552239817488578084223762724347795706445137614553030987212357613034256490236801 : Int) = (893040176273389550352809730111613797830405338624533095062729550340075500007000961 : Int) * 109081794162467940813728848808296776432200560482258428777010849418830717601 * 4778050741459406873599201 := rfl
  have hBridge15 : (q11EdgeS001G000082P06LogP3 * (q11EdgeS001G000082P06LogY ^ 2)) = N3.frac (893040176273389550352809730111613797830405338624533095062729550340075500007000961) (521198347477702345016552239817488578084223762724347795706445137614553030987212357613034256490236801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (521198347477702345016552239817488578084223762724347795706445137614553030987212357613034256490236801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (521198347477702345016552239817488578084223762724347795706445137614553030987212357613034256490236801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (893040176273389550352809730111613797830405338624533095062729550340075500007000961 : Int) * 521198347477702345016552239817488578084223762724347795706445137614553030987212357613034256490236801 = (893040176273389550352809730111613797830405338624533095062729550340075500007000961 : Int) * 521198347477702345016552239817488578084223762724347795706445137614553030987212357613034256490236801 := rfl
  have hBridge19 : (q11EdgeS001G000082P06LogP3 * (q11EdgeS001G000082P06LogY ^ 2)) = q11EdgeS001G000082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P06LogY ^ 2) 3 q11EdgeS001G000082P06LogP3 q11EdgeS001G000082P06LogP4 q11EdgeS001G000082P06LogP3_exact hBridge19
theorem q11EdgeS001G000082P06LogP5_exact : (q11EdgeS001G000082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G000082P06LogP5 := by
  have hBridge1 : q11EdgeS001G000082P06LogP5 = N3.frac (154379186049421211174415742920085455878208715866994744592039171443516871013288718646469566686926846049) (2490312150613253273923576329280969125846323346916646706959028352893194792244900086979600443400090449993666924300139654396001) := rfl
  have hBridge2 : q11EdgeS001G000082P06LogP4 = N3.frac (893040176273389550352809730111613797830405338624533095062729550340075500007000961) (521198347477702345016552239817488578084223762724347795706445137614553030987212357613034256490236801) := rfl
  have hBridge3 : q11EdgeS001G000082P06LogY = N3.frac (-13147975153) (2185875280399) := rfl
  have hInt4 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13147975153 : Int) * (-13147975153 : Int) * (4778050741459406873599201 : Int) = (172869250623905373409 : Int) * 2185875280399 * 2185875280399 := rfl
  have hBridge8 : (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogY) = N3.frac (172869250623905373409) (4778050741459406873599201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P06LogY ^ 2) = (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogY) := pow_two q11EdgeS001G000082P06LogY
  have hBridge10 : (q11EdgeS001G000082P06LogY ^ 2) = N3.frac (172869250623905373409) (4778050741459406873599201) := hBridge9.trans hBridge8
  have hInt11 : (521198347477702345016552239817488578084223762724347795706445137614553030987212357613034256490236801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2490312150613253273923576329280969125846323346916646706959028352893194792244900086979600443400090449993666924300139654396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (893040176273389550352809730111613797830405338624533095062729550340075500007000961 : Int) * (172869250623905373409 : Int) * (2490312150613253273923576329280969125846323346916646706959028352893194792244900086979600443400090449993666924300139654396001 : Int) = (154379186049421211174415742920085455878208715866994744592039171443516871013288718646469566686926846049 : Int) * 521198347477702345016552239817488578084223762724347795706445137614553030987212357613034256490236801 * 4778050741459406873599201 := rfl
  have hBridge15 : (q11EdgeS001G000082P06LogP4 * (q11EdgeS001G000082P06LogY ^ 2)) = N3.frac (154379186049421211174415742920085455878208715866994744592039171443516871013288718646469566686926846049) (2490312150613253273923576329280969125846323346916646706959028352893194792244900086979600443400090449993666924300139654396001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2490312150613253273923576329280969125846323346916646706959028352893194792244900086979600443400090449993666924300139654396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2490312150613253273923576329280969125846323346916646706959028352893194792244900086979600443400090449993666924300139654396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (154379186049421211174415742920085455878208715866994744592039171443516871013288718646469566686926846049 : Int) * 2490312150613253273923576329280969125846323346916646706959028352893194792244900086979600443400090449993666924300139654396001 = (154379186049421211174415742920085455878208715866994744592039171443516871013288718646469566686926846049 : Int) * 2490312150613253273923576329280969125846323346916646706959028352893194792244900086979600443400090449993666924300139654396001 := rfl
  have hBridge19 : (q11EdgeS001G000082P06LogP4 * (q11EdgeS001G000082P06LogY ^ 2)) = q11EdgeS001G000082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P06LogY ^ 2) 4 q11EdgeS001G000082P06LogP4 q11EdgeS001G000082P06LogP5 q11EdgeS001G000082P06LogP4_exact hBridge19
theorem q11EdgeS001G000082P06LogP6_exact : (q11EdgeS001G000082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G000082P06LogP6 := by
  have hBridge1 : q11EdgeS001G000082P06LogP6 = N3.frac (26687414204291911428554492952886880207538096451274284150603106841398961482636323787613395349246764744717614132868001311041) (11898837817703024929290557107380849146348216744456772731950908929266935049120645784630913762336393365569376299794004171313206572283676504168611195201) := rfl
  have hBridge2 : q11EdgeS001G000082P06LogP5 = N3.frac (154379186049421211174415742920085455878208715866994744592039171443516871013288718646469566686926846049) (2490312150613253273923576329280969125846323346916646706959028352893194792244900086979600443400090449993666924300139654396001) := rfl
  have hBridge3 : q11EdgeS001G000082P06LogY = N3.frac (-13147975153) (2185875280399) := rfl
  have hInt4 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13147975153 : Int) * (-13147975153 : Int) * (4778050741459406873599201 : Int) = (172869250623905373409 : Int) * 2185875280399 * 2185875280399 := rfl
  have hBridge8 : (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogY) = N3.frac (172869250623905373409) (4778050741459406873599201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P06LogY ^ 2) = (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogY) := pow_two q11EdgeS001G000082P06LogY
  have hBridge10 : (q11EdgeS001G000082P06LogY ^ 2) = N3.frac (172869250623905373409) (4778050741459406873599201) := hBridge9.trans hBridge8
  have hInt11 : (2490312150613253273923576329280969125846323346916646706959028352893194792244900086979600443400090449993666924300139654396001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11898837817703024929290557107380849146348216744456772731950908929266935049120645784630913762336393365569376299794004171313206572283676504168611195201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (154379186049421211174415742920085455878208715866994744592039171443516871013288718646469566686926846049 : Int) * (172869250623905373409 : Int) * (11898837817703024929290557107380849146348216744456772731950908929266935049120645784630913762336393365569376299794004171313206572283676504168611195201 : Int) = (26687414204291911428554492952886880207538096451274284150603106841398961482636323787613395349246764744717614132868001311041 : Int) * 2490312150613253273923576329280969125846323346916646706959028352893194792244900086979600443400090449993666924300139654396001 * 4778050741459406873599201 := rfl
  have hBridge15 : (q11EdgeS001G000082P06LogP5 * (q11EdgeS001G000082P06LogY ^ 2)) = N3.frac (26687414204291911428554492952886880207538096451274284150603106841398961482636323787613395349246764744717614132868001311041) (11898837817703024929290557107380849146348216744456772731950908929266935049120645784630913762336393365569376299794004171313206572283676504168611195201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11898837817703024929290557107380849146348216744456772731950908929266935049120645784630913762336393365569376299794004171313206572283676504168611195201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11898837817703024929290557107380849146348216744456772731950908929266935049120645784630913762336393365569376299794004171313206572283676504168611195201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26687414204291911428554492952886880207538096451274284150603106841398961482636323787613395349246764744717614132868001311041 : Int) * 11898837817703024929290557107380849146348216744456772731950908929266935049120645784630913762336393365569376299794004171313206572283676504168611195201 = (26687414204291911428554492952886880207538096451274284150603106841398961482636323787613395349246764744717614132868001311041 : Int) * 11898837817703024929290557107380849146348216744456772731950908929266935049120645784630913762336393365569376299794004171313206572283676504168611195201 := rfl
  have hBridge19 : (q11EdgeS001G000082P06LogP5 * (q11EdgeS001G000082P06LogY ^ 2)) = q11EdgeS001G000082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P06LogY ^ 2) 5 q11EdgeS001G000082P06LogP5 q11EdgeS001G000082P06LogP6 q11EdgeS001G000082P06LogP5_exact hBridge19
def q11EdgeS001G000082P06LogPositive : QI := ⟨((748896165429 : Rat) / 1099511627776), ((748896165431 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G000082P06LogPositive_exact : logPos q11EdgeS001G000082P06LogArgument q11EdgeS001G000082P06LogK = q11EdgeS001G000082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G000082P06LogArgument q11EdgeS001G000082P06LogK q11EdgeS001G000082P06LogDown q11EdgeS001G000082P06LogUp q11EdgeS001G000082P06LogY q11EdgeS001G000082P06LogH0 q11EdgeS001G000082P06LogP6 q11EdgeS001G000082P06LogPositive
    q11EdgeS001G000082P06LogDown_exact q11EdgeS001G000082P06LogUp_exact q11EdgeS001G000082P06LogY_exact q11EdgeS001G000082P06LogH0_exact q11EdgeS001G000082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P06LogDown = N3.frac (1086363652623) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G000082P06LogUp = N3.frac (67897728289) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G000082P06LogY = N3.frac (-13147975153) (2185875280399) := rfl
  have hBridge7 : q11EdgeS001G000082P06LogH0 = N3.frac (8629035668672762708460964575214165544881417733765991924142944168846104273140823834193768379560874917027954727290509592438194668) (8628931601874922594145191980958558021057510397066180839613033242774919955128578801384315536381313409228055892699983902482143465) := rfl
  have hBridge8 : q11EdgeS001G000082P06LogP6 = N3.frac (26687414204291911428554492952886880207538096451274284150603106841398961482636323787613395349246764744717614132868001311041) (11898837817703024929290557107380849146348216744456772731950908929266935049120645784630913762336393365569376299794004171313206572283676504168611195201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1086363652623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1086363652622 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G000082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2185875280399 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2185875280398 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-13147975153 : Int) * 1 < (0 : Int) * 2185875280399 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13147975152 rfl
  have hBridge16 : q11EdgeS001G000082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G000082P06LogY) = N3.frac (13147975153) (2185875280399) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-13147975153) (2185875280399))
  have hInt18 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8628931601874922594145191980958558021057510397066180839613033242774919955128578801384315536381313409228055892699983902482143465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18861768284792138659603541997095474283077796085691895869749180286205536397761462685574308052448195534180275308593221570020941618647420442535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-13147975153 : Int) * (8629035668672762708460964575214165544881417733765991924142944168846104273140823834193768379560874917027954727290509592438194668 : Int) * (18861768284792138659603541997095474283077796085691895869749180286205536397761462685574308052448195534180275308593221570020941618647420442535 : Int) = (-113454346566060224578709745105329048237729586694968830935030090752254815664102677041929858441903456460024485360824511134085540183041084204 : Int) * 2185875280399 * 8628931601874922594145191980958558021057510397066180839613033242774919955128578801384315536381313409228055892699983902482143465 := rfl
  have hBridge22 : (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogH0) = N3.frac (-113454346566060224578709745105329048237729586694968830935030090752254815664102677041929858441903456460024485360824511134085540183041084204) (18861768284792138659603541997095474283077796085691895869749180286205536397761462685574308052448195534180275308593221570020941618647420442535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (18861768284792138659603541997095474283077796085691895869749180286205536397761462685574308052448195534180275308593221570020941618647420442535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18861768284792138659603541997095474283077796085691895869749180286205536397761462685574308052448195534180275308593221570020941618647420442535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-113454346566060224578709745105329048237729586694968830935030090752254815664102677041929858441903456460024485360824511134085540183041084204 : Int) * (18861768284792138659603541997095474283077796085691895869749180286205536397761462685574308052448195534180275308593221570020941618647420442535 : Int) = (-226908693132120449157419490210658096475459173389937661870060181504509631328205354083859716883806912920048970721649022268171080366082168408 : Int) * 1 * 18861768284792138659603541997095474283077796085691895869749180286205536397761462685574308052448195534180275308593221570020941618647420442535 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogH0)) = N3.frac (-226908693132120449157419490210658096475459173389937661870060181504509631328205354083859716883806912920048970721649022268171080366082168408) (18861768284792138659603541997095474283077796085691895869749180286205536397761462685574308052448195534180275308593221570020941618647420442535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11898837817703024929290557107380849146348216744456772731950908929266935049120645784630913762336393365569376299794004171313206572283676504168611195201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26009375451193824863423483665239035980256628063183075024387810322064274508015912442860055984970651893326323731599763953908231048242391040320171088684396398165199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13147975153 : Int) * (26687414204291911428554492952886880207538096451274284150603106841398961482636323787613395349246764744717614132868001311041 : Int) * (26009375451193824863423483665239035980256628063183075024387810322064274508015912442860055984970651893326323731599763953908231048242391040320171088684396398165199 : Int) = (350885458855849317421511208051070300588398375442271763199991358715317857333706426094803771221862220129183578620390121866338492564273 : Int) * 2185875280399 * 11898837817703024929290557107380849146348216744456772731950908929266935049120645784630913762336393365569376299794004171313206572283676504168611195201 := rfl
  have hBridge32 : ((-q11EdgeS001G000082P06LogY) * q11EdgeS001G000082P06LogP6) = N3.frac (350885458855849317421511208051070300588398375442271763199991358715317857333706426094803771221862220129183578620390121866338492564273) (26009375451193824863423483665239035980256628063183075024387810322064274508015912442860055984970651893326323731599763953908231048242391040320171088684396398165199) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2185875280399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-13147975153 : Int) * (-13147975153 : Int) * (4778050741459406873599201 : Int) = (172869250623905373409 : Int) * 2185875280399 * 2185875280399 := rfl
  have hBridge37 : (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogY) = N3.frac (172869250623905373409) (4778050741459406873599201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G000082P06LogY ^ 2) = (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogY) := pow_two q11EdgeS001G000082P06LogY
  have hBridge39 : (q11EdgeS001G000082P06LogY ^ 2) = N3.frac (172869250623905373409) (4778050741459406873599201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4778050741459406873599201 - (172869250623905373409 : Int) * 1) * (4778050741459406873599201 : Int) = (4777877872208782968225792 : Int) * 1 * 4778050741459406873599201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G000082P06LogY ^ 2)) = N3.frac (4777877872208782968225792) (4778050741459406873599201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26009375451193824863423483665239035980256628063183075024387810322064274508015912442860055984970651893326323731599763953908231048242391040320171088684396398165199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4778050741459406873599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26008434435393295639180811531810825576380349041025212368483994449239185866291073928455632688410522329444959639089296127167387290876723059250368000292631775019008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4777877872208782968225792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (350885458855849317421511208051070300588398375442271763199991358715317857333706426094803771221862220129183578620390121866338492564273 : Int) * 4778050741459406873599201 * (26008434435393295639180811531810825576380349041025212368483994449239185866291073928455632688410522329444959639089296127167387290876723059250368000292631775019008 : Int) = (350885458855849317421511208051070300588398375442271763199991358715317857333706426094803771221862220129183578620390121866338492564273 : Int) * 26009375451193824863423483665239035980256628063183075024387810322064274508015912442860055984970651893326323731599763953908231048242391040320171088684396398165199 * (4777877872208782968225792 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G000082P06LogY) * q11EdgeS001G000082P06LogP6) / ((1 : Rat) - (q11EdgeS001G000082P06LogY ^ 2))) = N3.frac (350885458855849317421511208051070300588398375442271763199991358715317857333706426094803771221862220129183578620390121866338492564273) (26008434435393295639180811531810825576380349041025212368483994449239185866291073928455632688410522329444959639089296127167387290876723059250368000292631775019008) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26008434435393295639180811531810825576380349041025212368483994449239185866291073928455632688410522329444959639089296127167387290876723059250368000292631775019008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13004217217696647819590405765905412788190174520512606184241997224619592933145536964227816344205261164722479819544648063583693645438361529625184000146315887509504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (350885458855849317421511208051070300588398375442271763199991358715317857333706426094803771221862220129183578620390121866338492564273 : Int) * (13004217217696647819590405765905412788190174520512606184241997224619592933145536964227816344205261164722479819544648063583693645438361529625184000146315887509504 : Int) = (350885458855849317421511208051070300588398375442271763199991358715317857333706426094803771221862220129183578620390121866338492564273 : Int) * 1 * 26008434435393295639180811531810825576380349041025212368483994449239185866291073928455632688410522329444959639089296127167387290876723059250368000292631775019008 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G000082P06LogY) * q11EdgeS001G000082P06LogP6) / ((1 : Rat) - (q11EdgeS001G000082P06LogY ^ 2)))) = N3.frac (350885458855849317421511208051070300588398375442271763199991358715317857333706426094803771221862220129183578620390121866338492564273) (13004217217696647819590405765905412788190174520512606184241997224619592933145536964227816344205261164722479819544648063583693645438361529625184000146315887509504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G000082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G000082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G000082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G000082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((67897728289 : Int) * 1099511627776 - (1086363652623 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G000082P06LogUp - q11EdgeS001G000082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1086363652623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1086363652623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1086363652623 : Int) = (1 : Int) * 1099511627776 * (1086363652623 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G000082P06LogUp - q11EdgeS001G000082P06LogDown) / q11EdgeS001G000082P06LogDown) = N3.frac (1) (1086363652623) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (18861768284792138659603541997095474283077796085691895869749180286205536397761462685574308052448195534180275308593221570020941618647420442535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13004217217696647819590405765905412788190174520512606184241997224619592933145536964227816344205261164722479819544648063583693645438361529625184000146315887509504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (15019870886439628231626918659620751770359651571192060142799506794435629837783095193683127877557076645254464191574068513439166160481307566717087520168994850073477120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-226908693132120449157419490210658096475459173389937661870060181504509631328205354083859716883806912920048970721649022268171080366082168408 : Int) * 13004217217696647819590405765905412788190174520512606184241997224619592933145536964227816344205261164722479819544648063583693645438361529625184000146315887509504 - (350885458855849317421511208051070300588398375442271763199991358715317857333706426094803771221862220129183578620390121866338492564273 : Int) * 18861768284792138659603541997095474283077796085691895869749180286205536397761462685574308052448195534180275308593221570020941618647420442535) * (15019870886439628231626918659620751770359651571192060142799506794435629837783095193683127877557076645254464191574068513439166160481307566717087520168994850073477120 : Int) = (-180690337321295222822715853413154508070358924909881445367476757942428896188491417406782170694075981929977031136221128451281620367884879622706043089973708897265171 : Int) * 18861768284792138659603541997095474283077796085691895869749180286205536397761462685574308052448195534180275308593221570020941618647420442535 * 13004217217696647819590405765905412788190174520512606184241997224619592933145536964227816344205261164722479819544648063583693645438361529625184000146315887509504 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082P06LogY) * q11EdgeS001G000082P06LogP6) / ((1 : Rat) - (q11EdgeS001G000082P06LogY ^ 2))))) = N3.frac (-180690337321295222822715853413154508070358924909881445367476757942428896188491417406782170694075981929977031136221128451281620367884879622706043089973708897265171) (15019870886439628231626918659620751770359651571192060142799506794435629837783095193683127877557076645254464191574068513439166160481307566717087520168994850073477120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G000082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15019870886439628231626918659620751770359651571192060142799506794435629837783095193683127877557076645254464191574068513439166160481307566717087520168994850073477120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1432406510013544867670719018899989296947446019286352171211195640033305152681645888679802692180354752088018817098051883071819892929201847717007400528811917312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-180690337321295222822715853413154508070358924909881445367476757942428896188491417406782170694075981929977031136221128451281620367884879622706043089973708897265171 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 15019870886439628231626918659620751770359651571192060142799506794435629837783095193683127877557076645254464191574068513439166160481307566717087520168994850073477120) * (1432406510013544867670719018899989296947446019286352171211195640033305152681645888679802692180354752088018817098051883071819892929201847717007400528811917312000000000000000000000 : Int) = (975636560438989598950261814807999893684584989678635588589462948055745187187192061536117981602941662504490945612842513963447290740243150853832881204462159848001989076308657755229 : Int) * 15019870886439628231626918659620751770359651571192060142799506794435629837783095193683127877557076645254464191574068513439166160481307566717087520168994850073477120 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082P06LogY) * q11EdgeS001G000082P06LogP6) / ((1 : Rat) - (q11EdgeS001G000082P06LogY ^ 2))))) + ((q11EdgeS001G000082P06LogK : Rat) * L2.lo)) = N3.frac (975636560438989598950261814807999893684584989678635588589462948055745187187192061536117981602941662504490945612842513963447290740243150853832881204462159848001989076308657755229) (1432406510013544867670719018899989296947446019286352171211195640033305152681645888679802692180354752088018817098051883071819892929201847717007400528811917312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (18861768284792138659603541997095474283077796085691895869749180286205536397761462685574308052448195534180275308593221570020941618647420442535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13004217217696647819590405765905412788190174520512606184241997224619592933145536964227816344205261164722479819544648063583693645438361529625184000146315887509504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (15019870886439628231626918659620751770359651571192060142799506794435629837783095193683127877557076645254464191574068513439166160481307566717087520168994850073477120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-226908693132120449157419490210658096475459173389937661870060181504509631328205354083859716883806912920048970721649022268171080366082168408 : Int) * 13004217217696647819590405765905412788190174520512606184241997224619592933145536964227816344205261164722479819544648063583693645438361529625184000146315887509504 + (350885458855849317421511208051070300588398375442271763199991358715317857333706426094803771221862220129183578620390121866338492564273 : Int) * 18861768284792138659603541997095474283077796085691895869749180286205536397761462685574308052448195534180275308593221570020941618647420442535) * (15019870886439628231626918659620751770359651571192060142799506794435629837783095193683127877557076645254464191574068513439166160481307566717087520168994850073477120 : Int) = (-180690337321295222822715852602609098113347001666190554769504363583228648916843644414802132061691731489115186857224416928779891869470813009604861578731791073794541 : Int) * 18861768284792138659603541997095474283077796085691895869749180286205536397761462685574308052448195534180275308593221570020941618647420442535 * 13004217217696647819590405765905412788190174520512606184241997224619592933145536964227816344205261164722479819544648063583693645438361529625184000146315887509504 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082P06LogY) * q11EdgeS001G000082P06LogP6) / ((1 : Rat) - (q11EdgeS001G000082P06LogY ^ 2))))) = N3.frac (-180690337321295222822715852602609098113347001666190554769504363583228648916843644414802132061691731489115186857224416928779891869470813009604861578731791073794541) (15019870886439628231626918659620751770359651571192060142799506794435629837783095193683127877557076645254464191574068513439166160481307566717087520168994850073477120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (15019870886439628231626918659620751770359651571192060142799506794435629837783095193683127877557076645254464191574068513439166160481307566717087520168994850073477120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1086363652623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (15019870886439628231626918659620751770359651571192060142799506794435629837783095193683127877557076645254464191574068513439166160481307566717087520168994850073477120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-180690337321295222822715852602609098113347001666190554769504363583228648916843644414802132061691731489115186857224416928779891869470813009604861578731791073794541 : Int) * 1086363652623 + (1 : Int) * 15019870886439628231626918659620751770359651571192060142799506794435629837783095193683127877557076645254464191574068513439166160481307566717087520168994850073477120) * (15019870886439628231626918659620751770359651571192060142799506794435629837783095193683127877557076645254464191574068513439166160481307566717087520168994850073477120 : Int) = (-180690337307469400456352161986989771955985919804144145312556565175922373921291951825998184568372736875680400288090758028524456023408439755253335254601713661893101 : Int) * 15019870886439628231626918659620751770359651571192060142799506794435629837783095193683127877557076645254464191574068513439166160481307566717087520168994850073477120 * 1086363652623 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082P06LogY) * q11EdgeS001G000082P06LogP6) / ((1 : Rat) - (q11EdgeS001G000082P06LogY ^ 2))))) + ((q11EdgeS001G000082P06LogUp - q11EdgeS001G000082P06LogDown) / q11EdgeS001G000082P06LogDown)) = N3.frac (-180690337307469400456352161986989771955985919804144145312556565175922373921291951825998184568372736875680400288090758028524456023408439755253335254601713661893101) (15019870886439628231626918659620751770359651571192060142799506794435629837783095193683127877557076645254464191574068513439166160481307566717087520168994850073477120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G000082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (15019870886439628231626918659620751770359651571192060142799506794435629837783095193683127877557076645254464191574068513439166160481307566717087520168994850073477120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1432406510013544867670719018899989296947446019286352171211195640033305152681645888679802692180354752088018817098051883071819892929201847717007400528811917312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-180690337307469400456352161986989771955985919804144145312556565175922373921291951825998184568372736875680400288090758028524456023408439755253335254601713661893101 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 15019870886439628231626918659620751770359651571192060142799506794435629837783095193683127877557076645254464191574068513439166160481307566717087520168994850073477120) * (1432406510013544867670719018899989296947446019286352171211195640033305152681645888679802692180354752088018817098051883071819892929201847717007400528811917312000000000000000000000 : Int) = (975636560440308132121093834834455235438163168443489833949387249616881297722813606600588236116061011054141114863873192432915562809797528255269865647731250767695855569549872016291 : Int) * 15019870886439628231626918659620751770359651571192060142799506794435629837783095193683127877557076645254464191574068513439166160481307566717087520168994850073477120 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082P06LogY) * q11EdgeS001G000082P06LogP6) / ((1 : Rat) - (q11EdgeS001G000082P06LogY ^ 2))))) + ((q11EdgeS001G000082P06LogUp - q11EdgeS001G000082P06LogDown) / q11EdgeS001G000082P06LogDown)) + ((q11EdgeS001G000082P06LogK : Rat) * L2.hi)) = N3.frac (975636560440308132121093834834455235438163168443489833949387249616881297722813606600588236116061011054141114863873192432915562809797528255269865647731250767695855569549872016291) (1432406510013544867670719018899989296947446019286352171211195640033305152681645888679802692180354752088018817098051883071819892929201847717007400528811917312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1432406510013544867670719018899989296947446019286352171211195640033305152681645888679802692180354752088018817098051883071819892929201847717007400528811917312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (748896165429 : Int) * 1432406510013544867670719018899989296947446019286352171211195640033305152681645888679802692180354752088018817098051883071819892929201847717007400528811917312000000000000000000000 ≤ (975636560438989598950261814807999893684584989678635588589462948055745187187192061536117981602941662504490945612842513963447290740243150853832881204462159848001989076308657755229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1371016828691084583416861878889045542053255007391356483146494460555379977575005594055491926665241302702401679707344782981264452524475258547833140959154743729902965853523965640704 rfl
  have hInt115 : (975636560438989598950261814807999893684584989678635588589462948055745187187192061536117981602941662504490945612842513963447290740243150853832881204462159848001989076308657755229 : Int) * 1099511627776 < ((748896165429 : Int)+1) * 1432406510013544867670719018899989296947446019286352171211195640033305152681645888679802692180354752088018817098051883071819892929201847717007400528811917312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61389681322460284253857140010943754894191011894995688064701179477925175106640294624310765515113449385617137390707100090555440404726589169174259569657173582097034146476034359295 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082P06LogY) * q11EdgeS001G000082P06LogP6) / ((1 : Rat) - (q11EdgeS001G000082P06LogY ^ 2))))) + ((q11EdgeS001G000082P06LogK : Rat) * L2.lo))) = N3.frac (748896165429) 1099511627776 := root129_rdn_cert (748896165429 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1432406510013544867670719018899989296947446019286352171211195640033305152681645888679802692180354752088018817098051883071819892929201847717007400528811917312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((748896165431 : Int)-1) * 1432406510013544867670719018899989296947446019286352171211195640033305152681645888679802692180354752088018817098051883071819892929201847717007400528811917312000000000000000000000 < (975636560440308132121093834834455235438163168443489833949387249616881297722813606600588236116061011054141114863873192432915562809797528255269865647731250767695855569549872016291 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1388352871615704739296286254836177851324217443179468117559961695436783070625188108228554505671448899169026912288029040291214347195481177538413024330686870004775360244588600098815 rfl
  have hInt119 : (975636560440308132121093834834455235438163168443489833949387249616881297722813606600588236116061011054141114863873192432915562809797528255269865647731250767695855569549872016291 : Int) * 1099511627776 ≤ (748896165431 : Int) * 1432406510013544867670719018899989296947446019286352171211195640033305152681645888679802692180354752088018817098051883071819892929201847717007400528811917312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44053638397840128374432764063811445623228576106884053651233944596522082056457780451248186508905852918991904810022842780605545733720670178594376198125047307224639755411399901184 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082P06LogY) * q11EdgeS001G000082P06LogP6) / ((1 : Rat) - (q11EdgeS001G000082P06LogY ^ 2))))) + ((q11EdgeS001G000082P06LogUp - q11EdgeS001G000082P06LogDown) / q11EdgeS001G000082P06LogDown)) + ((q11EdgeS001G000082P06LogK : Rat) * L2.hi))) = N3.frac (748896165431) 1099511627776 := root129_rup_cert (748896165431 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G000082P06LogPositive.lo = N3.frac (748896165429) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G000082P06LogPositive.hi = N3.frac (748896165431) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (748896165429 : Int) * 1099511627776 = (748896165429 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082P06LogY) * q11EdgeS001G000082P06LogP6) / ((1 : Rat) - (q11EdgeS001G000082P06LogY ^ 2))))) + ((q11EdgeS001G000082P06LogK : Rat) * L2.lo))) = q11EdgeS001G000082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (748896165431 : Int) * 1099511627776 = (748896165431 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G000082P06LogY * q11EdgeS001G000082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082P06LogY) * q11EdgeS001G000082P06LogP6) / ((1 : Rat) - (q11EdgeS001G000082P06LogY ^ 2))))) + ((q11EdgeS001G000082P06LogUp - q11EdgeS001G000082P06LogDown) / q11EdgeS001G000082P06LogDown)) + ((q11EdgeS001G000082P06LogK : Rat) * L2.hi))) = q11EdgeS001G000082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G000082P06LogValue : QI := ⟨((748896165429 : Rat) / 1099511627776), ((748896165431 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G000082P06LogValue_exact : logI q11EdgeS001G000082P06LogArgument = q11EdgeS001G000082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G000082P06LogArgument q11EdgeS001G000082P06LogK q11EdgeS001G000082P06LogPositive q11EdgeS001G000082P06LogValue q11EdgeS001G000082P06LogK_exact q11EdgeS001G000082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P06LogArgument = N3.frac (3093596535551462452978548893875889736026481) (1565518762650691635176125496485812025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565518762650691635176125496485812025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565518762650691635176125496485812024999999 rfl
  have hInt7 : (0 : Int) * 1565518762650691635176125496485812025000000 < (3093596535551462452978548893875889736026481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3093596535551462452978548893875889736026480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G000082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G000082P06LogPositive.lo = N3.frac (748896165429) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G000082P06LogPositive.hi = N3.frac (748896165431) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G000082P06LogValue.lo = N3.frac (748896165429) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G000082P06LogValue.hi = N3.frac (748896165431) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (748896165429 : Int) * 1099511627776 = (748896165429 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G000082P06LogPositive.lo = q11EdgeS001G000082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (748896165431 : Int) * 1099511627776 = (748896165431 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G000082P06LogPositive.hi = q11EdgeS001G000082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G000082P06AtanMagnitude : Rat := ((585537265953523492147 : Rat) / 29648921975000000000)
def q11EdgeS001G000082P06AtanReduced : Rat := ((29648921975000000000 : Rat) / 585537265953523492147)
def q11EdgeS001G000082P06AtanRatio : Rat := ((29648921975000000000 : Rat) / 585537265953523492147)
def q11EdgeS001G000082P06AtanDown : Rat := ((55674226659 : Rat) / 1099511627776)
def q11EdgeS001G000082P06AtanUp : Rat := ((13918556665 : Rat) / 274877906944)
def q11EdgeS001G000082P06AtanIndex : Nat := 0
theorem q11EdgeS001G000082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G000082P06AtanArgument = q11EdgeS001G000082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G000082P06AtanArgument = N3.frac (585537265953523492147) (29648921975000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29648921975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29648921974999999999 rfl
  have hInt5 : (0 : Int) * 29648921975000000000 ≤ (585537265953523492147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 585537265953523492147 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G000082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G000082P06AtanMagnitude = N3.frac (585537265953523492147) (29648921975000000000) := rfl
  have hInt8 : (29648921975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29648921975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (585537265953523492147 : Int) * 29648921975000000000 = (585537265953523492147 : Int) * 29648921975000000000 := rfl
  have hBridge11 : q11EdgeS001G000082P06AtanArgument = q11EdgeS001G000082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G000082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G000082P06AtanMagnitude = q11EdgeS001G000082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G000082P06AtanMagnitude = N3.frac (585537265953523492147) (29648921975000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29648921975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29648921974999999999 rfl
  have hInt5 : (1 : Int) * 29648921975000000000 < (585537265953523492147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 555888343978523492146 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G000082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (29648921975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (585537265953523492147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (585537265953523492147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 29648921975000000000 * (585537265953523492147 : Int) = (29648921975000000000 : Int) * 1 * (585537265953523492147 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G000082P06AtanMagnitude) = N3.frac (29648921975000000000) (585537265953523492147) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G000082P06AtanReduced = N3.frac (29648921975000000000) (585537265953523492147) := rfl
  have hInt14 : (585537265953523492147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (585537265953523492147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29648921975000000000 : Int) * 585537265953523492147 = (29648921975000000000 : Int) * 585537265953523492147 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G000082P06AtanMagnitude) = q11EdgeS001G000082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G000082P06AtanIndex_exact : atIdx q11EdgeS001G000082P06AtanReduced = q11EdgeS001G000082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G000082P06AtanReduced = N3.frac (29648921975000000000) (585537265953523492147) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (585537265953523492147 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 585537265953523492146 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (29648921975000000000 : Int) * 8 < (1 : Int) * 585537265953523492147 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348345890153523492146 rfl
  have hBridge13 : q11EdgeS001G000082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G000082P06AtanIndex]
theorem q11EdgeS001G000082P06AtanRatio_exact : (q11EdgeS001G000082P06AtanReduced - (q11EdgeS001G000082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G000082P06AtanReduced * ((q11EdgeS001G000082P06AtanIndex : Rat) / 4)) = q11EdgeS001G000082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G000082P06AtanReduced = N3.frac (29648921975000000000) (585537265953523492147) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G000082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G000082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G000082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G000082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (585537265953523492147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (585537265953523492147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((29648921975000000000 : Int) * 1 - (0 : Int) * 585537265953523492147) * (585537265953523492147 : Int) = (29648921975000000000 : Int) * 585537265953523492147 * 1 := rfl
  have hBridge16 : (q11EdgeS001G000082P06AtanReduced - ((q11EdgeS001G000082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (29648921975000000000) (585537265953523492147) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (585537265953523492147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29648921975000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 585537265953523492147 * 1 := rfl
  have hBridge22 : (q11EdgeS001G000082P06AtanReduced * ((q11EdgeS001G000082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G000082P06AtanReduced * ((q11EdgeS001G000082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (585537265953523492147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (585537265953523492147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (29648921975000000000 : Int) * 1 * (585537265953523492147 : Int) = (29648921975000000000 : Int) * 585537265953523492147 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G000082P06AtanReduced - ((q11EdgeS001G000082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G000082P06AtanReduced * ((q11EdgeS001G000082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (29648921975000000000) (585537265953523492147) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G000082P06AtanRatio = N3.frac (29648921975000000000) (585537265953523492147) := rfl
  have hInt35 : (585537265953523492147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (585537265953523492147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (29648921975000000000 : Int) * 585537265953523492147 = (29648921975000000000 : Int) * 585537265953523492147 := rfl
  have hBridge38 : ((q11EdgeS001G000082P06AtanReduced - ((q11EdgeS001G000082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G000082P06AtanReduced * ((q11EdgeS001G000082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G000082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G000082P06AtanDown_exact : rdn q11EdgeS001G000082P06AtanRatio = q11EdgeS001G000082P06AtanDown := by
  have hBridge1 : q11EdgeS001G000082P06AtanRatio = N3.frac (29648921975000000000) (585537265953523492147) := rfl
  have hInt2 : 0 < (585537265953523492147 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (55674226659 : Int) * 585537265953523492147 ≤ (29648921975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 548236116126715453127 rfl
  have hInt4 : (29648921975000000000 : Int) * 1099511627776 < ((55674226659 : Int)+1) * 585537265953523492147 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37301149826808039019 rfl
  have hBridge5 : (rdn q11EdgeS001G000082P06AtanRatio) = N3.frac (55674226659) 1099511627776 := root129_rdn_cert (55674226659 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G000082P06AtanDown = N3.frac (55674226659) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55674226659 : Int) * 1099511627776 = (55674226659 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G000082P06AtanRatio) = q11EdgeS001G000082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G000082P06AtanUp_exact : rup q11EdgeS001G000082P06AtanRatio = q11EdgeS001G000082P06AtanUp := by
  have hBridge1 : q11EdgeS001G000082P06AtanRatio = N3.frac (29648921975000000000) (585537265953523492147) := rfl
  have hInt2 : 0 < (585537265953523492147 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((55674226660 : Int)-1) * 585537265953523492147 < (29648921975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 548236116126715453126 rfl
  have hInt4 : (29648921975000000000 : Int) * 1099511627776 ≤ (55674226660 : Int) * 585537265953523492147 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37301149826808039020 rfl
  have hBridge5 : (rup q11EdgeS001G000082P06AtanRatio) = N3.frac (55674226660) 1099511627776 := root129_rup_cert (55674226660 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G000082P06AtanUp = N3.frac (13918556665) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55674226660 : Int) * 274877906944 = (13918556665 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G000082P06AtanRatio) = q11EdgeS001G000082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G000082P06AtanH0 : Rat := ((993317845223043234886398295817569366830750002967500592015886098820992935638721533602589201496651823718943035105794140198437 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G000082P06AtanH1 : Rat := ((821092237189313408035326000745707984989752842018148465793895262816531519407031211438479659607306249 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G000082P06AtanH2 : Rat := ((135798564361612424868579989517101452557451755145618824050985099336458560277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G000082P06AtanH3 : Rat := ((16044525800267929625311000300535654904550029011895 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G000082P06AtanH4 : Rat := ((13270287440134221565047407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G000082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G000082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G000082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G000082P06AtanP1 : Rat := ((3099619514077706302281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G000082P06AtanP2 : Rat := ((9607641132051316137827978892282186145802961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G000082P06AtanP3 : Rat := ((29780031937161884616209265559107922558694274209178229226930854041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G000082P06AtanP4 : Rat := ((92306768122284295497065575637837838056818625401883593452122315219081553963995436367521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G000082P06AtanP5 : Rat := ((286115859753278358204739186222799264377479948479637152379310624587489498751643825943230810573673087436615401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G000082P06AtanP6 : Rat := ((886850302178381830050668039080061411260676700702898841319877732774895420365264212392166083944586679787351827005359293777646029681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G000082P06AtanH6_exact : hsum (-q11EdgeS001G000082P06AtanDown ^ 2) 6 0 = q11EdgeS001G000082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G000082P06AtanDown = N3.frac (55674226659) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55674226659 : Int) * (55674226659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3099619514077706302281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanDown) = N3.frac (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P06AtanDown ^ 2) = (q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanDown) := pow_two q11EdgeS001G000082P06AtanDown
  have hBridge8 : (q11EdgeS001G000082P06AtanDown ^ 2) = N3.frac (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P06AtanDown ^ 2)) = N3.frac (-3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G000082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G000082P06AtanH5_exact : hsum (-q11EdgeS001G000082P06AtanDown ^ 2) 5 1 = q11EdgeS001G000082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G000082P06AtanDown = N3.frac (55674226659) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55674226659 : Int) * (55674226659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3099619514077706302281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanDown) = N3.frac (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P06AtanDown ^ 2) = (q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanDown) := pow_two q11EdgeS001G000082P06AtanDown
  have hBridge8 : (q11EdgeS001G000082P06AtanDown ^ 2) = N3.frac (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P06AtanDown ^ 2)) = N3.frac (-3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3099619514077706302281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P06AtanDown ^ 2)) * q11EdgeS001G000082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G000082P06AtanDown ^ 2)) * q11EdgeS001G000082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G000082P06AtanDown ^ 2)) * q11EdgeS001G000082P06AtanH6)) = q11EdgeS001G000082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P06AtanDown ^ 2) 5 0 q11EdgeS001G000082P06AtanH6 q11EdgeS001G000082P06AtanH5 q11EdgeS001G000082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d2e86f0b27df3408 : q11EdgeS001G000082P06AtanH4 = N3.frac (13270287440134221565047407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G000082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P06AtanH4_exact : hsum (-q11EdgeS001G000082P06AtanDown ^ 2) 4 2 = q11EdgeS001G000082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G000082P06AtanDown = N3.frac (55674226659) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55674226659 : Int) * (55674226659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3099619514077706302281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanDown) = N3.frac (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P06AtanDown ^ 2) = (q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanDown) := pow_two q11EdgeS001G000082P06AtanDown
  have hBridge8 : (q11EdgeS001G000082P06AtanDown ^ 2) = N3.frac (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P06AtanDown ^ 2)) = N3.frac (-3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P06AtanH4 = N3.frac (13270287440134221565047407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d2e86f0b27df3408
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3099619514077706302281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3099619514077706302281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P06AtanDown ^ 2)) * q11EdgeS001G000082P06AtanH5) = N3.frac (-3099619514077706302281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3099619514077706302281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13270287440134221565047407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G000082P06AtanDown ^ 2)) * q11EdgeS001G000082P06AtanH5)) = N3.frac (13270287440134221565047407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13270287440134221565047407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13270287440134221565047407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G000082P06AtanDown ^ 2)) * q11EdgeS001G000082P06AtanH5)) = q11EdgeS001G000082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P06AtanDown ^ 2) 4 1 q11EdgeS001G000082P06AtanH5 q11EdgeS001G000082P06AtanH4 q11EdgeS001G000082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_295385ba2ec07323 : q11EdgeS001G000082P06AtanH3 = N3.frac (16044525800267929625311000300535654904550029011895) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G000082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P06AtanH3_exact : hsum (-q11EdgeS001G000082P06AtanDown ^ 2) 3 3 = q11EdgeS001G000082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G000082P06AtanDown = N3.frac (55674226659) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55674226659 : Int) * (55674226659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3099619514077706302281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanDown) = N3.frac (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P06AtanDown ^ 2) = (q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanDown) := pow_two q11EdgeS001G000082P06AtanDown
  have hBridge8 : (q11EdgeS001G000082P06AtanDown ^ 2) = N3.frac (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P06AtanDown ^ 2)) = N3.frac (-3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P06AtanH3 = N3.frac (16044525800267929625311000300535654904550029011895) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_295385ba2ec07323
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P06AtanH4 = N3.frac (13270287440134221565047407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d2e86f0b27df3408
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3099619514077706302281 : Int) * (13270287440134221565047407 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4570315767428924989933265620494044523604137263 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P06AtanDown ^ 2)) * q11EdgeS001G000082P06AtanH4) = N3.frac (-4570315767428924989933265620494044523604137263) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4570315767428924989933265620494044523604137263 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16044525800267929625311000300535654904550029011895 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G000082P06AtanDown ^ 2)) * q11EdgeS001G000082P06AtanH4)) = N3.frac (16044525800267929625311000300535654904550029011895) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16044525800267929625311000300535654904550029011895 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16044525800267929625311000300535654904550029011895 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G000082P06AtanDown ^ 2)) * q11EdgeS001G000082P06AtanH4)) = q11EdgeS001G000082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P06AtanDown ^ 2) 3 2 q11EdgeS001G000082P06AtanH4 q11EdgeS001G000082P06AtanH3 q11EdgeS001G000082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_eeb1f6f176884fca : q11EdgeS001G000082P06AtanH2 = N3.frac (135798564361612424868579989517101452557451755145618824050985099336458560277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G000082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P06AtanH2_exact : hsum (-q11EdgeS001G000082P06AtanDown ^ 2) 2 4 = q11EdgeS001G000082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G000082P06AtanDown = N3.frac (55674226659) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55674226659 : Int) * (55674226659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3099619514077706302281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanDown) = N3.frac (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P06AtanDown ^ 2) = (q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanDown) := pow_two q11EdgeS001G000082P06AtanDown
  have hBridge8 : (q11EdgeS001G000082P06AtanDown ^ 2) = N3.frac (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P06AtanDown ^ 2)) = N3.frac (-3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P06AtanH2 = N3.frac (135798564361612424868579989517101452557451755145618824050985099336458560277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eeb1f6f176884fca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P06AtanH3 = N3.frac (16044525800267929625311000300535654904550029011895) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_295385ba2ec07323
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3099619514077706302281 : Int) * (16044525800267929625311000300535654904550029011895 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-49731925264633701866783608020654632252900982760767144875715632614632495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P06AtanDown ^ 2)) * q11EdgeS001G000082P06AtanH3) = N3.frac (-49731925264633701866783608020654632252900982760767144875715632614632495) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-49731925264633701866783608020654632252900982760767144875715632614632495 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135798564361612424868579989517101452557451755145618824050985099336458560277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G000082P06AtanDown ^ 2)) * q11EdgeS001G000082P06AtanH3)) = N3.frac (135798564361612424868579989517101452557451755145618824050985099336458560277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135798564361612424868579989517101452557451755145618824050985099336458560277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135798564361612424868579989517101452557451755145618824050985099336458560277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G000082P06AtanDown ^ 2)) * q11EdgeS001G000082P06AtanH3)) = q11EdgeS001G000082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P06AtanDown ^ 2) 2 3 q11EdgeS001G000082P06AtanH3 q11EdgeS001G000082P06AtanH2 q11EdgeS001G000082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_109b88985dab9ca9 : q11EdgeS001G000082P06AtanH1 = N3.frac (821092237189313408035326000745707984989752842018148465793895262816531519407031211438479659607306249) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G000082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P06AtanH1_exact : hsum (-q11EdgeS001G000082P06AtanDown ^ 2) 1 5 = q11EdgeS001G000082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G000082P06AtanDown = N3.frac (55674226659) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55674226659 : Int) * (55674226659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3099619514077706302281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanDown) = N3.frac (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P06AtanDown ^ 2) = (q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanDown) := pow_two q11EdgeS001G000082P06AtanDown
  have hBridge8 : (q11EdgeS001G000082P06AtanDown ^ 2) = N3.frac (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P06AtanDown ^ 2)) = N3.frac (-3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P06AtanH1 = N3.frac (821092237189313408035326000745707984989752842018148465793895262816531519407031211438479659607306249) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_109b88985dab9ca9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P06AtanH2 = N3.frac (135798564361612424868579989517101452557451755145618824050985099336458560277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eeb1f6f176884fca
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3099619514077706302281 : Int) * (135798564361612424868579989517101452557451755145618824050985099336458560277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-420923880078991228919118709856526377429466363054283545238585398341025006171800106786914621091837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P06AtanDown ^ 2)) * q11EdgeS001G000082P06AtanH2) = N3.frac (-420923880078991228919118709856526377429466363054283545238585398341025006171800106786914621091837) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-420923880078991228919118709856526377429466363054283545238585398341025006171800106786914621091837 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821092237189313408035326000745707984989752842018148465793895262816531519407031211438479659607306249 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G000082P06AtanDown ^ 2)) * q11EdgeS001G000082P06AtanH2)) = N3.frac (821092237189313408035326000745707984989752842018148465793895262816531519407031211438479659607306249) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821092237189313408035326000745707984989752842018148465793895262816531519407031211438479659607306249 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821092237189313408035326000745707984989752842018148465793895262816531519407031211438479659607306249 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G000082P06AtanDown ^ 2)) * q11EdgeS001G000082P06AtanH2)) = q11EdgeS001G000082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P06AtanDown ^ 2) 1 4 q11EdgeS001G000082P06AtanH2 q11EdgeS001G000082P06AtanH1 q11EdgeS001G000082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_be5840f512cdc4ff : q11EdgeS001G000082P06AtanH0 = N3.frac (993317845223043234886398295817569366830750002967500592015886098820992935638721533602589201496651823718943035105794140198437) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G000082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P06AtanH0_exact : hsum (-q11EdgeS001G000082P06AtanDown ^ 2) 0 6 = q11EdgeS001G000082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G000082P06AtanDown = N3.frac (55674226659) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55674226659 : Int) * (55674226659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3099619514077706302281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanDown) = N3.frac (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P06AtanDown ^ 2) = (q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanDown) := pow_two q11EdgeS001G000082P06AtanDown
  have hBridge8 : (q11EdgeS001G000082P06AtanDown ^ 2) = N3.frac (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P06AtanDown ^ 2)) = N3.frac (-3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P06AtanH0 = N3.frac (993317845223043234886398295817569366830750002967500592015886098820992935638721533602589201496651823718943035105794140198437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_be5840f512cdc4ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P06AtanH1 = N3.frac (821092237189313408035326000745707984989752842018148465793895262816531519407031211438479659607306249) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_109b88985dab9ca9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3099619514077706302281 : Int) * (821092237189313408035326000745707984989752842018148465793895262816531519407031211438479659607306249 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-848357840416572131130585403590204786186727271750460423917753447156398837762326329824259516201241383879686103713644751323 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P06AtanDown ^ 2)) * q11EdgeS001G000082P06AtanH1) = N3.frac (-848357840416572131130585403590204786186727271750460423917753447156398837762326329824259516201241383879686103713644751323) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-848357840416572131130585403590204786186727271750460423917753447156398837762326329824259516201241383879686103713644751323 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993317845223043234886398295817569366830750002967500592015886098820992935638721533602589201496651823718943035105794140198437 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G000082P06AtanDown ^ 2)) * q11EdgeS001G000082P06AtanH1)) = N3.frac (993317845223043234886398295817569366830750002967500592015886098820992935638721533602589201496651823718943035105794140198437) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993317845223043234886398295817569366830750002967500592015886098820992935638721533602589201496651823718943035105794140198437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993317845223043234886398295817569366830750002967500592015886098820992935638721533602589201496651823718943035105794140198437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G000082P06AtanDown ^ 2)) * q11EdgeS001G000082P06AtanH1)) = q11EdgeS001G000082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P06AtanDown ^ 2) 0 5 q11EdgeS001G000082P06AtanH1 q11EdgeS001G000082P06AtanH0 q11EdgeS001G000082P06AtanH1_exact hBridge33
theorem q11EdgeS001G000082P06AtanP0_exact : (q11EdgeS001G000082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G000082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G000082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G000082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a82522d84e25bfa5 : q11EdgeS001G000082P06AtanP1 = N3.frac (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G000082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P06AtanP1_exact : (q11EdgeS001G000082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G000082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G000082P06AtanP1 = N3.frac (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a82522d84e25bfa5
  have hBridge2 : q11EdgeS001G000082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G000082P06AtanDown = N3.frac (55674226659) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55674226659 : Int) * (55674226659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3099619514077706302281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanDown) = N3.frac (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P06AtanDown ^ 2) = (q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanDown) := pow_two q11EdgeS001G000082P06AtanDown
  have hBridge10 : (q11EdgeS001G000082P06AtanDown ^ 2) = N3.frac (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3099619514077706302281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3099619514077706302281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P06AtanP0 * (q11EdgeS001G000082P06AtanDown ^ 2)) = N3.frac (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3099619514077706302281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3099619514077706302281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P06AtanP0 * (q11EdgeS001G000082P06AtanDown ^ 2)) = q11EdgeS001G000082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P06AtanDown ^ 2) 0 q11EdgeS001G000082P06AtanP0 q11EdgeS001G000082P06AtanP1 q11EdgeS001G000082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_177cf56e8917e189 : q11EdgeS001G000082P06AtanP2 = N3.frac (9607641132051316137827978892282186145802961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G000082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P06AtanP2_exact : (q11EdgeS001G000082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G000082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G000082P06AtanP2 = N3.frac (9607641132051316137827978892282186145802961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_177cf56e8917e189
  have hBridge2 : q11EdgeS001G000082P06AtanP1 = N3.frac (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a82522d84e25bfa5
  have hBridge3 : q11EdgeS001G000082P06AtanDown = N3.frac (55674226659) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55674226659 : Int) * (55674226659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3099619514077706302281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanDown) = N3.frac (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P06AtanDown ^ 2) = (q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanDown) := pow_two q11EdgeS001G000082P06AtanDown
  have hBridge10 : (q11EdgeS001G000082P06AtanDown ^ 2) = N3.frac (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3099619514077706302281 : Int) * (3099619514077706302281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (9607641132051316137827978892282186145802961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P06AtanP1 * (q11EdgeS001G000082P06AtanDown ^ 2)) = N3.frac (9607641132051316137827978892282186145802961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9607641132051316137827978892282186145802961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (9607641132051316137827978892282186145802961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P06AtanP1 * (q11EdgeS001G000082P06AtanDown ^ 2)) = q11EdgeS001G000082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P06AtanDown ^ 2) 1 q11EdgeS001G000082P06AtanP1 q11EdgeS001G000082P06AtanP2 q11EdgeS001G000082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6cb324e71f548fd1 : q11EdgeS001G000082P06AtanP3 = N3.frac (29780031937161884616209265559107922558694274209178229226930854041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G000082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P06AtanP3_exact : (q11EdgeS001G000082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G000082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G000082P06AtanP3 = N3.frac (29780031937161884616209265559107922558694274209178229226930854041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6cb324e71f548fd1
  have hBridge2 : q11EdgeS001G000082P06AtanP2 = N3.frac (9607641132051316137827978892282186145802961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_177cf56e8917e189
  have hBridge3 : q11EdgeS001G000082P06AtanDown = N3.frac (55674226659) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55674226659 : Int) * (55674226659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3099619514077706302281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanDown) = N3.frac (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P06AtanDown ^ 2) = (q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanDown) := pow_two q11EdgeS001G000082P06AtanDown
  have hBridge10 : (q11EdgeS001G000082P06AtanDown ^ 2) = N3.frac (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9607641132051316137827978892282186145802961 : Int) * (3099619514077706302281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (29780031937161884616209265559107922558694274209178229226930854041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P06AtanP2 * (q11EdgeS001G000082P06AtanDown ^ 2)) = N3.frac (29780031937161884616209265559107922558694274209178229226930854041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29780031937161884616209265559107922558694274209178229226930854041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (29780031937161884616209265559107922558694274209178229226930854041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P06AtanP2 * (q11EdgeS001G000082P06AtanDown ^ 2)) = q11EdgeS001G000082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P06AtanDown ^ 2) 2 q11EdgeS001G000082P06AtanP2 q11EdgeS001G000082P06AtanP3 q11EdgeS001G000082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7adae031f01941bd : q11EdgeS001G000082P06AtanP4 = N3.frac (92306768122284295497065575637837838056818625401883593452122315219081553963995436367521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G000082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P06AtanP4_exact : (q11EdgeS001G000082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G000082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G000082P06AtanP4 = N3.frac (92306768122284295497065575637837838056818625401883593452122315219081553963995436367521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7adae031f01941bd
  have hBridge2 : q11EdgeS001G000082P06AtanP3 = N3.frac (29780031937161884616209265559107922558694274209178229226930854041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6cb324e71f548fd1
  have hBridge3 : q11EdgeS001G000082P06AtanDown = N3.frac (55674226659) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55674226659 : Int) * (55674226659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3099619514077706302281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanDown) = N3.frac (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P06AtanDown ^ 2) = (q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanDown) := pow_two q11EdgeS001G000082P06AtanDown
  have hBridge10 : (q11EdgeS001G000082P06AtanDown ^ 2) = N3.frac (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29780031937161884616209265559107922558694274209178229226930854041 : Int) * (3099619514077706302281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (92306768122284295497065575637837838056818625401883593452122315219081553963995436367521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P06AtanP3 * (q11EdgeS001G000082P06AtanDown ^ 2)) = N3.frac (92306768122284295497065575637837838056818625401883593452122315219081553963995436367521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92306768122284295497065575637837838056818625401883593452122315219081553963995436367521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (92306768122284295497065575637837838056818625401883593452122315219081553963995436367521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P06AtanP3 * (q11EdgeS001G000082P06AtanDown ^ 2)) = q11EdgeS001G000082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P06AtanDown ^ 2) 3 q11EdgeS001G000082P06AtanP3 q11EdgeS001G000082P06AtanP4 q11EdgeS001G000082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6019ec5f98ef4bf2 : q11EdgeS001G000082P06AtanP5 = N3.frac (286115859753278358204739186222799264377479948479637152379310624587489498751643825943230810573673087436615401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G000082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P06AtanP5_exact : (q11EdgeS001G000082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G000082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G000082P06AtanP5 = N3.frac (286115859753278358204739186222799264377479948479637152379310624587489498751643825943230810573673087436615401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6019ec5f98ef4bf2
  have hBridge2 : q11EdgeS001G000082P06AtanP4 = N3.frac (92306768122284295497065575637837838056818625401883593452122315219081553963995436367521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7adae031f01941bd
  have hBridge3 : q11EdgeS001G000082P06AtanDown = N3.frac (55674226659) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55674226659 : Int) * (55674226659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3099619514077706302281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanDown) = N3.frac (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P06AtanDown ^ 2) = (q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanDown) := pow_two q11EdgeS001G000082P06AtanDown
  have hBridge10 : (q11EdgeS001G000082P06AtanDown ^ 2) = N3.frac (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92306768122284295497065575637837838056818625401883593452122315219081553963995436367521 : Int) * (3099619514077706302281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (286115859753278358204739186222799264377479948479637152379310624587489498751643825943230810573673087436615401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P06AtanP4 * (q11EdgeS001G000082P06AtanDown ^ 2)) = N3.frac (286115859753278358204739186222799264377479948479637152379310624587489498751643825943230810573673087436615401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (286115859753278358204739186222799264377479948479637152379310624587489498751643825943230810573673087436615401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (286115859753278358204739186222799264377479948479637152379310624587489498751643825943230810573673087436615401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P06AtanP4 * (q11EdgeS001G000082P06AtanDown ^ 2)) = q11EdgeS001G000082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P06AtanDown ^ 2) 4 q11EdgeS001G000082P06AtanP4 q11EdgeS001G000082P06AtanP5 q11EdgeS001G000082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_96b2d3e206b13180 : q11EdgeS001G000082P06AtanP6 = N3.frac (886850302178381830050668039080061411260676700702898841319877732774895420365264212392166083944586679787351827005359293777646029681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G000082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P06AtanP6_exact : (q11EdgeS001G000082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G000082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G000082P06AtanP6 = N3.frac (886850302178381830050668039080061411260676700702898841319877732774895420365264212392166083944586679787351827005359293777646029681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_96b2d3e206b13180
  have hBridge2 : q11EdgeS001G000082P06AtanP5 = N3.frac (286115859753278358204739186222799264377479948479637152379310624587489498751643825943230810573673087436615401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6019ec5f98ef4bf2
  have hBridge3 : q11EdgeS001G000082P06AtanDown = N3.frac (55674226659) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55674226659 : Int) * (55674226659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3099619514077706302281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanDown) = N3.frac (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P06AtanDown ^ 2) = (q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanDown) := pow_two q11EdgeS001G000082P06AtanDown
  have hBridge10 : (q11EdgeS001G000082P06AtanDown ^ 2) = N3.frac (3099619514077706302281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (286115859753278358204739186222799264377479948479637152379310624587489498751643825943230810573673087436615401 : Int) * (3099619514077706302281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (886850302178381830050668039080061411260676700702898841319877732774895420365264212392166083944586679787351827005359293777646029681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P06AtanP5 * (q11EdgeS001G000082P06AtanDown ^ 2)) = N3.frac (886850302178381830050668039080061411260676700702898841319877732774895420365264212392166083944586679787351827005359293777646029681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (886850302178381830050668039080061411260676700702898841319877732774895420365264212392166083944586679787351827005359293777646029681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (886850302178381830050668039080061411260676700702898841319877732774895420365264212392166083944586679787351827005359293777646029681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P06AtanP5 * (q11EdgeS001G000082P06AtanDown ^ 2)) = q11EdgeS001G000082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P06AtanDown ^ 2) 5 q11EdgeS001G000082P06AtanP5 q11EdgeS001G000082P06AtanP6 q11EdgeS001G000082P06AtanP5_exact hBridge19
def q11EdgeS001G000082P06AtanSeries : QI := ⟨((869131391937471733839019756102538851901417926418046652761864676576853992301032672145486455111026622004262353307268511186729426935021239754927537229892848826189 : Rat) / (5005 * 2 ^ 520)), ((869131391953096123351873944003644767224377317603333207253976625050094999577295322539231089036068089029874918820494942023017311399693464595004096125056139806899 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G000082P06AtanShifted : QI := ⟨((869131391937471733839019756102538851901417926418046652761864676576853992301032672145486455111026622004262353307268511186729426935021239754927537229892848826189 : Rat) / (5005 * 2 ^ 520)), ((869131391953096123351873944003644767224377317603333207253976625050094999577295322539231089036068089029874918820494942023017311399693464595004096125056139806899 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G000082P06AtanPositive : QI := ⟨((498119811577360524449383396621901358750052925882519275577018743693626842614212288958240373613206986307474903796706292014727802903285130893666915009682922741444688228883843673 : Rat) / (95462799072265625 * 2 ^ 520)), ((498119811577658536030780452603031771221474557217468625688468858090032713361040575595104153501499387399580694755435137247795149563154479974253654507249331766377832465047795111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G000082P06AtanValue : QI := ⟨((835741054171 : Rat) / 549755813888), ((208935263543 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_a13449132779d8bc : q11EdgeS001G000082P06AtanSeries.lo = N3.frac (869131391937471733839019756102538851901417926418046652761864676576853992301032672145486455111026622004262353307268511186729426935021239754927537229892848826189) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b52a8e70ae82cbe : q11EdgeS001G000082P06AtanSeries.hi = N3.frac (869131391953096123351873944003644767224377317603333207253976625050094999577295322539231089036068089029874918820494942023017311399693464595004096125056139806899) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P06AtanSeries_exact : atser q11EdgeS001G000082P06AtanRatio = q11EdgeS001G000082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G000082P06AtanRatio q11EdgeS001G000082P06AtanDown q11EdgeS001G000082P06AtanUp q11EdgeS001G000082P06AtanH0 q11EdgeS001G000082P06AtanP6 q11EdgeS001G000082P06AtanSeries
    q11EdgeS001G000082P06AtanDown_exact q11EdgeS001G000082P06AtanUp_exact q11EdgeS001G000082P06AtanH0_exact q11EdgeS001G000082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P06AtanDown = N3.frac (55674226659) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G000082P06AtanUp = N3.frac (13918556665) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G000082P06AtanH0 = N3.frac (993317845223043234886398295817569366830750002967500592015886098820992935638721533602589201496651823718943035105794140198437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_be5840f512cdc4ff
  have hBridge7 : q11EdgeS001G000082P06AtanP6 = N3.frac (886850302178381830050668039080061411260676700702898841319877732774895420365264212392166083944586679787351827005359293777646029681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_96b2d3e206b13180
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (55674226659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55674226659 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G000082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (55674226659 : Int) * (993317845223043234886398295817569366830750002967500592015886098820992935638721533602589201496651823718943035105794140198437 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (55302202859377189468821914837498688643390292156177550570609128394487233366187981598774636033390415663334146848389377005601804775531983 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanH0) = N3.frac (55302202859377189468821914837498688643390292156177550570609128394487233366187981598774636033390415663334146848389377005601804775531983) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (55674226659 : Int) * (886850302178381830050668039080061411260676700702898841319877732774895420365264212392166083944586679787351827005359293777646029681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (49374704736081871456088109862110408858166329568653494709991347616676560658436804331142571153503339606553279538074130529508833403931435465779 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanP6) = N3.frac (49374704736081871456088109862110408858166329568653494709991347616676560658436804331142571153503339606553279538074130529508833403931435465779) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (49374704736081871456088109862110408858166329568653494709991347616676560658436804331142571153503339606553279538074130529508833403931435465779 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (49374704736081871456088109862110408858166329568653494709991347616676560658436804331142571153503339606553279538074130529508833403931435465779 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanP6) / (13 : Rat)) = N3.frac (49374704736081871456088109862110408858166329568653494709991347616676560658436804331142571153503339606553279538074130529508833403931435465779) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((55302202859377189468821914837498688643390292156177550570609128394487233366187981598774636033390415663334146848389377005601804775531983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (49374704736081871456088109862110408858166329568653494709991347616676560658436804331142571153503339606553279538074130529508833403931435465779 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (869131391937471733839019756102538851901417926418046652761864676576853992301032672145486455111026622004262353307268511186729426935021239754927537229892848826189 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanH0) - ((q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanP6) / (13 : Rat))) = N3.frac (869131391937471733839019756102538851901417926418046652761864676576853992301032672145486455111026622004262353307268511186729426935021239754927537229892848826189) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((55302202859377189468821914837498688643390292156177550570609128394487233366187981598774636033390415663334146848389377005601804775531983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (49374704736081871456088109862110408858166329568653494709991347616676560658436804331142571153503339606553279538074130529508833403931435465779 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (869131391937471771857542402885579873089262520243061473549938444440044918994370336986438162107365956984042141504840008232754671252101747476729258257098157476019 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanH0) + ((q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanP6) / (13 : Rat))) = N3.frac (869131391937471771857542402885579873089262520243061473549938444440044918994370336986438162107365956984042141504840008232754671252101747476729258257098157476019) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13918556665 : Int) * 1099511627776 - (55674226659 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G000082P06AtanUp - q11EdgeS001G000082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((869131391937471771857542402885579873089262520243061473549938444440044918994370336986438162107365956984042141504840008232754671252101747476729258257098157476019 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (869131391953096123351873944003644767224377317603333207253976625050094999577295322539231089036068089029874918820494942023017311399693464595004096125056139806899 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanH0) + ((q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G000082P06AtanUp - q11EdgeS001G000082P06AtanDown)) = N3.frac (869131391953096123351873944003644767224377317603333207253976625050094999577295322539231089036068089029874918820494942023017311399693464595004096125056139806899) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G000082P06AtanSeries.lo = N3.frac (869131391937471733839019756102538851901417926418046652761864676576853992301032672145486455111026622004262353307268511186729426935021239754927537229892848826189) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a13449132779d8bc
  have hBridge52 : q11EdgeS001G000082P06AtanSeries.hi = N3.frac (869131391953096123351873944003644767224377317603333207253976625050094999577295322539231089036068089029874918820494942023017311399693464595004096125056139806899) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b52a8e70ae82cbe
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (869131391937471733839019756102538851901417926418046652761864676576853992301032672145486455111026622004262353307268511186729426935021239754927537229892848826189 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (869131391937471733839019756102538851901417926418046652761864676576853992301032672145486455111026622004262353307268511186729426935021239754927537229892848826189 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanH0) - ((q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanP6) / (13 : Rat))) = q11EdgeS001G000082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (869131391953096123351873944003644767224377317603333207253976625050094999577295322539231089036068089029874918820494942023017311399693464595004096125056139806899 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (869131391953096123351873944003644767224377317603333207253976625050094999577295322539231089036068089029874918820494942023017311399693464595004096125056139806899 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanH0) + ((q11EdgeS001G000082P06AtanDown * q11EdgeS001G000082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G000082P06AtanUp - q11EdgeS001G000082P06AtanDown)) = q11EdgeS001G000082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0b425e0ed9ba1564 : q11EdgeS001G000082P06AtanShifted.lo = N3.frac (869131391937471733839019756102538851901417926418046652761864676576853992301032672145486455111026622004262353307268511186729426935021239754927537229892848826189) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7aabcaf82a974b38 : q11EdgeS001G000082P06AtanShifted.hi = N3.frac (869131391953096123351873944003644767224377317603333207253976625050094999577295322539231089036068089029874918820494942023017311399693464595004096125056139806899) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P06AtanShifted_exact : atanS q11EdgeS001G000082P06AtanReduced = q11EdgeS001G000082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G000082P06AtanReduced q11EdgeS001G000082P06AtanRatio q11EdgeS001G000082P06AtanIndex q11EdgeS001G000082P06AtanSeries q11EdgeS001G000082P06AtanShifted
    q11EdgeS001G000082P06AtanIndex_exact q11EdgeS001G000082P06AtanRatio_exact q11EdgeS001G000082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P06AtanSeries.lo = N3.frac (869131391937471733839019756102538851901417926418046652761864676576853992301032672145486455111026622004262353307268511186729426935021239754927537229892848826189) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a13449132779d8bc
  have hBridge5 : q11EdgeS001G000082P06AtanSeries.hi = N3.frac (869131391953096123351873944003644767224377317603333207253976625050094999577295322539231089036068089029874918820494942023017311399693464595004096125056139806899) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b52a8e70ae82cbe
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (869131391937471733839019756102538851901417926418046652761864676576853992301032672145486455111026622004262353307268511186729426935021239754927537229892848826189 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (869131391937471733839019756102538851901417926418046652761864676576853992301032672145486455111026622004262353307268511186729426935021239754927537229892848826189 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G000082P06AtanSeries.lo) = N3.frac (869131391937471733839019756102538851901417926418046652761864676576853992301032672145486455111026622004262353307268511186729426935021239754927537229892848826189) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (869131391953096123351873944003644767224377317603333207253976625050094999577295322539231089036068089029874918820494942023017311399693464595004096125056139806899 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (869131391953096123351873944003644767224377317603333207253976625050094999577295322539231089036068089029874918820494942023017311399693464595004096125056139806899 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G000082P06AtanSeries.hi) = N3.frac (869131391953096123351873944003644767224377317603333207253976625050094999577295322539231089036068089029874918820494942023017311399693464595004096125056139806899) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G000082P06AtanShifted.lo = N3.frac (869131391937471733839019756102538851901417926418046652761864676576853992301032672145486455111026622004262353307268511186729426935021239754927537229892848826189) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b425e0ed9ba1564
  have hBridge17 : q11EdgeS001G000082P06AtanShifted.hi = N3.frac (869131391953096123351873944003644767224377317603333207253976625050094999577295322539231089036068089029874918820494942023017311399693464595004096125056139806899) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7aabcaf82a974b38
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (869131391937471733839019756102538851901417926418046652761864676576853992301032672145486455111026622004262353307268511186729426935021239754927537229892848826189 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (869131391937471733839019756102538851901417926418046652761864676576853992301032672145486455111026622004262353307268511186729426935021239754927537229892848826189 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G000082P06AtanSeries.lo) = q11EdgeS001G000082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (869131391953096123351873944003644767224377317603333207253976625050094999577295322539231089036068089029874918820494942023017311399693464595004096125056139806899 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (869131391953096123351873944003644767224377317603333207253976625050094999577295322539231089036068089029874918820494942023017311399693464595004096125056139806899 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G000082P06AtanSeries.hi) = q11EdgeS001G000082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G000082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2883fa06f74ef6d7 : q11EdgeS001G000082P06AtanPositive.lo = N3.frac (498119811577360524449383396621901358750052925882519275577018743693626842614212288958240373613206986307474903796706292014727802903285130893666915009682922741444688228883843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_86108d2ebc2cf591 : q11EdgeS001G000082P06AtanPositive.hi = N3.frac (498119811577658536030780452603031771221474557217468625688468858090032713361040575595104153501499387399580694755435137247795149563154479974253654507249331766377832465047795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P06AtanPositive_exact : atanP q11EdgeS001G000082P06AtanMagnitude = q11EdgeS001G000082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G000082P06AtanMagnitude q11EdgeS001G000082P06AtanReduced q11EdgeS001G000082P06AtanShifted q11EdgeS001G000082P06AtanPositive
    q11EdgeS001G000082P06AtanReduced_exact q11EdgeS001G000082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P06AtanMagnitude = N3.frac (585537265953523492147) (29648921975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29648921975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29648921974999999999 rfl
  have hInt7 : (1 : Int) * 29648921975000000000 < (585537265953523492147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 555888343978523492146 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G000082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G000082P06AtanShifted.lo = N3.frac (869131391937471733839019756102538851901417926418046652761864676576853992301032672145486455111026622004262353307268511186729426935021239754927537229892848826189) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b425e0ed9ba1564
  have hBridge24 : q11EdgeS001G000082P06AtanShifted.hi = N3.frac (869131391953096123351873944003644767224377317603333207253976625050094999577295322539231089036068089029874918820494942023017311399693464595004096125056139806899) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7aabcaf82a974b38
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (869131391953096123351873944003644767224377317603333207253976625050094999577295322539231089036068089029874918820494942023017311399693464595004096125056139806899 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (498119811577360524449383396621901358750052925882519275577018743693626842614212288958240373613206986307474903796706292014727802903285130893666915009682922741444688228883843673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G000082P06AtanShifted.hi) = N3.frac (498119811577360524449383396621901358750052925882519275577018743693626842614212288958240373613206986307474903796706292014727802903285130893666915009682922741444688228883843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (869131391937471733839019756102538851901417926418046652761864676576853992301032672145486455111026622004262353307268511186729426935021239754927537229892848826189 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (498119811577658536030780452603031771221474557217468625688468858090032713361040575595104153501499387399580694755435137247795149563154479974253654507249331766377832465047795111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G000082P06AtanShifted.lo) = N3.frac (498119811577658536030780452603031771221474557217468625688468858090032713361040575595104153501499387399580694755435137247795149563154479974253654507249331766377832465047795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G000082P06AtanPositive.lo = N3.frac (498119811577360524449383396621901358750052925882519275577018743693626842614212288958240373613206986307474903796706292014727802903285130893666915009682922741444688228883843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2883fa06f74ef6d7
  have hBridge46 : q11EdgeS001G000082P06AtanPositive.hi = N3.frac (498119811577658536030780452603031771221474557217468625688468858090032713361040575595104153501499387399580694755435137247795149563154479974253654507249331766377832465047795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86108d2ebc2cf591
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (498119811577360524449383396621901358750052925882519275577018743693626842614212288958240373613206986307474903796706292014727802903285130893666915009682922741444688228883843673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (498119811577360524449383396621901358750052925882519275577018743693626842614212288958240373613206986307474903796706292014727802903285130893666915009682922741444688228883843673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G000082P06AtanShifted.hi) = q11EdgeS001G000082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (498119811577658536030780452603031771221474557217468625688468858090032713361040575595104153501499387399580694755435137247795149563154479974253654507249331766377832465047795111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (498119811577658536030780452603031771221474557217468625688468858090032713361040575595104153501499387399580694755435137247795149563154479974253654507249331766377832465047795111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G000082P06AtanShifted.lo) = q11EdgeS001G000082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G000082P06AtanValue_exact : atanI q11EdgeS001G000082P06AtanArgument = q11EdgeS001G000082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G000082P06AtanArgument q11EdgeS001G000082P06AtanMagnitude q11EdgeS001G000082P06AtanPositive q11EdgeS001G000082P06AtanValue
    q11EdgeS001G000082P06AtanMagnitude_exact q11EdgeS001G000082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P06AtanArgument = N3.frac (585537265953523492147) (29648921975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29648921975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29648921974999999999 rfl
  have hInt7 : (0 : Int) * 29648921975000000000 ≤ (585537265953523492147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 585537265953523492147 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G000082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G000082P06AtanPositive.lo = N3.frac (498119811577360524449383396621901358750052925882519275577018743693626842614212288958240373613206986307474903796706292014727802903285130893666915009682922741444688228883843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2883fa06f74ef6d7
  have hBridge10 : q11EdgeS001G000082P06AtanPositive.hi = N3.frac (498119811577658536030780452603031771221474557217468625688468858090032713361040575595104153501499387399580694755435137247795149563154479974253654507249331766377832465047795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86108d2ebc2cf591
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1671482108342 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (498119811577360524449383396621901358750052925882519275577018743693626842614212288958240373613206986307474903796706292014727802903285130893666915009682922741444688228883843673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 112341376641983476895681865280257814295634090815292438687971573283975981990811049143651081430819392698761535184513797941926680440454585452659581925620873208901416527748661248 rfl
  have hInt13 : (498119811577360524449383396621901358750052925882519275577018743693626842614212288958240373613206986307474903796706292014727802903285130893666915009682922741444688228883843673 : Int) * 1099511627776 < ((1671482108342 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 215325023208420324292638423372184860841251777993618346739305892662447011029296873800164254811003613432042221896654965166095966939788542391978603686075664391098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G000082P06AtanPositive.lo) = N3.frac (1671482108342) 1099511627776 := root129_rdn_cert (1671482108342 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1671482108344 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (498119811577658536030780452603031771221474557217468625688468858090032713361040575595104153501499387399580694755435137247795149563154479974253654507249331766377832465047795111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 112342175749556617694258133618904089066276041560223949074324776145383218229906358752385115021714707195894036118001462260128656145706403737736173977182724287319828135344603135 rfl
  have hInt17 : (498119811577658536030780452603031771221474557217468625688468858090032713361040575595104153501499387399580694755435137247795149563154479974253654507249331766377832465047795111 : Int) * 1099511627776 ≤ (1671482108344 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 215324224100847183494062155033538586070609827248686836352952689801039774790201564191430221220108298934909720963167300847893991234536724106902011634513813312680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G000082P06AtanPositive.hi) = N3.frac (1671482108344) 1099511627776 := root129_rup_cert (1671482108344 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G000082P06AtanValue.lo = N3.frac (835741054171) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G000082P06AtanValue.hi = N3.frac (208935263543) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1671482108342 : Int) * 549755813888 = (835741054171 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G000082P06AtanPositive.lo) = q11EdgeS001G000082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1671482108344 : Int) * 137438953472 = (208935263543 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G000082P06AtanPositive.hi) = q11EdgeS001G000082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G000082P06 : EV := ⟨⟨((-899117667493 : Rat) / 1099511627776), ((-899117667491 : Rat) / 1099511627776)⟩, ⟨((748896165429 : Rat) / 2199023255552), ((748896165431 : Rat) / 2199023255552)⟩, ⟨((835741054171 : Rat) / 549755813888), ((208935263543 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G000082P06AtU_exact : edge q11EdgeS001G000082P06U q11EdgeS001G000082Y = q11EdgeS001G000082P06 := by
  refine q11Edge082_exact q11EdgeS001G000082P06U q11EdgeS001G000082Y q11EdgeS001G000082P06LogArgument q11EdgeS001G000082P06AtanArgument q11EdgeS001G000082P06LogValue q11EdgeS001G000082P06AtanValue q11EdgeS001G000082P06
    q11EdgeS001G000082P06LogArgument_exact q11EdgeS001G000082P06AtanArgument_exact q11EdgeS001G000082P06LogValue_exact q11EdgeS001G000082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P06U = N3.frac (1756611797860570476441) (1251206922395609045000) := rfl
  have hBridge5 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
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
  have hInt17 : 0 < (1251206922395609045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251206922395609044999 rfl
  have hInt18 : (0 : Int) * 1251206922395609045000 ≤ (1756611797860570476441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1756611797860570476441 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G000082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250241384479121809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250241384479121808 rfl
  have hInt22 : (0 : Int) * 250241384479121809 ≤ (17789353185000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17789353185000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G000082P06LogValue.lo = N3.frac (748896165429) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G000082P06LogValue.hi = N3.frac (748896165431) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (748896165429 : Int) * (2199023255552 : Int) = (748896165429 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P06LogValue.lo) = N3.frac (748896165429) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (748896165431 : Int) * (2199023255552 : Int) = (748896165431 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P06LogValue.hi) = N3.frac (748896165431) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G000082P06AtanValue.lo = N3.frac (835741054171) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G000082P06AtanValue.hi = N3.frac (208935263543) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((748896165429 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1450127090123 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1450127090123) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2751433119855590821005717667840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1756611797860570476441 : Int) * (-1450127090123 : Int) * (2751433119855590821005717667840000 : Int) = (-2547310354907280541878151055292243 : Int) * 1251206922395609045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P06LogValue.lo) - (1 : Rat))) = N3.frac (-2547310354907280541878151055292243) (2751433119855590821005717667840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2149557124887180328910716928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (17789353185000000 : Int) * (835741054171 : Int) * (2149557124887180328910716928 : Int) = (232301449747689631009921875 : Int) * 250241384479121809 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G000082Y * q11EdgeS001G000082P06AtanValue.lo) = N3.frac (232301449747689631009921875) (2149557124887180328910716928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2751433119855590821005717667840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2149557124887180328910716928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2751433119855590821005717667840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2547310354907280541878151055292243 : Int) * 2149557124887180328910716928 + (232301449747689631009921875 : Int) * 2751433119855590821005717667840000) * (2751433119855590821005717667840000 : Int) = (-2249964499230237814185451055292243 : Int) * 2751433119855590821005717667840000 * 2149557124887180328910716928 := rfl
  have hBridge57 : ((q11EdgeS001G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P06AtanValue.lo)) = N3.frac (-2249964499230237814185451055292243) (2751433119855590821005717667840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((748896165431 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1450127090121 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1450127090121) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2751433119855590821005717667840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1756611797860570476441 : Int) * (-1450127090121 : Int) * (2751433119855590821005717667840000 : Int) = (-2547310354903767318282429914339361 : Int) * 1251206922395609045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P06LogValue.hi) - (1 : Rat))) = N3.frac (-2547310354903767318282429914339361) (2751433119855590821005717667840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537389281221795082227679232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (17789353185000000 : Int) * (208935263543 : Int) * (537389281221795082227679232 : Int) = (58075362436991897413359375 : Int) * 250241384479121809 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G000082Y * q11EdgeS001G000082P06AtanValue.hi) = N3.frac (58075362436991897413359375) (537389281221795082227679232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2751433119855590821005717667840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537389281221795082227679232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2751433119855590821005717667840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2547310354903767318282429914339361 : Int) * 537389281221795082227679232 + (58075362436991897413359375 : Int) * 2751433119855590821005717667840000) * (2751433119855590821005717667840000 : Int) = (-2249964499226368803526029914339361 : Int) * 2751433119855590821005717667840000 * 537389281221795082227679232 := rfl
  have hBridge77 : ((q11EdgeS001G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P06AtanValue.hi)) = N3.frac (-2249964499226368803526029914339361) (2751433119855590821005717667840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2751433119855590821005717667840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-899117667493 : Int) * 2751433119855590821005717667840000 ≤ (-2249964499230237814185451055292243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 695245903448224583649459208978432 rfl
  have hInt80 : (-2249964499230237814185451055292243 : Int) * 1099511627776 < ((-899117667493 : Int)+1) * 2751433119855590821005717667840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2056187216407366237356258458861567 rfl
  have hBridge81 : (rdn ((q11EdgeS001G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P06AtanValue.lo))) = N3.frac (-899117667493) 1099511627776 := root129_rdn_cert (-899117667493 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2751433119855590821005717667840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-899117667491 : Int)-1) * 2751433119855590821005717667840000 < (-2249964499226368803526029914339361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2197834991615467601654165079588863 rfl
  have hInt84 : (-2249964499226368803526029914339361 : Int) * 1099511627776 ≤ (-899117667491 : Int) * 2751433119855590821005717667840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 553598128240123219351552588251136 rfl
  have hBridge85 : (rup ((q11EdgeS001G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P06AtanValue.hi))) = N3.frac (-899117667491) 1099511627776 := root129_rup_cert (-899117667491 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G000082P06.g.lo = N3.frac (-899117667493) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-899117667493 : Int) * 1099511627776 = (-899117667493 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P06AtanValue.lo))) = q11EdgeS001G000082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G000082P06.g.hi = N3.frac (-899117667491) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-899117667491 : Int) * 1099511627776 = (-899117667491 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P06AtanValue.hi))) = q11EdgeS001G000082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G000082P06.l.lo = N3.frac (748896165429) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (748896165429 : Int) * 2199023255552 = (748896165429 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P06LogValue.lo) = q11EdgeS001G000082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G000082P06.l.hi = N3.frac (748896165431) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (748896165431 : Int) * 2199023255552 = (748896165431 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P06LogValue.hi) = q11EdgeS001G000082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G000082P06.a.lo = N3.frac (835741054171) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (835741054171 : Int) * 549755813888 = (835741054171 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G000082P06AtanValue.lo = q11EdgeS001G000082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G000082P06.a.hi = N3.frac (208935263543) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (208935263543 : Int) * 137438953472 = (208935263543 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G000082P06AtanValue.hi = q11EdgeS001G000082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G000082P06_exact : edge (q11EdgeS001G000082X - pinnedEdge 6) q11EdgeS001G000082Y = q11EdgeS001G000082P06 := by
  rw [q11EdgeS001G000082P06U_exact]
  exact q11EdgeS001G000082P06AtU_exact

end Li2Lean.P0.Q11Data
end
