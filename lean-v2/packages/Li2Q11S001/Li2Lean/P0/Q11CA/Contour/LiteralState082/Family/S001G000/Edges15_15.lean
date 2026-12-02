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
def q11EdgeS001G000082E2U : Rat := ((505404875464961431441 : Rat) / 1251206922395609045000)
def q11EdgeS001G000082E2LogArgument : Rat := ((263345615312269914596333482477663743336481 : Rat) / 1565518762650691635176125496485812025000000)
def q11EdgeS001G000082E2AtanArgument : Rat := ((505404875464961431441 : Rat) / 88946765925000000000)
theorem q11EdgeS001G000082E2U_exact : q11EdgeS001G000082X - 2 = q11EdgeS001G000082E2U := by
  have hBridge1 : q11EdgeS001G000082X = N3.frac (3007818720256179521441) (1251206922395609045000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007818720256179521441 : Int) * 1 - (2 : Int) * 1251206922395609045000) * (1251206922395609045000 : Int) = (505404875464961431441 : Int) * 1251206922395609045000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G000082X - (2 : Rat)) = N3.frac (505404875464961431441) (1251206922395609045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G000082E2U = N3.frac (505404875464961431441) (1251206922395609045000) := rfl
  have hInt9 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (505404875464961431441 : Int) * 1251206922395609045000 = (505404875464961431441 : Int) * 1251206922395609045000 := rfl
  have hBridge12 : (q11EdgeS001G000082X - (2 : Rat)) = q11EdgeS001G000082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G000082E2LogArgument_exact : q11EdgeS001G000082E2U ^ 2 + q11EdgeS001G000082Y ^ 2 = q11EdgeS001G000082E2LogArgument := by
  have hBridge1 : q11EdgeS001G000082E2U = N3.frac (505404875464961431441) (1251206922395609045000) := rfl
  have hInt2 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (505404875464961431441 : Int) * (505404875464961431441 : Int) * (1565518762650691635176125496485812025000000 : Int) = (255434088143753173490708482477663743336481 : Int) * 1251206922395609045000 * 1251206922395609045000 := rfl
  have hBridge6 : (q11EdgeS001G000082E2U * q11EdgeS001G000082E2U) = N3.frac (255434088143753173490708482477663743336481) (1565518762650691635176125496485812025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082E2U ^ 2) = (q11EdgeS001G000082E2U * q11EdgeS001G000082E2U) := pow_two q11EdgeS001G000082E2U
  have hBridge8 : (q11EdgeS001G000082E2U ^ 2) = N3.frac (255434088143753173490708482477663743336481) (1565518762650691635176125496485812025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((255434088143753173490708482477663743336481 : Int) * 62620750506027665407045019859432481 + (316461086740669644225000000000000 : Int) * 1565518762650691635176125496485812025000000) * (1565518762650691635176125496485812025000000 : Int) = (263345615312269914596333482477663743336481 : Int) * 1565518762650691635176125496485812025000000 * 62620750506027665407045019859432481 := rfl
  have hBridge21 : ((q11EdgeS001G000082E2U ^ 2) + (q11EdgeS001G000082Y ^ 2)) = N3.frac (263345615312269914596333482477663743336481) (1565518762650691635176125496485812025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G000082E2LogArgument = N3.frac (263345615312269914596333482477663743336481) (1565518762650691635176125496485812025000000) := rfl
  have hInt23 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (263345615312269914596333482477663743336481 : Int) * 1565518762650691635176125496485812025000000 = (263345615312269914596333482477663743336481 : Int) * 1565518762650691635176125496485812025000000 := rfl
  have hBridge26 : ((q11EdgeS001G000082E2U ^ 2) + (q11EdgeS001G000082Y ^ 2)) = q11EdgeS001G000082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G000082E2AtanArgument_exact : q11EdgeS001G000082E2U / q11EdgeS001G000082Y = q11EdgeS001G000082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G000082E2U = N3.frac (505404875464961431441) (1251206922395609045000) := rfl
  have hBridge2 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17789353185000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (505404875464961431441 : Int) * 250241384479121809 * (88946765925000000000 : Int) = (505404875464961431441 : Int) * 1251206922395609045000 * (17789353185000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G000082E2U / q11EdgeS001G000082Y) = N3.frac (505404875464961431441) (88946765925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G000082E2AtanArgument = N3.frac (505404875464961431441) (88946765925000000000) := rfl
  have hInt10 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (505404875464961431441 : Int) * 88946765925000000000 = (505404875464961431441 : Int) * 88946765925000000000 := rfl
  have hBridge13 : (q11EdgeS001G000082E2U / q11EdgeS001G000082Y) = q11EdgeS001G000082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G000082E2LogK : Int := -2
def q11EdgeS001G000082E2LogDown : Rat := ((184955666497 : Rat) / 274877906944)
def q11EdgeS001G000082E2LogUp : Rat := ((739822665989 : Rat) / 1099511627776)
def q11EdgeS001G000082E2LogY : Rat := ((-89922240447 : Rat) / 459833573441)
theorem q11EdgeS001G000082E2LogK_exact : logRed q11EdgeS001G000082E2LogArgument = q11EdgeS001G000082E2LogK := by
  have hBridge1 : q11EdgeS001G000082E2LogArgument = N3.frac (263345615312269914596333482477663743336481) (1565518762650691635176125496485812025000000) := rfl
  have hInt2 : (1565518762650691635176125496485812025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-251501988651355293075407235384234583978079 : Int) * 263345615312269914596333482477663743336481 + (42306708506967138742024839068995902447729 : Int) * 1565518762650691635176125496485812025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G000082E2LogArgument.num = (263345615312269914596333482477663743336481 : Int) ∧ q11EdgeS001G000082E2LogArgument.den = (1565518762650691635176125496485812025000000 : Nat) := N3.canonical hInt2 (-251501988651355293075407235384234583978079) (42306708506967138742024839068995902447729) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 263345615312269914596333482477663743336481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (263345615312269914596333482477663743336481 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 263345615312269914596333482477663743336481 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1565518762650691635176125496485812025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1565518762650691635176125496485812025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1565518762650691635176125496485812025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (195689845331336454397015687060726503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (263345615312269914596333482477663743336481 : Int) * 8 * (195689845331336454397015687060726503125000 : Int) = (263345615312269914596333482477663743336481 : Int) * 1565518762650691635176125496485812025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G000082E2LogArgument / pow2z (-3 : Int)) = N3.frac (263345615312269914596333482477663743336481) (195689845331336454397015687060726503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (195689845331336454397015687060726503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195689845331336454397015687060726503124999 rfl
  have hInt42 : (4 : Int) * 195689845331336454397015687060726503125000 < (263345615312269914596333482477663743336481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7277464611463926200937699190085217509442 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G000082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (137 : Int) - 140 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G000082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G000082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 263345615312269914596333482477663743336481 : Int) - (Nat.log2 1565518762650691635176125496485812025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G000082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G000082E2LogDown_exact : rdn (q11EdgeS001G000082E2LogArgument / pow2z q11EdgeS001G000082E2LogK) = q11EdgeS001G000082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G000082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G000082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G000082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G000082E2LogArgument = N3.frac (263345615312269914596333482477663743336481) (1565518762650691635176125496485812025000000) := rfl
  have hInt11 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (391379690662672908794031374121453006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (263345615312269914596333482477663743336481 : Int) * 4 * (391379690662672908794031374121453006250000 : Int) = (263345615312269914596333482477663743336481 : Int) * 1565518762650691635176125496485812025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G000082E2LogArgument / pow2z q11EdgeS001G000082E2LogK) = N3.frac (263345615312269914596333482477663743336481) (391379690662672908794031374121453006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (391379690662672908794031374121453006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (739822665988 : Int) * 391379690662672908794031374121453006250000 ≤ (263345615312269914596333482477663743336481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48782561264068095698441609339471168696256 rfl
  have hInt19 : (263345615312269914596333482477663743336481 : Int) * 1099511627776 < ((739822665988 : Int)+1) * 391379690662672908794031374121453006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 342597129398604813095589764781981837553743 rfl
  have hBridge20 : (rdn (q11EdgeS001G000082E2LogArgument / pow2z q11EdgeS001G000082E2LogK)) = N3.frac (739822665988) 1099511627776 := root129_rdn_cert (739822665988 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G000082E2LogDown = N3.frac (184955666497) (274877906944) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (739822665988 : Int) * 274877906944 = (184955666497 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G000082E2LogArgument / pow2z q11EdgeS001G000082E2LogK)) = q11EdgeS001G000082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G000082E2LogUp_exact : rup (q11EdgeS001G000082E2LogArgument / pow2z q11EdgeS001G000082E2LogK) = q11EdgeS001G000082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS001G000082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G000082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G000082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G000082E2LogArgument = N3.frac (263345615312269914596333482477663743336481) (1565518762650691635176125496485812025000000) := rfl
  have hInt18 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (391379690662672908794031374121453006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (263345615312269914596333482477663743336481 : Int) * 4 * (391379690662672908794031374121453006250000 : Int) = (263345615312269914596333482477663743336481 : Int) * 1565518762650691635176125496485812025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G000082E2LogArgument / pow2z q11EdgeS001G000082E2LogK) = N3.frac (263345615312269914596333482477663743336481) (391379690662672908794031374121453006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (391379690662672908794031374121453006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((739822665989 : Int)-1) * 391379690662672908794031374121453006250000 < (263345615312269914596333482477663743336481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48782561264068095698441609339471168696255 rfl
  have hInt26 : (263345615312269914596333482477663743336481 : Int) * 1099511627776 ≤ (739822665989 : Int) * 391379690662672908794031374121453006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 342597129398604813095589764781981837553744 rfl
  have hBridge27 : (rup (q11EdgeS001G000082E2LogArgument / pow2z q11EdgeS001G000082E2LogK)) = N3.frac (739822665989) 1099511627776 := root129_rup_cert (739822665989 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G000082E2LogUp = N3.frac (739822665989) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (739822665989 : Int) * 1099511627776 = (739822665989 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G000082E2LogArgument / pow2z q11EdgeS001G000082E2LogK)) = q11EdgeS001G000082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G000082E2LogY_exact : logCoordinate q11EdgeS001G000082E2LogDown = q11EdgeS001G000082E2LogY := by
  have hBridge1 : q11EdgeS001G000082E2LogDown = N3.frac (184955666497) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((184955666497 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-89922240447 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G000082E2LogDown - (1 : Rat)) = N3.frac (-89922240447) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((184955666497 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (459833573441 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G000082E2LogDown + (1 : Rat)) = N3.frac (459833573441) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-89922240447 : Int) * 274877906944 * (459833573441 : Int) = (-89922240447 : Int) * 274877906944 * (459833573441 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G000082E2LogDown - (1 : Rat)) / (q11EdgeS001G000082E2LogDown + (1 : Rat))) = N3.frac (-89922240447) (459833573441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G000082E2LogDown = ((q11EdgeS001G000082E2LogDown - (1 : Rat)) / (q11EdgeS001G000082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G000082E2LogDown = N3.frac (-89922240447) (459833573441) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G000082E2LogY = N3.frac (-89922240447) (459833573441) := rfl
  have hInt23 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-89922240447 : Int) * 459833573441 = (-89922240447 : Int) * 459833573441 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G000082E2LogDown = q11EdgeS001G000082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G000082E2LogH0 : Rat := ((164853223967286437345446414885723910602199939510950544351648391658472227118496475065412065610211176945296041211412606732 : Rat) / 162729952692890963856107598457462410833051208330439780677652279615038834171938818284339039211395655015428447167339664385)
def q11EdgeS001G000082E2LogH1 : Rat := ((787757417235545715816260790715078221563661467059391763418319205846599391727565422809003369279649 : Rat) / 2308805770328961553691484766753848989467570511337653238935024777493946381160336313445467562330755)
def q11EdgeS001G000082E2LogH2 : Rat := ((748432387280639564481733190628191117275896535058034643480208280562267232 : Rat) / 3639693312545405900048311652742389280303594619184340240186675234278486785)
def q11EdgeS001G000082E2LogH3 : Rat := ((506893424006012131158053736599970346493105118775 : Rat) / 3442654444033266990632918783198288485151740734797)
def q11EdgeS001G000082E2LogH4 : Rat := ((2398690151841787691223572 : Rat) / 20933244611088434517467619)
def q11EdgeS001G000082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G000082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G000082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G000082E2LogP1 : Rat := ((8086009327008082759809 : Rat) / 211446915263519540580481)
def q11EdgeS001G000082E2LogP2 : Rat := ((65383546836461707471407014808092129985716481 : Rat) / 44709797974458012865362581599977772534438191361)
def q11EdgeS001G000082E2LogP3 : Rat := ((528691969552499189796682329336377481775771357059836039916695712129 : Rat) / 9453748863754301039086523773356855273515830179699585039445909699424641)
def q11EdgeS001G000082E2LogP4 : Rat := ((4275008196915781755058756540836827724844760289356631350531962462447569414993078915023361 : Rat) / 1998966034916849830035917546973029428110450659166799341069285521639780416589035769216855032321)
def q11EdgeS001G000082E2LogP5 : Rat := ((34567756153297017769338711260756449767988713105178372068933105873312642675075337633163181169155563148586898049 : Rat) / 422675201799716789236643112876525742423509632027116313448447479519581387459581346193088413536092610429684278356726401)
def q11EdgeS001G000082E2LogP6 : Rat := ((279515198669300730354280735454702151667250018150321675093121548366219329743339763803337264631851084879703780710498262697694437712641 : Rat) / 89373367578935737950816855419556689935801706412199223729943484239104364733775912418992307679759672963524618558205244963132971682166437978881)
theorem q11EdgeS001G000082E2LogH6_exact : hsum (q11EdgeS001G000082E2LogY ^ 2) 6 0 = q11EdgeS001G000082E2LogH6 := by
  have hBridge1 : q11EdgeS001G000082E2LogY = N3.frac (-89922240447) (459833573441) := rfl
  have hInt2 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89922240447 : Int) * (-89922240447 : Int) * (211446915263519540580481 : Int) = (8086009327008082759809 : Int) * 459833573441 * 459833573441 := rfl
  have hBridge6 : (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogY) = N3.frac (8086009327008082759809) (211446915263519540580481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082E2LogY ^ 2) = (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogY) := pow_two q11EdgeS001G000082E2LogY
  have hBridge8 : (q11EdgeS001G000082E2LogY ^ 2) = N3.frac (8086009327008082759809) (211446915263519540580481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G000082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G000082E2LogH5_exact : hsum (q11EdgeS001G000082E2LogY ^ 2) 5 1 = q11EdgeS001G000082E2LogH5 := by
  have hBridge1 : q11EdgeS001G000082E2LogY = N3.frac (-89922240447) (459833573441) := rfl
  have hInt2 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89922240447 : Int) * (-89922240447 : Int) * (211446915263519540580481 : Int) = (8086009327008082759809 : Int) * 459833573441 * 459833573441 := rfl
  have hBridge6 : (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogY) = N3.frac (8086009327008082759809) (211446915263519540580481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082E2LogY ^ 2) = (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogY) := pow_two q11EdgeS001G000082E2LogY
  have hBridge8 : (q11EdgeS001G000082E2LogY ^ 2) = N3.frac (8086009327008082759809) (211446915263519540580481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8086009327008082759809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 211446915263519540580481 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G000082E2LogY ^ 2) * q11EdgeS001G000082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G000082E2LogY ^ 2) * q11EdgeS001G000082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G000082E2LogY ^ 2) * q11EdgeS001G000082E2LogH6)) = q11EdgeS001G000082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082E2LogY ^ 2) 5 0 q11EdgeS001G000082E2LogH6 q11EdgeS001G000082E2LogH5 q11EdgeS001G000082E2LogH6_exact hBridge32
theorem q11EdgeS001G000082E2LogH4_exact : hsum (q11EdgeS001G000082E2LogY ^ 2) 4 2 = q11EdgeS001G000082E2LogH4 := by
  have hBridge1 : q11EdgeS001G000082E2LogY = N3.frac (-89922240447) (459833573441) := rfl
  have hInt2 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89922240447 : Int) * (-89922240447 : Int) * (211446915263519540580481 : Int) = (8086009327008082759809 : Int) * 459833573441 * 459833573441 := rfl
  have hBridge6 : (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogY) = N3.frac (8086009327008082759809) (211446915263519540580481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082E2LogY ^ 2) = (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogY) := pow_two q11EdgeS001G000082E2LogY
  have hBridge8 : (q11EdgeS001G000082E2LogY ^ 2) = N3.frac (8086009327008082759809) (211446915263519540580481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082E2LogH4 = N3.frac (2398690151841787691223572) (20933244611088434517467619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2325916067898714946385291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8086009327008082759809 : Int) * (1 : Int) * (2325916067898714946385291 : Int) = (8086009327008082759809 : Int) * 211446915263519540580481 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G000082E2LogY ^ 2) * q11EdgeS001G000082E2LogH5) = N3.frac (8086009327008082759809) (2325916067898714946385291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2325916067898714946385291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20933244611088434517467619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2325916067898714946385291 + (8086009327008082759809 : Int) * 9) * (20933244611088434517467619 : Int) = (2398690151841787691223572 : Int) * 9 * 2325916067898714946385291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G000082E2LogY ^ 2) * q11EdgeS001G000082E2LogH5)) = N3.frac (2398690151841787691223572) (20933244611088434517467619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20933244611088434517467619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20933244611088434517467619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2398690151841787691223572 : Int) * 20933244611088434517467619 = (2398690151841787691223572 : Int) * 20933244611088434517467619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G000082E2LogY ^ 2) * q11EdgeS001G000082E2LogH5)) = q11EdgeS001G000082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082E2LogY ^ 2) 4 1 q11EdgeS001G000082E2LogH5 q11EdgeS001G000082E2LogH4 q11EdgeS001G000082E2LogH5_exact hBridge32
theorem q11EdgeS001G000082E2LogH3_exact : hsum (q11EdgeS001G000082E2LogY ^ 2) 3 3 = q11EdgeS001G000082E2LogH3 := by
  have hBridge1 : q11EdgeS001G000082E2LogY = N3.frac (-89922240447) (459833573441) := rfl
  have hInt2 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89922240447 : Int) * (-89922240447 : Int) * (211446915263519540580481 : Int) = (8086009327008082759809 : Int) * 459833573441 * 459833573441 := rfl
  have hBridge6 : (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogY) = N3.frac (8086009327008082759809) (211446915263519540580481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082E2LogY ^ 2) = (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogY) := pow_two q11EdgeS001G000082E2LogY
  have hBridge8 : (q11EdgeS001G000082E2LogY ^ 2) = N3.frac (8086009327008082759809) (211446915263519540580481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082E2LogH3 = N3.frac (506893424006012131158053736599970346493105118775) (3442654444033266990632918783198288485151740734797) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082E2LogH4 = N3.frac (2398690151841787691223572) (20933244611088434517467619) := rfl
  have hInt19 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20933244611088434517467619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (491807777719038141518988397599755497878820104971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8086009327008082759809 : Int) * (2398690151841787691223572 : Int) * (491807777719038141518988397599755497878820104971 : Int) = (2155092326710569948437905571459264087755001972 : Int) * 211446915263519540580481 * 20933244611088434517467619 := rfl
  have hBridge23 : ((q11EdgeS001G000082E2LogY ^ 2) * q11EdgeS001G000082E2LogH4) = N3.frac (2155092326710569948437905571459264087755001972) (491807777719038141518988397599755497878820104971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (491807777719038141518988397599755497878820104971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3442654444033266990632918783198288485151740734797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 491807777719038141518988397599755497878820104971 + (2155092326710569948437905571459264087755001972 : Int) * 7) * (3442654444033266990632918783198288485151740734797 : Int) = (506893424006012131158053736599970346493105118775 : Int) * 7 * 491807777719038141518988397599755497878820104971 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G000082E2LogY ^ 2) * q11EdgeS001G000082E2LogH4)) = N3.frac (506893424006012131158053736599970346493105118775) (3442654444033266990632918783198288485151740734797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3442654444033266990632918783198288485151740734797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3442654444033266990632918783198288485151740734797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (506893424006012131158053736599970346493105118775 : Int) * 3442654444033266990632918783198288485151740734797 = (506893424006012131158053736599970346493105118775 : Int) * 3442654444033266990632918783198288485151740734797 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G000082E2LogY ^ 2) * q11EdgeS001G000082E2LogH4)) = q11EdgeS001G000082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082E2LogY ^ 2) 3 2 q11EdgeS001G000082E2LogH4 q11EdgeS001G000082E2LogH3 q11EdgeS001G000082E2LogH4_exact hBridge32
theorem q11EdgeS001G000082E2LogH2_exact : hsum (q11EdgeS001G000082E2LogY ^ 2) 2 4 = q11EdgeS001G000082E2LogH2 := by
  have hBridge1 : q11EdgeS001G000082E2LogY = N3.frac (-89922240447) (459833573441) := rfl
  have hInt2 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89922240447 : Int) * (-89922240447 : Int) * (211446915263519540580481 : Int) = (8086009327008082759809 : Int) * 459833573441 * 459833573441 := rfl
  have hBridge6 : (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogY) = N3.frac (8086009327008082759809) (211446915263519540580481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082E2LogY ^ 2) = (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogY) := pow_two q11EdgeS001G000082E2LogY
  have hBridge8 : (q11EdgeS001G000082E2LogY ^ 2) = N3.frac (8086009327008082759809) (211446915263519540580481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082E2LogH2 = N3.frac (748432387280639564481733190628191117275896535058034643480208280562267232) (3639693312545405900048311652742389280303594619184340240186675234278486785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082E2LogH3 = N3.frac (506893424006012131158053736599970346493105118775) (3442654444033266990632918783198288485151740734797) := rfl
  have hInt19 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3442654444033266990632918783198288485151740734797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (727938662509081180009662330548477856060718923836868048037335046855697357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8086009327008082759809 : Int) * (506893424006012131158053736599970346493105118775 : Int) * (727938662509081180009662330548477856060718923836868048037335046855697357 : Int) = (4098744954311676894414172015942652243035522244233319088574646741313975 : Int) * 211446915263519540580481 * 3442654444033266990632918783198288485151740734797 := rfl
  have hBridge23 : ((q11EdgeS001G000082E2LogY ^ 2) * q11EdgeS001G000082E2LogH3) = N3.frac (4098744954311676894414172015942652243035522244233319088574646741313975) (727938662509081180009662330548477856060718923836868048037335046855697357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (727938662509081180009662330548477856060718923836868048037335046855697357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3639693312545405900048311652742389280303594619184340240186675234278486785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 727938662509081180009662330548477856060718923836868048037335046855697357 + (4098744954311676894414172015942652243035522244233319088574646741313975 : Int) * 5) * (3639693312545405900048311652742389280303594619184340240186675234278486785 : Int) = (748432387280639564481733190628191117275896535058034643480208280562267232 : Int) * 5 * 727938662509081180009662330548477856060718923836868048037335046855697357 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G000082E2LogY ^ 2) * q11EdgeS001G000082E2LogH3)) = N3.frac (748432387280639564481733190628191117275896535058034643480208280562267232) (3639693312545405900048311652742389280303594619184340240186675234278486785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3639693312545405900048311652742389280303594619184340240186675234278486785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3639693312545405900048311652742389280303594619184340240186675234278486785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (748432387280639564481733190628191117275896535058034643480208280562267232 : Int) * 3639693312545405900048311652742389280303594619184340240186675234278486785 = (748432387280639564481733190628191117275896535058034643480208280562267232 : Int) * 3639693312545405900048311652742389280303594619184340240186675234278486785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G000082E2LogY ^ 2) * q11EdgeS001G000082E2LogH3)) = q11EdgeS001G000082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082E2LogY ^ 2) 2 3 q11EdgeS001G000082E2LogH3 q11EdgeS001G000082E2LogH2 q11EdgeS001G000082E2LogH3_exact hBridge32
theorem q11EdgeS001G000082E2LogH1_exact : hsum (q11EdgeS001G000082E2LogY ^ 2) 1 5 = q11EdgeS001G000082E2LogH1 := by
  have hBridge1 : q11EdgeS001G000082E2LogY = N3.frac (-89922240447) (459833573441) := rfl
  have hInt2 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89922240447 : Int) * (-89922240447 : Int) * (211446915263519540580481 : Int) = (8086009327008082759809 : Int) * 459833573441 * 459833573441 := rfl
  have hBridge6 : (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogY) = N3.frac (8086009327008082759809) (211446915263519540580481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082E2LogY ^ 2) = (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogY) := pow_two q11EdgeS001G000082E2LogY
  have hBridge8 : (q11EdgeS001G000082E2LogY ^ 2) = N3.frac (8086009327008082759809) (211446915263519540580481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082E2LogH1 = N3.frac (787757417235545715816260790715078221563661467059391763418319205846599391727565422809003369279649) (2308805770328961553691484766753848989467570511337653238935024777493946381160336313445467562330755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082E2LogH2 = N3.frac (748432387280639564481733190628191117275896535058034643480208280562267232) (3639693312545405900048311652742389280303594619184340240186675234278486785) := rfl
  have hInt19 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3639693312545405900048311652742389280303594619184340240186675234278486785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (769601923442987184563828255584616329822523503779217746311674925831315460386778771148489187443585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8086009327008082759809 : Int) * (748432387280639564481733190628191117275896535058034643480208280562267232 : Int) * (769601923442987184563828255584616329822523503779217746311674925831315460386778771148489187443585 : Int) = (6051831264186177084144178376820630580379321093391339035548093338427977113595550553504727278688 : Int) * 211446915263519540580481 * 3639693312545405900048311652742389280303594619184340240186675234278486785 := rfl
  have hBridge23 : ((q11EdgeS001G000082E2LogY ^ 2) * q11EdgeS001G000082E2LogH2) = N3.frac (6051831264186177084144178376820630580379321093391339035548093338427977113595550553504727278688) (769601923442987184563828255584616329822523503779217746311674925831315460386778771148489187443585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (769601923442987184563828255584616329822523503779217746311674925831315460386778771148489187443585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2308805770328961553691484766753848989467570511337653238935024777493946381160336313445467562330755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 769601923442987184563828255584616329822523503779217746311674925831315460386778771148489187443585 + (6051831264186177084144178376820630580379321093391339035548093338427977113595550553504727278688 : Int) * 3) * (2308805770328961553691484766753848989467570511337653238935024777493946381160336313445467562330755 : Int) = (787757417235545715816260790715078221563661467059391763418319205846599391727565422809003369279649 : Int) * 3 * 769601923442987184563828255584616329822523503779217746311674925831315460386778771148489187443585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G000082E2LogY ^ 2) * q11EdgeS001G000082E2LogH2)) = N3.frac (787757417235545715816260790715078221563661467059391763418319205846599391727565422809003369279649) (2308805770328961553691484766753848989467570511337653238935024777493946381160336313445467562330755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2308805770328961553691484766753848989467570511337653238935024777493946381160336313445467562330755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2308805770328961553691484766753848989467570511337653238935024777493946381160336313445467562330755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (787757417235545715816260790715078221563661467059391763418319205846599391727565422809003369279649 : Int) * 2308805770328961553691484766753848989467570511337653238935024777493946381160336313445467562330755 = (787757417235545715816260790715078221563661467059391763418319205846599391727565422809003369279649 : Int) * 2308805770328961553691484766753848989467570511337653238935024777493946381160336313445467562330755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G000082E2LogY ^ 2) * q11EdgeS001G000082E2LogH2)) = q11EdgeS001G000082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082E2LogY ^ 2) 1 4 q11EdgeS001G000082E2LogH2 q11EdgeS001G000082E2LogH1 q11EdgeS001G000082E2LogH2_exact hBridge32
theorem q11EdgeS001G000082E2LogH0_exact : hsum (q11EdgeS001G000082E2LogY ^ 2) 0 6 = q11EdgeS001G000082E2LogH0 := by
  have hBridge1 : q11EdgeS001G000082E2LogY = N3.frac (-89922240447) (459833573441) := rfl
  have hInt2 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-89922240447 : Int) * (-89922240447 : Int) * (211446915263519540580481 : Int) = (8086009327008082759809 : Int) * 459833573441 * 459833573441 := rfl
  have hBridge6 : (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogY) = N3.frac (8086009327008082759809) (211446915263519540580481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082E2LogY ^ 2) = (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogY) := pow_two q11EdgeS001G000082E2LogY
  have hBridge8 : (q11EdgeS001G000082E2LogY ^ 2) = N3.frac (8086009327008082759809) (211446915263519540580481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082E2LogH0 = N3.frac (164853223967286437345446414885723910602199939510950544351648391658472227118496475065412065610211176945296041211412606732) (162729952692890963856107598457462410833051208330439780677652279615038834171938818284339039211395655015428447167339664385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082E2LogH1 = N3.frac (787757417235545715816260790715078221563661467059391763418319205846599391727565422809003369279649) (2308805770328961553691484766753848989467570511337653238935024777493946381160336313445467562330755) := rfl
  have hInt19 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2308805770328961553691484766753848989467570511337653238935024777493946381160336313445467562330755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (162729952692890963856107598457462410833051208330439780677652279615038834171938818284339039211395655015428447167339664385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8086009327008082759809 : Int) * (787757417235545715816260790715078221563661467059391763418319205846599391727565422809003369279649 : Int) * (162729952692890963856107598457462410833051208330439780677652279615038834171938818284339039211395655015428447167339664385 : Int) = (2123271274395473489338816428261499769148731180510763673996112043433392946557656781073026398815521929867594044072942347 : Int) * 211446915263519540580481 * 2308805770328961553691484766753848989467570511337653238935024777493946381160336313445467562330755 := rfl
  have hBridge23 : ((q11EdgeS001G000082E2LogY ^ 2) * q11EdgeS001G000082E2LogH1) = N3.frac (2123271274395473489338816428261499769148731180510763673996112043433392946557656781073026398815521929867594044072942347) (162729952692890963856107598457462410833051208330439780677652279615038834171938818284339039211395655015428447167339664385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (162729952692890963856107598457462410833051208330439780677652279615038834171938818284339039211395655015428447167339664385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (162729952692890963856107598457462410833051208330439780677652279615038834171938818284339039211395655015428447167339664385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 162729952692890963856107598457462410833051208330439780677652279615038834171938818284339039211395655015428447167339664385 + (2123271274395473489338816428261499769148731180510763673996112043433392946557656781073026398815521929867594044072942347 : Int) * 1) * (162729952692890963856107598457462410833051208330439780677652279615038834171938818284339039211395655015428447167339664385 : Int) = (164853223967286437345446414885723910602199939510950544351648391658472227118496475065412065610211176945296041211412606732 : Int) * 1 * 162729952692890963856107598457462410833051208330439780677652279615038834171938818284339039211395655015428447167339664385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G000082E2LogY ^ 2) * q11EdgeS001G000082E2LogH1)) = N3.frac (164853223967286437345446414885723910602199939510950544351648391658472227118496475065412065610211176945296041211412606732) (162729952692890963856107598457462410833051208330439780677652279615038834171938818284339039211395655015428447167339664385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (162729952692890963856107598457462410833051208330439780677652279615038834171938818284339039211395655015428447167339664385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (162729952692890963856107598457462410833051208330439780677652279615038834171938818284339039211395655015428447167339664385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (164853223967286437345446414885723910602199939510950544351648391658472227118496475065412065610211176945296041211412606732 : Int) * 162729952692890963856107598457462410833051208330439780677652279615038834171938818284339039211395655015428447167339664385 = (164853223967286437345446414885723910602199939510950544351648391658472227118496475065412065610211176945296041211412606732 : Int) * 162729952692890963856107598457462410833051208330439780677652279615038834171938818284339039211395655015428447167339664385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G000082E2LogY ^ 2) * q11EdgeS001G000082E2LogH1)) = q11EdgeS001G000082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082E2LogY ^ 2) 0 5 q11EdgeS001G000082E2LogH1 q11EdgeS001G000082E2LogH0 q11EdgeS001G000082E2LogH1_exact hBridge32
theorem q11EdgeS001G000082E2LogP0_exact : (q11EdgeS001G000082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G000082E2LogP0 := by
  have hBridge1 : q11EdgeS001G000082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G000082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G000082E2LogP1_exact : (q11EdgeS001G000082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G000082E2LogP1 := by
  have hBridge1 : q11EdgeS001G000082E2LogP1 = N3.frac (8086009327008082759809) (211446915263519540580481) := rfl
  have hBridge2 : q11EdgeS001G000082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G000082E2LogY = N3.frac (-89922240447) (459833573441) := rfl
  have hInt4 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-89922240447 : Int) * (-89922240447 : Int) * (211446915263519540580481 : Int) = (8086009327008082759809 : Int) * 459833573441 * 459833573441 := rfl
  have hBridge8 : (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogY) = N3.frac (8086009327008082759809) (211446915263519540580481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082E2LogY ^ 2) = (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogY) := pow_two q11EdgeS001G000082E2LogY
  have hBridge10 : (q11EdgeS001G000082E2LogY ^ 2) = N3.frac (8086009327008082759809) (211446915263519540580481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8086009327008082759809 : Int) * (211446915263519540580481 : Int) = (8086009327008082759809 : Int) * 1 * 211446915263519540580481 := rfl
  have hBridge15 : (q11EdgeS001G000082E2LogP0 * (q11EdgeS001G000082E2LogY ^ 2)) = N3.frac (8086009327008082759809) (211446915263519540580481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8086009327008082759809 : Int) * 211446915263519540580481 = (8086009327008082759809 : Int) * 211446915263519540580481 := rfl
  have hBridge19 : (q11EdgeS001G000082E2LogP0 * (q11EdgeS001G000082E2LogY ^ 2)) = q11EdgeS001G000082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082E2LogY ^ 2) 0 q11EdgeS001G000082E2LogP0 q11EdgeS001G000082E2LogP1 q11EdgeS001G000082E2LogP0_exact hBridge19
theorem q11EdgeS001G000082E2LogP2_exact : (q11EdgeS001G000082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G000082E2LogP2 := by
  have hBridge1 : q11EdgeS001G000082E2LogP2 = N3.frac (65383546836461707471407014808092129985716481) (44709797974458012865362581599977772534438191361) := rfl
  have hBridge2 : q11EdgeS001G000082E2LogP1 = N3.frac (8086009327008082759809) (211446915263519540580481) := rfl
  have hBridge3 : q11EdgeS001G000082E2LogY = N3.frac (-89922240447) (459833573441) := rfl
  have hInt4 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-89922240447 : Int) * (-89922240447 : Int) * (211446915263519540580481 : Int) = (8086009327008082759809 : Int) * 459833573441 * 459833573441 := rfl
  have hBridge8 : (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogY) = N3.frac (8086009327008082759809) (211446915263519540580481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082E2LogY ^ 2) = (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogY) := pow_two q11EdgeS001G000082E2LogY
  have hBridge10 : (q11EdgeS001G000082E2LogY ^ 2) = N3.frac (8086009327008082759809) (211446915263519540580481) := hBridge9.trans hBridge8
  have hInt11 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44709797974458012865362581599977772534438191361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8086009327008082759809 : Int) * (8086009327008082759809 : Int) * (44709797974458012865362581599977772534438191361 : Int) = (65383546836461707471407014808092129985716481 : Int) * 211446915263519540580481 * 211446915263519540580481 := rfl
  have hBridge15 : (q11EdgeS001G000082E2LogP1 * (q11EdgeS001G000082E2LogY ^ 2)) = N3.frac (65383546836461707471407014808092129985716481) (44709797974458012865362581599977772534438191361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44709797974458012865362581599977772534438191361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44709797974458012865362581599977772534438191361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65383546836461707471407014808092129985716481 : Int) * 44709797974458012865362581599977772534438191361 = (65383546836461707471407014808092129985716481 : Int) * 44709797974458012865362581599977772534438191361 := rfl
  have hBridge19 : (q11EdgeS001G000082E2LogP1 * (q11EdgeS001G000082E2LogY ^ 2)) = q11EdgeS001G000082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082E2LogY ^ 2) 1 q11EdgeS001G000082E2LogP1 q11EdgeS001G000082E2LogP2 q11EdgeS001G000082E2LogP1_exact hBridge19
theorem q11EdgeS001G000082E2LogP3_exact : (q11EdgeS001G000082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G000082E2LogP3 := by
  have hBridge1 : q11EdgeS001G000082E2LogP3 = N3.frac (528691969552499189796682329336377481775771357059836039916695712129) (9453748863754301039086523773356855273515830179699585039445909699424641) := rfl
  have hBridge2 : q11EdgeS001G000082E2LogP2 = N3.frac (65383546836461707471407014808092129985716481) (44709797974458012865362581599977772534438191361) := rfl
  have hBridge3 : q11EdgeS001G000082E2LogY = N3.frac (-89922240447) (459833573441) := rfl
  have hInt4 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-89922240447 : Int) * (-89922240447 : Int) * (211446915263519540580481 : Int) = (8086009327008082759809 : Int) * 459833573441 * 459833573441 := rfl
  have hBridge8 : (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogY) = N3.frac (8086009327008082759809) (211446915263519540580481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082E2LogY ^ 2) = (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogY) := pow_two q11EdgeS001G000082E2LogY
  have hBridge10 : (q11EdgeS001G000082E2LogY ^ 2) = N3.frac (8086009327008082759809) (211446915263519540580481) := hBridge9.trans hBridge8
  have hInt11 : (44709797974458012865362581599977772534438191361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9453748863754301039086523773356855273515830179699585039445909699424641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65383546836461707471407014808092129985716481 : Int) * (8086009327008082759809 : Int) * (9453748863754301039086523773356855273515830179699585039445909699424641 : Int) = (528691969552499189796682329336377481775771357059836039916695712129 : Int) * 44709797974458012865362581599977772534438191361 * 211446915263519540580481 := rfl
  have hBridge15 : (q11EdgeS001G000082E2LogP2 * (q11EdgeS001G000082E2LogY ^ 2)) = N3.frac (528691969552499189796682329336377481775771357059836039916695712129) (9453748863754301039086523773356855273515830179699585039445909699424641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9453748863754301039086523773356855273515830179699585039445909699424641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9453748863754301039086523773356855273515830179699585039445909699424641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (528691969552499189796682329336377481775771357059836039916695712129 : Int) * 9453748863754301039086523773356855273515830179699585039445909699424641 = (528691969552499189796682329336377481775771357059836039916695712129 : Int) * 9453748863754301039086523773356855273515830179699585039445909699424641 := rfl
  have hBridge19 : (q11EdgeS001G000082E2LogP2 * (q11EdgeS001G000082E2LogY ^ 2)) = q11EdgeS001G000082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082E2LogY ^ 2) 2 q11EdgeS001G000082E2LogP2 q11EdgeS001G000082E2LogP3 q11EdgeS001G000082E2LogP2_exact hBridge19
theorem q11EdgeS001G000082E2LogP4_exact : (q11EdgeS001G000082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G000082E2LogP4 := by
  have hBridge1 : q11EdgeS001G000082E2LogP4 = N3.frac (4275008196915781755058756540836827724844760289356631350531962462447569414993078915023361) (1998966034916849830035917546973029428110450659166799341069285521639780416589035769216855032321) := rfl
  have hBridge2 : q11EdgeS001G000082E2LogP3 = N3.frac (528691969552499189796682329336377481775771357059836039916695712129) (9453748863754301039086523773356855273515830179699585039445909699424641) := rfl
  have hBridge3 : q11EdgeS001G000082E2LogY = N3.frac (-89922240447) (459833573441) := rfl
  have hInt4 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-89922240447 : Int) * (-89922240447 : Int) * (211446915263519540580481 : Int) = (8086009327008082759809 : Int) * 459833573441 * 459833573441 := rfl
  have hBridge8 : (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogY) = N3.frac (8086009327008082759809) (211446915263519540580481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082E2LogY ^ 2) = (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogY) := pow_two q11EdgeS001G000082E2LogY
  have hBridge10 : (q11EdgeS001G000082E2LogY ^ 2) = N3.frac (8086009327008082759809) (211446915263519540580481) := hBridge9.trans hBridge8
  have hInt11 : (9453748863754301039086523773356855273515830179699585039445909699424641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1998966034916849830035917546973029428110450659166799341069285521639780416589035769216855032321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (528691969552499189796682329336377481775771357059836039916695712129 : Int) * (8086009327008082759809 : Int) * (1998966034916849830035917546973029428110450659166799341069285521639780416589035769216855032321 : Int) = (4275008196915781755058756540836827724844760289356631350531962462447569414993078915023361 : Int) * 9453748863754301039086523773356855273515830179699585039445909699424641 * 211446915263519540580481 := rfl
  have hBridge15 : (q11EdgeS001G000082E2LogP3 * (q11EdgeS001G000082E2LogY ^ 2)) = N3.frac (4275008196915781755058756540836827724844760289356631350531962462447569414993078915023361) (1998966034916849830035917546973029428110450659166799341069285521639780416589035769216855032321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1998966034916849830035917546973029428110450659166799341069285521639780416589035769216855032321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1998966034916849830035917546973029428110450659166799341069285521639780416589035769216855032321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4275008196915781755058756540836827724844760289356631350531962462447569414993078915023361 : Int) * 1998966034916849830035917546973029428110450659166799341069285521639780416589035769216855032321 = (4275008196915781755058756540836827724844760289356631350531962462447569414993078915023361 : Int) * 1998966034916849830035917546973029428110450659166799341069285521639780416589035769216855032321 := rfl
  have hBridge19 : (q11EdgeS001G000082E2LogP3 * (q11EdgeS001G000082E2LogY ^ 2)) = q11EdgeS001G000082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082E2LogY ^ 2) 3 q11EdgeS001G000082E2LogP3 q11EdgeS001G000082E2LogP4 q11EdgeS001G000082E2LogP3_exact hBridge19
theorem q11EdgeS001G000082E2LogP5_exact : (q11EdgeS001G000082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G000082E2LogP5 := by
  have hBridge1 : q11EdgeS001G000082E2LogP5 = N3.frac (34567756153297017769338711260756449767988713105178372068933105873312642675075337633163181169155563148586898049) (422675201799716789236643112876525742423509632027116313448447479519581387459581346193088413536092610429684278356726401) := rfl
  have hBridge2 : q11EdgeS001G000082E2LogP4 = N3.frac (4275008196915781755058756540836827724844760289356631350531962462447569414993078915023361) (1998966034916849830035917546973029428110450659166799341069285521639780416589035769216855032321) := rfl
  have hBridge3 : q11EdgeS001G000082E2LogY = N3.frac (-89922240447) (459833573441) := rfl
  have hInt4 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-89922240447 : Int) * (-89922240447 : Int) * (211446915263519540580481 : Int) = (8086009327008082759809 : Int) * 459833573441 * 459833573441 := rfl
  have hBridge8 : (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogY) = N3.frac (8086009327008082759809) (211446915263519540580481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082E2LogY ^ 2) = (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogY) := pow_two q11EdgeS001G000082E2LogY
  have hBridge10 : (q11EdgeS001G000082E2LogY ^ 2) = N3.frac (8086009327008082759809) (211446915263519540580481) := hBridge9.trans hBridge8
  have hInt11 : (1998966034916849830035917546973029428110450659166799341069285521639780416589035769216855032321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (422675201799716789236643112876525742423509632027116313448447479519581387459581346193088413536092610429684278356726401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4275008196915781755058756540836827724844760289356631350531962462447569414993078915023361 : Int) * (8086009327008082759809 : Int) * (422675201799716789236643112876525742423509632027116313448447479519581387459581346193088413536092610429684278356726401 : Int) = (34567756153297017769338711260756449767988713105178372068933105873312642675075337633163181169155563148586898049 : Int) * 1998966034916849830035917546973029428110450659166799341069285521639780416589035769216855032321 * 211446915263519540580481 := rfl
  have hBridge15 : (q11EdgeS001G000082E2LogP4 * (q11EdgeS001G000082E2LogY ^ 2)) = N3.frac (34567756153297017769338711260756449767988713105178372068933105873312642675075337633163181169155563148586898049) (422675201799716789236643112876525742423509632027116313448447479519581387459581346193088413536092610429684278356726401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (422675201799716789236643112876525742423509632027116313448447479519581387459581346193088413536092610429684278356726401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (422675201799716789236643112876525742423509632027116313448447479519581387459581346193088413536092610429684278356726401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34567756153297017769338711260756449767988713105178372068933105873312642675075337633163181169155563148586898049 : Int) * 422675201799716789236643112876525742423509632027116313448447479519581387459581346193088413536092610429684278356726401 = (34567756153297017769338711260756449767988713105178372068933105873312642675075337633163181169155563148586898049 : Int) * 422675201799716789236643112876525742423509632027116313448447479519581387459581346193088413536092610429684278356726401 := rfl
  have hBridge19 : (q11EdgeS001G000082E2LogP4 * (q11EdgeS001G000082E2LogY ^ 2)) = q11EdgeS001G000082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082E2LogY ^ 2) 4 q11EdgeS001G000082E2LogP4 q11EdgeS001G000082E2LogP5 q11EdgeS001G000082E2LogP4_exact hBridge19
theorem q11EdgeS001G000082E2LogP6_exact : (q11EdgeS001G000082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G000082E2LogP6 := by
  have hBridge1 : q11EdgeS001G000082E2LogP6 = N3.frac (279515198669300730354280735454702151667250018150321675093121548366219329743339763803337264631851084879703780710498262697694437712641) (89373367578935737950816855419556689935801706412199223729943484239104364733775912418992307679759672963524618558205244963132971682166437978881) := rfl
  have hBridge2 : q11EdgeS001G000082E2LogP5 = N3.frac (34567756153297017769338711260756449767988713105178372068933105873312642675075337633163181169155563148586898049) (422675201799716789236643112876525742423509632027116313448447479519581387459581346193088413536092610429684278356726401) := rfl
  have hBridge3 : q11EdgeS001G000082E2LogY = N3.frac (-89922240447) (459833573441) := rfl
  have hInt4 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-89922240447 : Int) * (-89922240447 : Int) * (211446915263519540580481 : Int) = (8086009327008082759809 : Int) * 459833573441 * 459833573441 := rfl
  have hBridge8 : (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogY) = N3.frac (8086009327008082759809) (211446915263519540580481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082E2LogY ^ 2) = (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogY) := pow_two q11EdgeS001G000082E2LogY
  have hBridge10 : (q11EdgeS001G000082E2LogY ^ 2) = N3.frac (8086009327008082759809) (211446915263519540580481) := hBridge9.trans hBridge8
  have hInt11 : (422675201799716789236643112876525742423509632027116313448447479519581387459581346193088413536092610429684278356726401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (89373367578935737950816855419556689935801706412199223729943484239104364733775912418992307679759672963524618558205244963132971682166437978881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34567756153297017769338711260756449767988713105178372068933105873312642675075337633163181169155563148586898049 : Int) * (8086009327008082759809 : Int) * (89373367578935737950816855419556689935801706412199223729943484239104364733775912418992307679759672963524618558205244963132971682166437978881 : Int) = (279515198669300730354280735454702151667250018150321675093121548366219329743339763803337264631851084879703780710498262697694437712641 : Int) * 422675201799716789236643112876525742423509632027116313448447479519581387459581346193088413536092610429684278356726401 * 211446915263519540580481 := rfl
  have hBridge15 : (q11EdgeS001G000082E2LogP5 * (q11EdgeS001G000082E2LogY ^ 2)) = N3.frac (279515198669300730354280735454702151667250018150321675093121548366219329743339763803337264631851084879703780710498262697694437712641) (89373367578935737950816855419556689935801706412199223729943484239104364733775912418992307679759672963524618558205244963132971682166437978881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (89373367578935737950816855419556689935801706412199223729943484239104364733775912418992307679759672963524618558205244963132971682166437978881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (89373367578935737950816855419556689935801706412199223729943484239104364733775912418992307679759672963524618558205244963132971682166437978881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (279515198669300730354280735454702151667250018150321675093121548366219329743339763803337264631851084879703780710498262697694437712641 : Int) * 89373367578935737950816855419556689935801706412199223729943484239104364733775912418992307679759672963524618558205244963132971682166437978881 = (279515198669300730354280735454702151667250018150321675093121548366219329743339763803337264631851084879703780710498262697694437712641 : Int) * 89373367578935737950816855419556689935801706412199223729943484239104364733775912418992307679759672963524618558205244963132971682166437978881 := rfl
  have hBridge19 : (q11EdgeS001G000082E2LogP5 * (q11EdgeS001G000082E2LogY ^ 2)) = q11EdgeS001G000082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082E2LogY ^ 2) 5 q11EdgeS001G000082E2LogP5 q11EdgeS001G000082E2LogP6 q11EdgeS001G000082E2LogP5_exact hBridge19
def q11EdgeS001G000082E2LogPositive : QI := ⟨((-979942613931 : Rat) / 549755813888), ((-979942612531 : Rat) / 549755813888)⟩
theorem q11EdgeS001G000082E2LogPositive_exact : logPos q11EdgeS001G000082E2LogArgument q11EdgeS001G000082E2LogK = q11EdgeS001G000082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G000082E2LogArgument q11EdgeS001G000082E2LogK q11EdgeS001G000082E2LogDown q11EdgeS001G000082E2LogUp q11EdgeS001G000082E2LogY q11EdgeS001G000082E2LogH0 q11EdgeS001G000082E2LogP6 q11EdgeS001G000082E2LogPositive
    q11EdgeS001G000082E2LogDown_exact q11EdgeS001G000082E2LogUp_exact q11EdgeS001G000082E2LogY_exact q11EdgeS001G000082E2LogH0_exact q11EdgeS001G000082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082E2LogDown = N3.frac (184955666497) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G000082E2LogUp = N3.frac (739822665989) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G000082E2LogY = N3.frac (-89922240447) (459833573441) := rfl
  have hBridge7 : q11EdgeS001G000082E2LogH0 = N3.frac (164853223967286437345446414885723910602199939510950544351648391658472227118496475065412065610211176945296041211412606732) (162729952692890963856107598457462410833051208330439780677652279615038834171938818284339039211395655015428447167339664385) := rfl
  have hBridge8 : q11EdgeS001G000082E2LogP6 = N3.frac (279515198669300730354280735454702151667250018150321675093121548366219329743339763803337264631851084879703780710498262697694437712641) (89373367578935737950816855419556689935801706412199223729943484239104364733775912418992307679759672963524618558205244963132971682166437978881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (184955666497 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184955666496 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G000082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (459833573441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 459833573440 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-89922240447 : Int) * 1 < (0 : Int) * 459833573441 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89922240446 rfl
  have hBridge16 : q11EdgeS001G000082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G000082E2LogY) = N3.frac (89922240447) (459833573441) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-89922240447) (459833573441))
  have hInt18 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (162729952692890963856107598457462410833051208330439780677652279615038834171938818284339039211395655015428447167339664385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (74828695652656932746932729931687679806296766795929071884065152265823026961269249018910369207356682654645316848603471979572189598785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-89922240447 : Int) * (164853223967286437345446414885723910602199939510950544351648391658472227118496475065412065610211176945296041211412606732 : Int) * (74828695652656932746932729931687679806296766795929071884065152265823026961269249018910369207356682654645316848603471979572189598785 : Int) = (-14823971244049474281099232919908185516828155527872550438714464395513968711621033991953923816936349231721773583409865583081954889204 : Int) * 459833573441 * 162729952692890963856107598457462410833051208330439780677652279615038834171938818284339039211395655015428447167339664385 := rfl
  have hBridge22 : (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogH0) = N3.frac (-14823971244049474281099232919908185516828155527872550438714464395513968711621033991953923816936349231721773583409865583081954889204) (74828695652656932746932729931687679806296766795929071884065152265823026961269249018910369207356682654645316848603471979572189598785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (74828695652656932746932729931687679806296766795929071884065152265823026961269249018910369207356682654645316848603471979572189598785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74828695652656932746932729931687679806296766795929071884065152265823026961269249018910369207356682654645316848603471979572189598785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14823971244049474281099232919908185516828155527872550438714464395513968711621033991953923816936349231721773583409865583081954889204 : Int) * (74828695652656932746932729931687679806296766795929071884065152265823026961269249018910369207356682654645316848603471979572189598785 : Int) = (-29647942488098948562198465839816371033656311055745100877428928791027937423242067983907847633872698463443547166819731166163909778408 : Int) * 1 * 74828695652656932746932729931687679806296766795929071884065152265823026961269249018910369207356682654645316848603471979572189598785 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogH0)) = N3.frac (-29647942488098948562198465839816371033656311055745100877428928791027937423242067983907847633872698463443547166819731166163909778408) (74828695652656932746932729931687679806296766795929071884065152265823026961269249018910369207356682654645316848603471979572189598785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (89373367578935737950816855419556689935801706412199223729943484239104364733775912418992307679759672963524618558205244963132971682166437978881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41096874984278035021626473332509400049257339540707132363346157110641622904872396436555483276674837886903039801995983042906200671460054068347147920499521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (89922240447 : Int) * (279515198669300730354280735454702151667250018150321675093121548366219329743339763803337264631851084879703780710498262697694437712641 : Int) * (41096874984278035021626473332509400049257339540707132363346157110641622904872396436555483276674837886903039801995983042906200671460054068347147920499521 : Int) = (25134632903331834712270343789297724758990718067378339858119486987984114581519777037539880731260582189250529439184385275477850100530568693390527 : Int) * 459833573441 * 89373367578935737950816855419556689935801706412199223729943484239104364733775912418992307679759672963524618558205244963132971682166437978881 := rfl
  have hBridge32 : ((-q11EdgeS001G000082E2LogY) * q11EdgeS001G000082E2LogP6) = N3.frac (25134632903331834712270343789297724758990718067378339858119486987984114581519777037539880731260582189250529439184385275477850100530568693390527) (41096874984278035021626473332509400049257339540707132363346157110641622904872396436555483276674837886903039801995983042906200671460054068347147920499521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (459833573441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-89922240447 : Int) * (-89922240447 : Int) * (211446915263519540580481 : Int) = (8086009327008082759809 : Int) * 459833573441 * 459833573441 := rfl
  have hBridge37 : (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogY) = N3.frac (8086009327008082759809) (211446915263519540580481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G000082E2LogY ^ 2) = (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogY) := pow_two q11EdgeS001G000082E2LogY
  have hBridge39 : (q11EdgeS001G000082E2LogY ^ 2) = N3.frac (8086009327008082759809) (211446915263519540580481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 211446915263519540580481 - (8086009327008082759809 : Int) * 1) * (211446915263519540580481 : Int) = (203360905936511457820672 : Int) * 1 * 211446915263519540580481 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G000082E2LogY ^ 2)) = N3.frac (203360905936511457820672) (211446915263519540580481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (41096874984278035021626473332509400049257339540707132363346157110641622904872396436555483276674837886903039801995983042906200671460054068347147920499521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (211446915263519540580481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (39525276202524182728388314960173631800939875368926079954783068629851598559260793124940355704536403096320069085901524715774829655234905388786633148465152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (203360905936511457820672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (25134632903331834712270343789297724758990718067378339858119486987984114581519777037539880731260582189250529439184385275477850100530568693390527 : Int) * 211446915263519540580481 * (39525276202524182728388314960173631800939875368926079954783068629851598559260793124940355704536403096320069085901524715774829655234905388786633148465152 : Int) = (25134632903331834712270343789297724758990718067378339858119486987984114581519777037539880731260582189250529439184385275477850100530568693390527 : Int) * 41096874984278035021626473332509400049257339540707132363346157110641622904872396436555483276674837886903039801995983042906200671460054068347147920499521 * (203360905936511457820672 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G000082E2LogY) * q11EdgeS001G000082E2LogP6) / ((1 : Rat) - (q11EdgeS001G000082E2LogY ^ 2))) = N3.frac (25134632903331834712270343789297724758990718067378339858119486987984114581519777037539880731260582189250529439184385275477850100530568693390527) (39525276202524182728388314960173631800939875368926079954783068629851598559260793124940355704536403096320069085901524715774829655234905388786633148465152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (39525276202524182728388314960173631800939875368926079954783068629851598559260793124940355704536403096320069085901524715774829655234905388786633148465152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (19762638101262091364194157480086815900469937684463039977391534314925799279630396562470177852268201548160034542950762357887414827617452694393316574232576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (25134632903331834712270343789297724758990718067378339858119486987984114581519777037539880731260582189250529439184385275477850100530568693390527 : Int) * (19762638101262091364194157480086815900469937684463039977391534314925799279630396562470177852268201548160034542950762357887414827617452694393316574232576 : Int) = (25134632903331834712270343789297724758990718067378339858119486987984114581519777037539880731260582189250529439184385275477850100530568693390527 : Int) * 1 * 39525276202524182728388314960173631800939875368926079954783068629851598559260793124940355704536403096320069085901524715774829655234905388786633148465152 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G000082E2LogY) * q11EdgeS001G000082E2LogP6) / ((1 : Rat) - (q11EdgeS001G000082E2LogY ^ 2)))) = N3.frac (25134632903331834712270343789297724758990718067378339858119486987984114581519777037539880731260582189250529439184385275477850100530568693390527) (19762638101262091364194157480086815900469937684463039977391534314925799279630396562470177852268201548160034542950762357887414827617452694393316574232576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G000082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G000082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G000082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G000082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((739822665989 : Int) * 274877906944 - (184955666497 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G000082E2LogUp - q11EdgeS001G000082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (739822665988 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (184955666497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (739822665988 : Int) = (1 : Int) * 1099511627776 * (184955666497 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G000082E2LogUp - q11EdgeS001G000082E2LogDown) / q11EdgeS001G000082E2LogDown) = N3.frac (1) (739822665988) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (74828695652656932746932729931687679806296766795929071884065152265823026961269249018910369207356682654645316848603471979572189598785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (19762638101262091364194157480086815900469937684463039977391534314925799279630396562470177852268201548160034542950762357887414827617452694393316574232576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1086945095569415025030678661404774874525846572645467198756534387320918960379671810935859781874751085148801899862291929683807815518959898191632411582791680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-29647942488098948562198465839816371033656311055745100877428928791027937423242067983907847633872698463443547166819731166163909778408 : Int) * 19762638101262091364194157480086815900469937684463039977391534314925799279630396562470177852268201548160034542950762357887414827617452694393316574232576 - (25134632903331834712270343789297724758990718067378339858119486987984114581519777037539880731260582189250529439184385275477850100530568693390527 : Int) * 74828695652656932746932729931687679806296766795929071884065152265823026961269249018910369207356682654645316848603471979572189598785) * (1086945095569415025030678661404774874525846572645467198756534387320918960379671810935859781874751085148801899862291929683807815518959898191632411582791680 : Int) = (-430659461634789934688259233356463403301934181896895059187529105210670725624129947127499133045833866800741569848879068415534711732435684260002091430882569 : Int) * 74828695652656932746932729931687679806296766795929071884065152265823026961269249018910369207356682654645316848603471979572189598785 * 19762638101262091364194157480086815900469937684463039977391534314925799279630396562470177852268201548160034542950762357887414827617452694393316574232576 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082E2LogY) * q11EdgeS001G000082E2LogP6) / ((1 : Rat) - (q11EdgeS001G000082E2LogY ^ 2))))) = N3.frac (-430659461634789934688259233356463403301934181896895059187529105210670725624129947127499133045833866800741569848879068415534711732435684260002091430882569) (1086945095569415025030678661404774874525846572645467198756534387320918960379671810935859781874751085148801899862291929683807815518959898191632411582791680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G000082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1086945095569415025030678661404774874525846572645467198756534387320918960379671810935859781874751085148801899862291929683807815518959898191632411582791680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (103659162098828794959133020534970748379311234726473541141179503185359855688063794225297907054400547518615903841237252205258161117454519099391213568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-430659461634789934688259233356463403301934181896895059187529105210670725624129947127499133045833866800741569848879068415534711732435684260002091430882569 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 1086945095569415025030678661404774874525846572645467198756534387320918960379671810935859781874751085148801899862291929683807815518959898191632411582791680) * (103659162098828794959133020534970748379311234726473541141179503185359855688063794225297907054400547518615903841237252205258161117454519099391213568000000000000000000000 : Int) = (-184772998663863238153985523491895260327575340566506489439528811487723435891253517527262144114797241780647694909669250105902546122091140415158999221630108524647944332473 : Int) * 1086945095569415025030678661404774874525846572645467198756534387320918960379671810935859781874751085148801899862291929683807815518959898191632411582791680 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082E2LogY) * q11EdgeS001G000082E2LogP6) / ((1 : Rat) - (q11EdgeS001G000082E2LogY ^ 2))))) + ((q11EdgeS001G000082E2LogK : Rat) * L2.hi)) = N3.frac (-184772998663863238153985523491895260327575340566506489439528811487723435891253517527262144114797241780647694909669250105902546122091140415158999221630108524647944332473) (103659162098828794959133020534970748379311234726473541141179503185359855688063794225297907054400547518615903841237252205258161117454519099391213568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (74828695652656932746932729931687679806296766795929071884065152265823026961269249018910369207356682654645316848603471979572189598785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (19762638101262091364194157480086815900469937684463039977391534314925799279630396562470177852268201548160034542950762357887414827617452694393316574232576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1086945095569415025030678661404774874525846572645467198756534387320918960379671810935859781874751085148801899862291929683807815518959898191632411582791680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-29647942488098948562198465839816371033656311055745100877428928791027937423242067983907847633872698463443547166819731166163909778408 : Int) * 19762638101262091364194157480086815900469937684463039977391534314925799279630396562470177852268201548160034542950762357887414827617452694393316574232576 + (25134632903331834712270343789297724758990718067378339858119486987984114581519777037539880731260582189250529439184385275477850100530568693390527 : Int) * 74828695652656932746932729931687679806296766795929071884065152265823026961269249018910369207356682654645316848603471979572189598785) * (1086945095569415025030678661404774874525846572645467198756534387320918960379671810935859781874751085148801899862291929683807815518959898191632411582791680 : Int) = (-430659458869980315321757415006725586479184458407916071775911720817527156945877343160323658916446986362077529031320830105252331429872173201639535157924599 : Int) * 74828695652656932746932729931687679806296766795929071884065152265823026961269249018910369207356682654645316848603471979572189598785 * 19762638101262091364194157480086815900469937684463039977391534314925799279630396562470177852268201548160034542950762357887414827617452694393316574232576 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082E2LogY) * q11EdgeS001G000082E2LogP6) / ((1 : Rat) - (q11EdgeS001G000082E2LogY ^ 2))))) = N3.frac (-430659458869980315321757415006725586479184458407916071775911720817527156945877343160323658916446986362077529031320830105252331429872173201639535157924599) (1086945095569415025030678661404774874525846572645467198756534387320918960379671810935859781874751085148801899862291929683807815518959898191632411582791680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1086945095569415025030678661404774874525846572645467198756534387320918960379671810935859781874751085148801899862291929683807815518959898191632411582791680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (739822665988 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1086945095569415025030678661404774874525846572645467198756534387320918960379671810935859781874751085148801899862291929683807815518959898191632411582791680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-430659458869980315321757415006725586479184458407916071775911720817527156945877343160323658916446986362077529031320830105252331429872173201639535157924599 : Int) * 739822665988 + (1 : Int) * 1086945095569415025030678661404774874525846572645467198756534387320918960379671810935859781874751085148801899862291929683807815518959898191632411582791680) * (1086945095569415025030678661404774874525846572645467198756534387320918960379671810935859781874751085148801899862291929683807815518959898191632411582791680 : Int) = (-430659458868511118518875134313442169247785149156011321018156045070429132111523193677707075221879214378987780941680820512821201393646733501534881734677239 : Int) * 1086945095569415025030678661404774874525846572645467198756534387320918960379671810935859781874751085148801899862291929683807815518959898191632411582791680 * 739822665988 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082E2LogY) * q11EdgeS001G000082E2LogP6) / ((1 : Rat) - (q11EdgeS001G000082E2LogY ^ 2))))) + ((q11EdgeS001G000082E2LogUp - q11EdgeS001G000082E2LogDown) / q11EdgeS001G000082E2LogDown)) = N3.frac (-430659458868511118518875134313442169247785149156011321018156045070429132111523193677707075221879214378987780941680820512821201393646733501534881734677239) (1086945095569415025030678661404774874525846572645467198756534387320918960379671810935859781874751085148801899862291929683807815518959898191632411582791680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G000082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1086945095569415025030678661404774874525846572645467198756534387320918960379671810935859781874751085148801899862291929683807815518959898191632411582791680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (103659162098828794959133020534970748379311234726473541141179503185359855688063794225297907054400547518615903841237252205258161117454519099391213568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-430659458868511118518875134313442169247785149156011321018156045070429132111523193677707075221879214378987780941680820512821201393646733501534881734677239 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 1086945095569415025030678661404774874525846572645467198756534387320918960379671810935859781874751085148801899862291929683807815518959898191632411582791680) * (103659162098828794959133020534970748379311234726473541141179503185359855688063794225297907054400547518615903841237252205258161117454519099391213568000000000000000000000 : Int) = (-184772998400050332253835416181203420718027688315864353064251792627332531663985315487120666935774071686765562525278633682008511341730581464941292033286750504210392374087 : Int) * 1086945095569415025030678661404774874525846572645467198756534387320918960379671810935859781874751085148801899862291929683807815518959898191632411582791680 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082E2LogY) * q11EdgeS001G000082E2LogP6) / ((1 : Rat) - (q11EdgeS001G000082E2LogY ^ 2))))) + ((q11EdgeS001G000082E2LogUp - q11EdgeS001G000082E2LogDown) / q11EdgeS001G000082E2LogDown)) + ((q11EdgeS001G000082E2LogK : Rat) * L2.lo)) = N3.frac (-184772998400050332253835416181203420718027688315864353064251792627332531663985315487120666935774071686765562525278633682008511341730581464941292033286750504210392374087) (103659162098828794959133020534970748379311234726473541141179503185359855688063794225297907054400547518615903841237252205258161117454519099391213568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (103659162098828794959133020534970748379311234726473541141179503185359855688063794225297907054400547518615903841237252205258161117454519099391213568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1959885227862 : Int) * 103659162098828794959133020534970748379311234726473541141179503185359855688063794225297907054400547518615903841237252205258161117454519099391213568000000000000000000000 ≤ (-184772998663863238153985523491895260327575340566506489439528811487723435891253517527262144114797241780647694909669250105902546122091140415158999221630108524647944332473 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90124920472324652636225100819428792954047233870944674565512350372609761354521799820900384905105621027686644590984223894112479632327969170748419508804909670378034429952 rfl
  have hInt115 : (-184772998663863238153985523491895260327575340566506489439528811487723435891253517527262144114797241780647694909669250105902546122091140415158999221630108524647944332473 : Int) * 1099511627776 < ((-1959885227862 : Int)+1) * 103659162098828794959133020534970748379311234726473541141179503185359855688063794225297907054400547518615903841237252205258161117454519099391213568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13534241626504142322907919715541955425264000855528866575667152812750094333541994404397522149294926490929259250253028311145681485126549928642794059195090329621965570047 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082E2LogY) * q11EdgeS001G000082E2LogP6) / ((1 : Rat) - (q11EdgeS001G000082E2LogY ^ 2))))) + ((q11EdgeS001G000082E2LogK : Rat) * L2.hi))) = N3.frac (-1959885227862) 1099511627776 := root129_rdn_cert (-1959885227862 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (103659162098828794959133020534970748379311234726473541141179503185359855688063794225297907054400547518615903841237252205258161117454519099391213568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1959885225062 : Int)-1) * 103659162098828794959133020534970748379311234726473541141179503185359855688063794225297907054400547518615903841237252205258161117454519099391213568000000000000000000000 < (-184772998400050332253835416181203420718027688315864353064251792627332531663985315487120666935774071686765562525278633682008511341730581464941292033286750504210392374087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13487800441286573942762961249955476404626541706518430517138533138553961344761429652980851182039233465022591023685503267116319420205990208683432526042739191945508159487 rfl
  have hInt119 : (-184772998400050332253835416181203420718027688315864353064251792627332531663985315487120666935774071686765562525278633682008511341730581464941292033286750504210392374087 : Int) * 1099511627776 ≤ (-1959885225062 : Int) * 103659162098828794959133020534970748379311234726473541141179503185359855688063794225297907054400547518615903841237252205258161117454519099391213568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90171361657542221016370059285015271974684693019955110624040970046805894343302364572317055872361314053593312817551748938141841697248528890707781041957260808054491840512 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082E2LogY) * q11EdgeS001G000082E2LogP6) / ((1 : Rat) - (q11EdgeS001G000082E2LogY ^ 2))))) + ((q11EdgeS001G000082E2LogUp - q11EdgeS001G000082E2LogDown) / q11EdgeS001G000082E2LogDown)) + ((q11EdgeS001G000082E2LogK : Rat) * L2.lo))) = N3.frac (-1959885225062) 1099511627776 := root129_rup_cert (-1959885225062 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G000082E2LogPositive.lo = N3.frac (-979942613931) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G000082E2LogPositive.hi = N3.frac (-979942612531) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1959885227862 : Int) * 549755813888 = (-979942613931 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082E2LogY) * q11EdgeS001G000082E2LogP6) / ((1 : Rat) - (q11EdgeS001G000082E2LogY ^ 2))))) + ((q11EdgeS001G000082E2LogK : Rat) * L2.hi))) = q11EdgeS001G000082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1959885225062 : Int) * 549755813888 = (-979942612531 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G000082E2LogY * q11EdgeS001G000082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082E2LogY) * q11EdgeS001G000082E2LogP6) / ((1 : Rat) - (q11EdgeS001G000082E2LogY ^ 2))))) + ((q11EdgeS001G000082E2LogUp - q11EdgeS001G000082E2LogDown) / q11EdgeS001G000082E2LogDown)) + ((q11EdgeS001G000082E2LogK : Rat) * L2.lo))) = q11EdgeS001G000082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G000082E2LogValue : QI := ⟨((-979942613931 : Rat) / 549755813888), ((-979942612531 : Rat) / 549755813888)⟩
theorem q11EdgeS001G000082E2LogValue_exact : logI q11EdgeS001G000082E2LogArgument = q11EdgeS001G000082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G000082E2LogArgument q11EdgeS001G000082E2LogK q11EdgeS001G000082E2LogPositive q11EdgeS001G000082E2LogValue q11EdgeS001G000082E2LogK_exact q11EdgeS001G000082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082E2LogArgument = N3.frac (263345615312269914596333482477663743336481) (1565518762650691635176125496485812025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565518762650691635176125496485812025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565518762650691635176125496485812024999999 rfl
  have hInt7 : (0 : Int) * 1565518762650691635176125496485812025000000 < (263345615312269914596333482477663743336481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263345615312269914596333482477663743336480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G000082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G000082E2LogPositive.lo = N3.frac (-979942613931) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G000082E2LogPositive.hi = N3.frac (-979942612531) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G000082E2LogValue.lo = N3.frac (-979942613931) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G000082E2LogValue.hi = N3.frac (-979942612531) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-979942613931 : Int) * 549755813888 = (-979942613931 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G000082E2LogPositive.lo = q11EdgeS001G000082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-979942612531 : Int) * 549755813888 = (-979942612531 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G000082E2LogPositive.hi = q11EdgeS001G000082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G000082E2AtanMagnitude : Rat := ((505404875464961431441 : Rat) / 88946765925000000000)
def q11EdgeS001G000082E2AtanReduced : Rat := ((88946765925000000000 : Rat) / 505404875464961431441)
def q11EdgeS001G000082E2AtanRatio : Rat := ((-149617811764961431441 : Rat) / 2110566267784845725764)
def q11EdgeS001G000082E2AtanDown : Rat := ((-38972129487 : Rat) / 549755813888)
def q11EdgeS001G000082E2AtanUp : Rat := ((-77944258973 : Rat) / 1099511627776)
def q11EdgeS001G000082E2AtanIndex : Nat := 1
theorem q11EdgeS001G000082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G000082E2AtanArgument = q11EdgeS001G000082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G000082E2AtanArgument = N3.frac (505404875464961431441) (88946765925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt5 : (0 : Int) * 88946765925000000000 ≤ (505404875464961431441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 505404875464961431441 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G000082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G000082E2AtanMagnitude = N3.frac (505404875464961431441) (88946765925000000000) := rfl
  have hInt8 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (505404875464961431441 : Int) * 88946765925000000000 = (505404875464961431441 : Int) * 88946765925000000000 := rfl
  have hBridge11 : q11EdgeS001G000082E2AtanArgument = q11EdgeS001G000082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G000082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G000082E2AtanMagnitude = q11EdgeS001G000082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G000082E2AtanMagnitude = N3.frac (505404875464961431441) (88946765925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt5 : (1 : Int) * 88946765925000000000 < (505404875464961431441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 416458109539961431440 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G000082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (505404875464961431441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (505404875464961431441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 88946765925000000000 * (505404875464961431441 : Int) = (88946765925000000000 : Int) * 1 * (505404875464961431441 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G000082E2AtanMagnitude) = N3.frac (88946765925000000000) (505404875464961431441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G000082E2AtanReduced = N3.frac (88946765925000000000) (505404875464961431441) := rfl
  have hInt14 : (505404875464961431441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (505404875464961431441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (88946765925000000000 : Int) * 505404875464961431441 = (88946765925000000000 : Int) * 505404875464961431441 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G000082E2AtanMagnitude) = q11EdgeS001G000082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G000082E2AtanIndex_exact : atIdx q11EdgeS001G000082E2AtanReduced = q11EdgeS001G000082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G000082E2AtanReduced = N3.frac (88946765925000000000) (505404875464961431441) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (505404875464961431441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 505404875464961431440 rfl
  have hInt12 : (1 : Int) * 505404875464961431441 ≤ (88946765925000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206169251935038568559 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G000082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (505404875464961431441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 505404875464961431440 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (88946765925000000000 : Int) * 8 < (3 : Int) * 505404875464961431441 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 804640498994884294322 rfl
  have hBridge25 : q11EdgeS001G000082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G000082E2AtanIndex]
theorem q11EdgeS001G000082E2AtanRatio_exact : (q11EdgeS001G000082E2AtanReduced - (q11EdgeS001G000082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G000082E2AtanReduced * ((q11EdgeS001G000082E2AtanIndex : Rat) / 4)) = q11EdgeS001G000082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G000082E2AtanReduced = N3.frac (88946765925000000000) (505404875464961431441) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G000082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G000082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G000082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G000082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (505404875464961431441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2021619501859845725764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((88946765925000000000 : Int) * 4 - (1 : Int) * 505404875464961431441) * (2021619501859845725764 : Int) = (-149617811764961431441 : Int) * 505404875464961431441 * 4 := rfl
  have hBridge16 : (q11EdgeS001G000082E2AtanReduced - ((q11EdgeS001G000082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-149617811764961431441) (2021619501859845725764) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (505404875464961431441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (505404875464961431441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88946765925000000000 : Int) * (1 : Int) * (505404875464961431441 : Int) = (22236691481250000000 : Int) * 505404875464961431441 * 4 := rfl
  have hBridge22 : (q11EdgeS001G000082E2AtanReduced * ((q11EdgeS001G000082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (22236691481250000000) (505404875464961431441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (505404875464961431441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (505404875464961431441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 505404875464961431441 + (22236691481250000000 : Int) * 1) * (505404875464961431441 : Int) = (527641566946211431441 : Int) * 1 * 505404875464961431441 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G000082E2AtanReduced * ((q11EdgeS001G000082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (527641566946211431441) (505404875464961431441) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2021619501859845725764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (505404875464961431441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2110566267784845725764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (527641566946211431441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-149617811764961431441 : Int) * 505404875464961431441 * (2110566267784845725764 : Int) = (-149617811764961431441 : Int) * 2021619501859845725764 * (527641566946211431441 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G000082E2AtanReduced - ((q11EdgeS001G000082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G000082E2AtanReduced * ((q11EdgeS001G000082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-149617811764961431441) (2110566267784845725764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G000082E2AtanRatio = N3.frac (-149617811764961431441) (2110566267784845725764) := rfl
  have hInt35 : (2110566267784845725764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2110566267784845725764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-149617811764961431441 : Int) * 2110566267784845725764 = (-149617811764961431441 : Int) * 2110566267784845725764 := rfl
  have hBridge38 : ((q11EdgeS001G000082E2AtanReduced - ((q11EdgeS001G000082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G000082E2AtanReduced * ((q11EdgeS001G000082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G000082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G000082E2AtanDown_exact : rdn q11EdgeS001G000082E2AtanRatio = q11EdgeS001G000082E2AtanDown := by
  have hBridge1 : q11EdgeS001G000082E2AtanRatio = N3.frac (-149617811764961431441) (2110566267784845725764) := rfl
  have hInt2 : 0 < (2110566267784845725764 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-77944258974 : Int) * 2110566267784845725764 ≤ (-149617811764961431441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34741556033264700920 rfl
  have hInt4 : (-149617811764961431441 : Int) * 1099511627776 < ((-77944258974 : Int)+1) * 2110566267784845725764 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2075824711751581024843 rfl
  have hBridge5 : (rdn q11EdgeS001G000082E2AtanRatio) = N3.frac (-77944258974) 1099511627776 := root129_rdn_cert (-77944258974 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G000082E2AtanDown = N3.frac (-38972129487) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-77944258974 : Int) * 549755813888 = (-38972129487 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G000082E2AtanRatio) = q11EdgeS001G000082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G000082E2AtanUp_exact : rup q11EdgeS001G000082E2AtanRatio = q11EdgeS001G000082E2AtanUp := by
  have hBridge1 : q11EdgeS001G000082E2AtanRatio = N3.frac (-149617811764961431441) (2110566267784845725764) := rfl
  have hInt2 : 0 < (2110566267784845725764 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-77944258973 : Int)-1) * 2110566267784845725764 < (-149617811764961431441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34741556033264700919 rfl
  have hInt4 : (-149617811764961431441 : Int) * 1099511627776 ≤ (-77944258973 : Int) * 2110566267784845725764 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2075824711751581024844 rfl
  have hBridge5 : (rup q11EdgeS001G000082E2AtanRatio) = N3.frac (-77944258973) 1099511627776 := root129_rup_cert (-77944258973 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G000082E2AtanUp = N3.frac (-77944258973) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-77944258973 : Int) * 1099511627776 = (-77944258973 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G000082E2AtanRatio) = q11EdgeS001G000082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G000082E2AtanH0 : Rat := ((969243997401298595455171867669154764511109210460815238355105299635699164116140835812121894282433233322705820666680892733 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G000082E2AtanH1 : Rat := ((3202673002460962925664036914136422672594872655842321336991729343297389399034284813200072531948009 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G000082E2AtanH2 : Rat := ((2118137124381722556372449920585957432120086697687638541380830572064986493 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G000082E2AtanH3 : Rat := ((1000871204758736730705306443892469128225815782215 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G000082E2AtanH4 : Rat := ((3310876562049466776493463 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G000082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G000082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G000082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G000082E2AtanP1 : Rat := ((1518826876751494883169 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G000082E2AtanP2 : Rat := ((2306835081542700628031859059517188959482561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G000082E2AtanP3 : Rat := ((3503683122080280015570948920586335025974332834763079853387915809 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G000082E2AtanP4 : Rat := ((5321488093436118255743772899950011075696469294929906607912707460550852123720863118721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G000082E2AtanP5 : Rat := ((8082419140623846668999883894449570556912669882719086900366960323367785154226061319729639108567078871706849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G000082E2AtanP6 : Rat := ((12275795419950218355186106734064992549831195356018826261306718743794270116269279077122811529957616335719268498166670828872124481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G000082E2AtanH6_exact : hsum (-q11EdgeS001G000082E2AtanDown ^ 2) 6 0 = q11EdgeS001G000082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G000082E2AtanDown = N3.frac (-38972129487) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38972129487 : Int) * (-38972129487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1518826876751494883169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanDown) = N3.frac (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082E2AtanDown ^ 2) = (q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanDown) := pow_two q11EdgeS001G000082E2AtanDown
  have hBridge8 : (q11EdgeS001G000082E2AtanDown ^ 2) = N3.frac (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082E2AtanDown ^ 2)) = N3.frac (-1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G000082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G000082E2AtanH5_exact : hsum (-q11EdgeS001G000082E2AtanDown ^ 2) 5 1 = q11EdgeS001G000082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G000082E2AtanDown = N3.frac (-38972129487) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38972129487 : Int) * (-38972129487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1518826876751494883169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanDown) = N3.frac (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082E2AtanDown ^ 2) = (q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanDown) := pow_two q11EdgeS001G000082E2AtanDown
  have hBridge8 : (q11EdgeS001G000082E2AtanDown ^ 2) = N3.frac (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082E2AtanDown ^ 2)) = N3.frac (-1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1518826876751494883169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G000082E2AtanDown ^ 2)) * q11EdgeS001G000082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G000082E2AtanDown ^ 2)) * q11EdgeS001G000082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G000082E2AtanDown ^ 2)) * q11EdgeS001G000082E2AtanH6)) = q11EdgeS001G000082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082E2AtanDown ^ 2) 5 0 q11EdgeS001G000082E2AtanH6 q11EdgeS001G000082E2AtanH5 q11EdgeS001G000082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ba0c18fed4412a26 : q11EdgeS001G000082E2AtanH4 = N3.frac (3310876562049466776493463) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G000082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082E2AtanH4_exact : hsum (-q11EdgeS001G000082E2AtanDown ^ 2) 4 2 = q11EdgeS001G000082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G000082E2AtanDown = N3.frac (-38972129487) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38972129487 : Int) * (-38972129487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1518826876751494883169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanDown) = N3.frac (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082E2AtanDown ^ 2) = (q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanDown) := pow_two q11EdgeS001G000082E2AtanDown
  have hBridge8 : (q11EdgeS001G000082E2AtanDown ^ 2) = N3.frac (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082E2AtanDown ^ 2)) = N3.frac (-1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082E2AtanH4 = N3.frac (3310876562049466776493463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ba0c18fed4412a26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1518826876751494883169 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1518826876751494883169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G000082E2AtanDown ^ 2)) * q11EdgeS001G000082E2AtanH5) = N3.frac (-1518826876751494883169) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1518826876751494883169 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3310876562049466776493463 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G000082E2AtanDown ^ 2)) * q11EdgeS001G000082E2AtanH5)) = N3.frac (3310876562049466776493463) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3310876562049466776493463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3310876562049466776493463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G000082E2AtanDown ^ 2)) * q11EdgeS001G000082E2AtanH5)) = q11EdgeS001G000082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082E2AtanDown ^ 2) 4 1 q11EdgeS001G000082E2AtanH5 q11EdgeS001G000082E2AtanH4 q11EdgeS001G000082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f1b10fa1f7a6da05 : q11EdgeS001G000082E2AtanH3 = N3.frac (1000871204758736730705306443892469128225815782215) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G000082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082E2AtanH3_exact : hsum (-q11EdgeS001G000082E2AtanDown ^ 2) 3 3 = q11EdgeS001G000082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G000082E2AtanDown = N3.frac (-38972129487) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38972129487 : Int) * (-38972129487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1518826876751494883169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanDown) = N3.frac (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082E2AtanDown ^ 2) = (q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanDown) := pow_two q11EdgeS001G000082E2AtanDown
  have hBridge8 : (q11EdgeS001G000082E2AtanDown ^ 2) = N3.frac (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082E2AtanDown ^ 2)) = N3.frac (-1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082E2AtanH3 = N3.frac (1000871204758736730705306443892469128225815782215) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f1b10fa1f7a6da05
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082E2AtanH4 = N3.frac (3310876562049466776493463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ba0c18fed4412a26
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1518826876751494883169 : Int) * (3310876562049466776493463 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-558738700894146508532411228567921112519691583 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082E2AtanDown ^ 2)) * q11EdgeS001G000082E2AtanH4) = N3.frac (-558738700894146508532411228567921112519691583) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-558738700894146508532411228567921112519691583 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1000871204758736730705306443892469128225815782215 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G000082E2AtanDown ^ 2)) * q11EdgeS001G000082E2AtanH4)) = N3.frac (1000871204758736730705306443892469128225815782215) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1000871204758736730705306443892469128225815782215 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1000871204758736730705306443892469128225815782215 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G000082E2AtanDown ^ 2)) * q11EdgeS001G000082E2AtanH4)) = q11EdgeS001G000082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082E2AtanDown ^ 2) 3 2 q11EdgeS001G000082E2AtanH4 q11EdgeS001G000082E2AtanH3 q11EdgeS001G000082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ef23004ba931d7c9 : q11EdgeS001G000082E2AtanH2 = N3.frac (2118137124381722556372449920585957432120086697687638541380830572064986493) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G000082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082E2AtanH2_exact : hsum (-q11EdgeS001G000082E2AtanDown ^ 2) 2 4 = q11EdgeS001G000082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G000082E2AtanDown = N3.frac (-38972129487) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38972129487 : Int) * (-38972129487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1518826876751494883169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanDown) = N3.frac (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082E2AtanDown ^ 2) = (q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanDown) := pow_two q11EdgeS001G000082E2AtanDown
  have hBridge8 : (q11EdgeS001G000082E2AtanDown ^ 2) = N3.frac (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082E2AtanDown ^ 2)) = N3.frac (-1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082E2AtanH2 = N3.frac (2118137124381722556372449920585957432120086697687638541380830572064986493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ef23004ba931d7c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082E2AtanH3 = N3.frac (1000871204758736730705306443892469128225815782215) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f1b10fa1f7a6da05
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1518826876751494883169 : Int) * (1000871204758736730705306443892469128225815782215 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1520150085954218031490976999073281446970973148168103521845377773039335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082E2AtanDown ^ 2)) * q11EdgeS001G000082E2AtanH3) = N3.frac (-1520150085954218031490976999073281446970973148168103521845377773039335) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1520150085954218031490976999073281446970973148168103521845377773039335 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2118137124381722556372449920585957432120086697687638541380830572064986493 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G000082E2AtanDown ^ 2)) * q11EdgeS001G000082E2AtanH3)) = N3.frac (2118137124381722556372449920585957432120086697687638541380830572064986493) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2118137124381722556372449920585957432120086697687638541380830572064986493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2118137124381722556372449920585957432120086697687638541380830572064986493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G000082E2AtanDown ^ 2)) * q11EdgeS001G000082E2AtanH3)) = q11EdgeS001G000082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082E2AtanDown ^ 2) 2 3 q11EdgeS001G000082E2AtanH3 q11EdgeS001G000082E2AtanH2 q11EdgeS001G000082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_40197c8febf752b9 : q11EdgeS001G000082E2AtanH1 = N3.frac (3202673002460962925664036914136422672594872655842321336991729343297389399034284813200072531948009) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G000082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082E2AtanH1_exact : hsum (-q11EdgeS001G000082E2AtanDown ^ 2) 1 5 = q11EdgeS001G000082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G000082E2AtanDown = N3.frac (-38972129487) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38972129487 : Int) * (-38972129487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1518826876751494883169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanDown) = N3.frac (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082E2AtanDown ^ 2) = (q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanDown) := pow_two q11EdgeS001G000082E2AtanDown
  have hBridge8 : (q11EdgeS001G000082E2AtanDown ^ 2) = N3.frac (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082E2AtanDown ^ 2)) = N3.frac (-1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082E2AtanH1 = N3.frac (3202673002460962925664036914136422672594872655842321336991729343297389399034284813200072531948009) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_40197c8febf752b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082E2AtanH2 = N3.frac (2118137124381722556372449920585957432120086697687638541380830572064986493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ef23004ba931d7c9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1518826876751494883169 : Int) * (2118137124381722556372449920585957432120086697687638541380830572064986493 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-3217083593156084312617066219210104085616980744371164270479566572165245146835546327632598036317 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082E2AtanDown ^ 2)) * q11EdgeS001G000082E2AtanH2) = N3.frac (-3217083593156084312617066219210104085616980744371164270479566572165245146835546327632598036317) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-3217083593156084312617066219210104085616980744371164270479566572165245146835546327632598036317 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3202673002460962925664036914136422672594872655842321336991729343297389399034284813200072531948009 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G000082E2AtanDown ^ 2)) * q11EdgeS001G000082E2AtanH2)) = N3.frac (3202673002460962925664036914136422672594872655842321336991729343297389399034284813200072531948009) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3202673002460962925664036914136422672594872655842321336991729343297389399034284813200072531948009 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3202673002460962925664036914136422672594872655842321336991729343297389399034284813200072531948009 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G000082E2AtanDown ^ 2)) * q11EdgeS001G000082E2AtanH2)) = q11EdgeS001G000082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082E2AtanDown ^ 2) 1 4 q11EdgeS001G000082E2AtanH2 q11EdgeS001G000082E2AtanH1 q11EdgeS001G000082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_693625250e29417b : q11EdgeS001G000082E2AtanH0 = N3.frac (969243997401298595455171867669154764511109210460815238355105299635699164116140835812121894282433233322705820666680892733) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G000082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082E2AtanH0_exact : hsum (-q11EdgeS001G000082E2AtanDown ^ 2) 0 6 = q11EdgeS001G000082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G000082E2AtanDown = N3.frac (-38972129487) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38972129487 : Int) * (-38972129487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1518826876751494883169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanDown) = N3.frac (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082E2AtanDown ^ 2) = (q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanDown) := pow_two q11EdgeS001G000082E2AtanDown
  have hBridge8 : (q11EdgeS001G000082E2AtanDown ^ 2) = N3.frac (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082E2AtanDown ^ 2)) = N3.frac (-1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082E2AtanH0 = N3.frac (969243997401298595455171867669154764511109210460815238355105299635699164116140835812121894282433233322705820666680892733) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_693625250e29417b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082E2AtanH1 = N3.frac (3202673002460962925664036914136422672594872655842321336991729343297389399034284813200072531948009) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_40197c8febf752b9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1518826876751494883169 : Int) * (3202673002460962925664036914136422672594872655842321336991729343297389399034284813200072531948009 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1621435277861372335383680398383879646055565163453367543140649844915420333550433653125626237931088066769493014479053507 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082E2AtanDown ^ 2)) * q11EdgeS001G000082E2AtanH1) = N3.frac (-1621435277861372335383680398383879646055565163453367543140649844915420333550433653125626237931088066769493014479053507) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1621435277861372335383680398383879646055565163453367543140649844915420333550433653125626237931088066769493014479053507 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969243997401298595455171867669154764511109210460815238355105299635699164116140835812121894282433233322705820666680892733 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G000082E2AtanDown ^ 2)) * q11EdgeS001G000082E2AtanH1)) = N3.frac (969243997401298595455171867669154764511109210460815238355105299635699164116140835812121894282433233322705820666680892733) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969243997401298595455171867669154764511109210460815238355105299635699164116140835812121894282433233322705820666680892733 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969243997401298595455171867669154764511109210460815238355105299635699164116140835812121894282433233322705820666680892733 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G000082E2AtanDown ^ 2)) * q11EdgeS001G000082E2AtanH1)) = q11EdgeS001G000082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082E2AtanDown ^ 2) 0 5 q11EdgeS001G000082E2AtanH1 q11EdgeS001G000082E2AtanH0 q11EdgeS001G000082E2AtanH1_exact hBridge33
theorem q11EdgeS001G000082E2AtanP0_exact : (q11EdgeS001G000082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G000082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G000082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G000082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eb167c33ea5cda0d : q11EdgeS001G000082E2AtanP1 = N3.frac (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G000082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082E2AtanP1_exact : (q11EdgeS001G000082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G000082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G000082E2AtanP1 = N3.frac (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_eb167c33ea5cda0d
  have hBridge2 : q11EdgeS001G000082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G000082E2AtanDown = N3.frac (-38972129487) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38972129487 : Int) * (-38972129487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1518826876751494883169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanDown) = N3.frac (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082E2AtanDown ^ 2) = (q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanDown) := pow_two q11EdgeS001G000082E2AtanDown
  have hBridge10 : (q11EdgeS001G000082E2AtanDown ^ 2) = N3.frac (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1518826876751494883169 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1518826876751494883169 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082E2AtanP0 * (q11EdgeS001G000082E2AtanDown ^ 2)) = N3.frac (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1518826876751494883169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1518826876751494883169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082E2AtanP0 * (q11EdgeS001G000082E2AtanDown ^ 2)) = q11EdgeS001G000082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082E2AtanDown ^ 2) 0 q11EdgeS001G000082E2AtanP0 q11EdgeS001G000082E2AtanP1 q11EdgeS001G000082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7857d03d8cf1bb13 : q11EdgeS001G000082E2AtanP2 = N3.frac (2306835081542700628031859059517188959482561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G000082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082E2AtanP2_exact : (q11EdgeS001G000082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G000082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G000082E2AtanP2 = N3.frac (2306835081542700628031859059517188959482561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7857d03d8cf1bb13
  have hBridge2 : q11EdgeS001G000082E2AtanP1 = N3.frac (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_eb167c33ea5cda0d
  have hBridge3 : q11EdgeS001G000082E2AtanDown = N3.frac (-38972129487) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38972129487 : Int) * (-38972129487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1518826876751494883169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanDown) = N3.frac (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082E2AtanDown ^ 2) = (q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanDown) := pow_two q11EdgeS001G000082E2AtanDown
  have hBridge10 : (q11EdgeS001G000082E2AtanDown ^ 2) = N3.frac (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1518826876751494883169 : Int) * (1518826876751494883169 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2306835081542700628031859059517188959482561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082E2AtanP1 * (q11EdgeS001G000082E2AtanDown ^ 2)) = N3.frac (2306835081542700628031859059517188959482561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2306835081542700628031859059517188959482561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2306835081542700628031859059517188959482561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082E2AtanP1 * (q11EdgeS001G000082E2AtanDown ^ 2)) = q11EdgeS001G000082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082E2AtanDown ^ 2) 1 q11EdgeS001G000082E2AtanP1 q11EdgeS001G000082E2AtanP2 q11EdgeS001G000082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_976129f6e6da415f : q11EdgeS001G000082E2AtanP3 = N3.frac (3503683122080280015570948920586335025974332834763079853387915809) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G000082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082E2AtanP3_exact : (q11EdgeS001G000082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G000082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G000082E2AtanP3 = N3.frac (3503683122080280015570948920586335025974332834763079853387915809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_976129f6e6da415f
  have hBridge2 : q11EdgeS001G000082E2AtanP2 = N3.frac (2306835081542700628031859059517188959482561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7857d03d8cf1bb13
  have hBridge3 : q11EdgeS001G000082E2AtanDown = N3.frac (-38972129487) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38972129487 : Int) * (-38972129487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1518826876751494883169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanDown) = N3.frac (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082E2AtanDown ^ 2) = (q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanDown) := pow_two q11EdgeS001G000082E2AtanDown
  have hBridge10 : (q11EdgeS001G000082E2AtanDown ^ 2) = N3.frac (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2306835081542700628031859059517188959482561 : Int) * (1518826876751494883169 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3503683122080280015570948920586335025974332834763079853387915809 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082E2AtanP2 * (q11EdgeS001G000082E2AtanDown ^ 2)) = N3.frac (3503683122080280015570948920586335025974332834763079853387915809) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3503683122080280015570948920586335025974332834763079853387915809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3503683122080280015570948920586335025974332834763079853387915809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082E2AtanP2 * (q11EdgeS001G000082E2AtanDown ^ 2)) = q11EdgeS001G000082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082E2AtanDown ^ 2) 2 q11EdgeS001G000082E2AtanP2 q11EdgeS001G000082E2AtanP3 q11EdgeS001G000082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_61f7ea0fccec3ad0 : q11EdgeS001G000082E2AtanP4 = N3.frac (5321488093436118255743772899950011075696469294929906607912707460550852123720863118721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G000082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082E2AtanP4_exact : (q11EdgeS001G000082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G000082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G000082E2AtanP4 = N3.frac (5321488093436118255743772899950011075696469294929906607912707460550852123720863118721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_61f7ea0fccec3ad0
  have hBridge2 : q11EdgeS001G000082E2AtanP3 = N3.frac (3503683122080280015570948920586335025974332834763079853387915809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_976129f6e6da415f
  have hBridge3 : q11EdgeS001G000082E2AtanDown = N3.frac (-38972129487) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38972129487 : Int) * (-38972129487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1518826876751494883169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanDown) = N3.frac (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082E2AtanDown ^ 2) = (q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanDown) := pow_two q11EdgeS001G000082E2AtanDown
  have hBridge10 : (q11EdgeS001G000082E2AtanDown ^ 2) = N3.frac (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3503683122080280015570948920586335025974332834763079853387915809 : Int) * (1518826876751494883169 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (5321488093436118255743772899950011075696469294929906607912707460550852123720863118721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082E2AtanP3 * (q11EdgeS001G000082E2AtanDown ^ 2)) = N3.frac (5321488093436118255743772899950011075696469294929906607912707460550852123720863118721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5321488093436118255743772899950011075696469294929906607912707460550852123720863118721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (5321488093436118255743772899950011075696469294929906607912707460550852123720863118721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082E2AtanP3 * (q11EdgeS001G000082E2AtanDown ^ 2)) = q11EdgeS001G000082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082E2AtanDown ^ 2) 3 q11EdgeS001G000082E2AtanP3 q11EdgeS001G000082E2AtanP4 q11EdgeS001G000082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_eeaea86b3e9e4720 : q11EdgeS001G000082E2AtanP5 = N3.frac (8082419140623846668999883894449570556912669882719086900366960323367785154226061319729639108567078871706849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G000082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082E2AtanP5_exact : (q11EdgeS001G000082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G000082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G000082E2AtanP5 = N3.frac (8082419140623846668999883894449570556912669882719086900366960323367785154226061319729639108567078871706849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_eeaea86b3e9e4720
  have hBridge2 : q11EdgeS001G000082E2AtanP4 = N3.frac (5321488093436118255743772899950011075696469294929906607912707460550852123720863118721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_61f7ea0fccec3ad0
  have hBridge3 : q11EdgeS001G000082E2AtanDown = N3.frac (-38972129487) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38972129487 : Int) * (-38972129487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1518826876751494883169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanDown) = N3.frac (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082E2AtanDown ^ 2) = (q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanDown) := pow_two q11EdgeS001G000082E2AtanDown
  have hBridge10 : (q11EdgeS001G000082E2AtanDown ^ 2) = N3.frac (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5321488093436118255743772899950011075696469294929906607912707460550852123720863118721 : Int) * (1518826876751494883169 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (8082419140623846668999883894449570556912669882719086900366960323367785154226061319729639108567078871706849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082E2AtanP4 * (q11EdgeS001G000082E2AtanDown ^ 2)) = N3.frac (8082419140623846668999883894449570556912669882719086900366960323367785154226061319729639108567078871706849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8082419140623846668999883894449570556912669882719086900366960323367785154226061319729639108567078871706849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (8082419140623846668999883894449570556912669882719086900366960323367785154226061319729639108567078871706849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082E2AtanP4 * (q11EdgeS001G000082E2AtanDown ^ 2)) = q11EdgeS001G000082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082E2AtanDown ^ 2) 4 q11EdgeS001G000082E2AtanP4 q11EdgeS001G000082E2AtanP5 q11EdgeS001G000082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_017cebd399fb4c48 : q11EdgeS001G000082E2AtanP6 = N3.frac (12275795419950218355186106734064992549831195356018826261306718743794270116269279077122811529957616335719268498166670828872124481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G000082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082E2AtanP6_exact : (q11EdgeS001G000082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G000082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G000082E2AtanP6 = N3.frac (12275795419950218355186106734064992549831195356018826261306718743794270116269279077122811529957616335719268498166670828872124481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_017cebd399fb4c48
  have hBridge2 : q11EdgeS001G000082E2AtanP5 = N3.frac (8082419140623846668999883894449570556912669882719086900366960323367785154226061319729639108567078871706849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_eeaea86b3e9e4720
  have hBridge3 : q11EdgeS001G000082E2AtanDown = N3.frac (-38972129487) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38972129487 : Int) * (-38972129487 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1518826876751494883169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanDown) = N3.frac (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082E2AtanDown ^ 2) = (q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanDown) := pow_two q11EdgeS001G000082E2AtanDown
  have hBridge10 : (q11EdgeS001G000082E2AtanDown ^ 2) = N3.frac (1518826876751494883169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8082419140623846668999883894449570556912669882719086900366960323367785154226061319729639108567078871706849 : Int) * (1518826876751494883169 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (12275795419950218355186106734064992549831195356018826261306718743794270116269279077122811529957616335719268498166670828872124481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082E2AtanP5 * (q11EdgeS001G000082E2AtanDown ^ 2)) = N3.frac (12275795419950218355186106734064992549831195356018826261306718743794270116269279077122811529957616335719268498166670828872124481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12275795419950218355186106734064992549831195356018826261306718743794270116269279077122811529957616335719268498166670828872124481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (12275795419950218355186106734064992549831195356018826261306718743794270116269279077122811529957616335719268498166670828872124481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082E2AtanP5 * (q11EdgeS001G000082E2AtanDown ^ 2)) = q11EdgeS001G000082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082E2AtanDown ^ 2) 5 q11EdgeS001G000082E2AtanP5 q11EdgeS001G000082E2AtanP6 q11EdgeS001G000082E2AtanP5_exact hBridge19
def q11EdgeS001G000082E2AtanSeries : QI := ⟨((-148412428305792905108591698815524643906638734032415872625734922400269637092095991391590373427102273478537789003371995221029341480684783267971501390041269007 : Rat) / (5005 * 2 ^ 507)), ((-148412428303885267260374535702117182061711443489929412209599235977022746755501812436093007465440982597332550360008424022382874107724625344190944968315944177 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G000082E2AtanShifted : QI := ⟨((34839986977639344769055717871297396566213604489009635416885412354968471069905309388412817856357055300551898753332166044252629884925627268073573861957392275167297651712033 : Rat) / (477313995361328125 * 2 ^ 507)), ((34839986977821271291540620542300035430743957104102649815258808803485407218554842709756390498904536102600207597637100133638688259673773143199768463797643898932419948601311 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS001G000082E2AtanPositive : QI := ⟨((279306239401037465280358368008391675410855337789722308923453516590837199581910403229487939303882564476374901261925794484555609910081707751536339554575497162041496605925409 : Rat) / (477313995361328125 * 2 ^ 507)), ((279306239401219391803843229175031532906941843629462670352884303996412579289603141708138711021808792601860146557164026322143584047406662596108404051985338409355929771991007 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS001G000082E2AtanValue : QI := ⟨((383891505587 : Rat) / 274877906944), ((767783011175 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c5f20595c9498013 : q11EdgeS001G000082E2AtanSeries.lo = N3.frac (-148412428305792905108591698815524643906638734032415872625734922400269637092095991391590373427102273478537789003371995221029341480684783267971501390041269007) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G000082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5a9ef2a8538f8aeb : q11EdgeS001G000082E2AtanSeries.hi = N3.frac (-148412428303885267260374535702117182061711443489929412209599235977022746755501812436093007465440982597332550360008424022382874107724625344190944968315944177) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G000082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082E2AtanSeries_exact : atser q11EdgeS001G000082E2AtanRatio = q11EdgeS001G000082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G000082E2AtanRatio q11EdgeS001G000082E2AtanDown q11EdgeS001G000082E2AtanUp q11EdgeS001G000082E2AtanH0 q11EdgeS001G000082E2AtanP6 q11EdgeS001G000082E2AtanSeries
    q11EdgeS001G000082E2AtanDown_exact q11EdgeS001G000082E2AtanUp_exact q11EdgeS001G000082E2AtanH0_exact q11EdgeS001G000082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082E2AtanDown = N3.frac (-38972129487) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G000082E2AtanUp = N3.frac (-77944258973) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G000082E2AtanH0 = N3.frac (969243997401298595455171867669154764511109210460815238355105299635699164116140835812121894282433233322705820666680892733) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_693625250e29417b
  have hBridge7 : q11EdgeS001G000082E2AtanP6 = N3.frac (12275795419950218355186106734064992549831195356018826261306718743794270116269279077122811529957616335719268498166670828872124481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_017cebd399fb4c48
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-38972129487 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38972129486 rfl
  have hBridge11 : q11EdgeS001G000082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-38972129487 : Int) * (969243997401298595455171867669154764511109210460815238355105299635699164116140835812121894282433233322705820666680892733 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-37773502571220900364030187730641928358369940400077226408757932624922401751711904559998421268202712918484574500230488418099233317971 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanH0) = N3.frac (-37773502571220900364030187730641928358369940400077226408757932624922401751711904559998421268202712918484574500230488418099233317971) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS001G000082E2AtanDown) = N3.frac (38972129487) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-38972129487) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (38972129487 : Int) * (12275795419950218355186106734064992549831195356018826261306718743794270116269279077122811529957616335719268498166670828872124481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (478413888662221452832237109623383563525711645406758761865401540706240272659900889553770070347004803457517795191471517650510053438314671247 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS001G000082E2AtanDown) * q11EdgeS001G000082E2AtanP6) = N3.frac (478413888662221452832237109623383563525711645406758761865401540706240272659900889553770070347004803457517795191471517650510053438314671247) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (478413888662221452832237109623383563525711645406758761865401540706240272659900889553770070347004803457517795191471517650510053438314671247 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (478413888662221452832237109623383563525711645406758761865401540706240272659900889553770070347004803457517795191471517650510053438314671247 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS001G000082E2AtanDown) * q11EdgeS001G000082E2AtanP6) / (13 : Rat)) = N3.frac (478413888662221452832237109623383563525711645406758761865401540706240272659900889553770070347004803457517795191471517650510053438314671247) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-37773502571220900364030187730641928358369940400077226408757932624922401751711904559998421268202712918484574500230488418099233317971 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (478413888662221452832237109623383563525711645406758761865401540706240272659900889553770070347004803457517795191471517650510053438314671247 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-148412428305792905108591698815524643906638734032415872625734922400269637092095991391590373427102273478537789003371995221029341480684783267971501390041269007 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanH0) - (((-q11EdgeS001G000082E2AtanDown) * q11EdgeS001G000082E2AtanP6) / (13 : Rat))) = N3.frac (-148412428305792905108591698815524643906638734032415872625734922400269637092095991391590373427102273478537789003371995221029341480684783267971501390041269007) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-37773502571220900364030187730641928358369940400077226408757932624922401751711904559998421268202712918484574500230488418099233317971 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (478413888662221452832237109623383563525711645406758761865401540706240272659900889553770070347004803457517795191471517650510053438314671247 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-148412428305792536729897428905005963084064324027071957827767959196023000732909647586580425303417317075583621809673332932327044047616192375230353887744408817 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanH0) + (((-q11EdgeS001G000082E2AtanDown) * q11EdgeS001G000082E2AtanP6) / (13 : Rat))) = N3.frac (-148412428305792536729897428905005963084064324027071957827767959196023000732909647586580425303417317075583621809673332932327044047616192375230353887744408817) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-77944258973 : Int) * 549755813888 - (-38972129487 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS001G000082E2AtanUp - q11EdgeS001G000082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-148412428305792536729897428905005963084064324027071957827767959196023000732909647586580425303417317075583621809673332932327044047616192375230353887744408817 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-148412428303885267260374535702117182061711443489929412209599235977022746755501812436093007465440982597332550360008424022382874107724625344190944968315944177 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanH0) + (((-q11EdgeS001G000082E2AtanDown) * q11EdgeS001G000082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G000082E2AtanUp - q11EdgeS001G000082E2AtanDown)) = N3.frac (-148412428303885267260374535702117182061711443489929412209599235977022746755501812436093007465440982597332550360008424022382874107724625344190944968315944177) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS001G000082E2AtanSeries.lo = N3.frac (-148412428305792905108591698815524643906638734032415872625734922400269637092095991391590373427102273478537789003371995221029341480684783267971501390041269007) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c5f20595c9498013
  have hBridge53 : q11EdgeS001G000082E2AtanSeries.hi = N3.frac (-148412428303885267260374535702117182061711443489929412209599235977022746755501812436093007465440982597332550360008424022382874107724625344190944968315944177) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a9ef2a8538f8aeb
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-148412428305792905108591698815524643906638734032415872625734922400269637092095991391590373427102273478537789003371995221029341480684783267971501390041269007 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-148412428305792905108591698815524643906638734032415872625734922400269637092095991391590373427102273478537789003371995221029341480684783267971501390041269007 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanH0) - (((-q11EdgeS001G000082E2AtanDown) * q11EdgeS001G000082E2AtanP6) / (13 : Rat))) = q11EdgeS001G000082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-148412428303885267260374535702117182061711443489929412209599235977022746755501812436093007465440982597332550360008424022382874107724625344190944968315944177 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-148412428303885267260374535702117182061711443489929412209599235977022746755501812436093007465440982597332550360008424022382874107724625344190944968315944177 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS001G000082E2AtanDown * q11EdgeS001G000082E2AtanH0) + (((-q11EdgeS001G000082E2AtanDown) * q11EdgeS001G000082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G000082E2AtanUp - q11EdgeS001G000082E2AtanDown)) = q11EdgeS001G000082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2ec5435be502c985 : q11EdgeS001G000082E2AtanShifted.lo = N3.frac (34839986977639344769055717871297396566213604489009635416885412354968471069905309388412817856357055300551898753332166044252629884925627268073573861957392275167297651712033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G000082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7d36597c0820dd7 : q11EdgeS001G000082E2AtanShifted.hi = N3.frac (34839986977821271291540620542300035430743957104102649815258808803485407218554842709756390498904536102600207597637100133638688259673773143199768463797643898932419948601311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G000082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082E2AtanShifted_exact : atanS q11EdgeS001G000082E2AtanReduced = q11EdgeS001G000082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G000082E2AtanReduced q11EdgeS001G000082E2AtanRatio q11EdgeS001G000082E2AtanIndex q11EdgeS001G000082E2AtanSeries q11EdgeS001G000082E2AtanShifted
    q11EdgeS001G000082E2AtanIndex_exact q11EdgeS001G000082E2AtanRatio_exact q11EdgeS001G000082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G000082E2AtanSeries.lo = N3.frac (-148412428305792905108591698815524643906638734032415872625734922400269637092095991391590373427102273478537789003371995221029341480684783267971501390041269007) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c5f20595c9498013
  have hBridge9 : q11EdgeS001G000082E2AtanSeries.hi = N3.frac (-148412428303885267260374535702117182061711443489929412209599235977022746755501812436093007465440982597332550360008424022382874107724625344190944968315944177) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a9ef2a8538f8aeb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-148412428305792905108591698815524643906638734032415872625734922400269637092095991391590373427102273478537789003371995221029341480684783267971501390041269007 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (34839986977639344769055717871297396566213604489009635416885412354968471069905309388412817856357055300551898753332166044252629884925627268073573861957392275167297651712033 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G000082E2AtanSeries.lo) = N3.frac (34839986977639344769055717871297396566213604489009635416885412354968471069905309388412817856357055300551898753332166044252629884925627268073573861957392275167297651712033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-148412428303885267260374535702117182061711443489929412209599235977022746755501812436093007465440982597332550360008424022382874107724625344190944968315944177 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (34839986977821271291540620542300035430743957104102649815258808803485407218554842709756390498904536102600207597637100133638688259673773143199768463797643898932419948601311 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G000082E2AtanSeries.hi) = N3.frac (34839986977821271291540620542300035430743957104102649815258808803485407218554842709756390498904536102600207597637100133638688259673773143199768463797643898932419948601311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G000082E2AtanShifted.lo = N3.frac (34839986977639344769055717871297396566213604489009635416885412354968471069905309388412817856357055300551898753332166044252629884925627268073573861957392275167297651712033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2ec5435be502c985
  have hBridge21 : q11EdgeS001G000082E2AtanShifted.hi = N3.frac (34839986977821271291540620542300035430743957104102649815258808803485407218554842709756390498904536102600207597637100133638688259673773143199768463797643898932419948601311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7d36597c0820dd7
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (34839986977639344769055717871297396566213604489009635416885412354968471069905309388412817856357055300551898753332166044252629884925627268073573861957392275167297651712033 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (34839986977639344769055717871297396566213604489009635416885412354968471069905309388412817856357055300551898753332166044252629884925627268073573861957392275167297651712033 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G000082E2AtanSeries.lo) = q11EdgeS001G000082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (34839986977821271291540620542300035430743957104102649815258808803485407218554842709756390498904536102600207597637100133638688259673773143199768463797643898932419948601311 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (34839986977821271291540620542300035430743957104102649815258808803485407218554842709756390498904536102600207597637100133638688259673773143199768463797643898932419948601311 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G000082E2AtanSeries.hi) = q11EdgeS001G000082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G000082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d3d68018f793b471 : q11EdgeS001G000082E2AtanPositive.lo = N3.frac (279306239401037465280358368008391675410855337789722308923453516590837199581910403229487939303882564476374901261925794484555609910081707751536339554575497162041496605925409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G000082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a947e237224ef04d : q11EdgeS001G000082E2AtanPositive.hi = N3.frac (279306239401219391803843229175031532906941843629462670352884303996412579289603141708138711021808792601860146557164026322143584047406662596108404051985338409355929771991007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G000082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082E2AtanPositive_exact : atanP q11EdgeS001G000082E2AtanMagnitude = q11EdgeS001G000082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G000082E2AtanMagnitude q11EdgeS001G000082E2AtanReduced q11EdgeS001G000082E2AtanShifted q11EdgeS001G000082E2AtanPositive
    q11EdgeS001G000082E2AtanReduced_exact q11EdgeS001G000082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082E2AtanMagnitude = N3.frac (505404875464961431441) (88946765925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt7 : (1 : Int) * 88946765925000000000 < (505404875464961431441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 416458109539961431440 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G000082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G000082E2AtanShifted.lo = N3.frac (34839986977639344769055717871297396566213604489009635416885412354968471069905309388412817856357055300551898753332166044252629884925627268073573861957392275167297651712033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2ec5435be502c985
  have hBridge24 : q11EdgeS001G000082E2AtanShifted.hi = N3.frac (34839986977821271291540620542300035430743957104102649815258808803485407218554842709756390498904536102600207597637100133638688259673773143199768463797643898932419948601311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7d36597c0820dd7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (34839986977821271291540620542300035430743957104102649815258808803485407218554842709756390498904536102600207597637100133638688259673773143199768463797643898932419948601311 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (279306239401037465280358368008391675410855337789722308923453516590837199581910403229487939303882564476374901261925794484555609910081707751536339554575497162041496605925409 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G000082E2AtanShifted.hi) = N3.frac (279306239401037465280358368008391675410855337789722308923453516590837199581910403229487939303882564476374901261925794484555609910081707751536339554575497162041496605925409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (34839986977639344769055717871297396566213604489009635416885412354968471069905309388412817856357055300551898753332166044252629884925627268073573861957392275167297651712033 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (279306239401219391803843229175031532906941843629462670352884303996412579289603141708138711021808792601860146557164026322143584047406662596108404051985338409355929771991007 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G000082E2AtanShifted.lo) = N3.frac (279306239401219391803843229175031532906941843629462670352884303996412579289603141708138711021808792601860146557164026322143584047406662596108404051985338409355929771991007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G000082E2AtanPositive.lo = N3.frac (279306239401037465280358368008391675410855337789722308923453516590837199581910403229487939303882564476374901261925794484555609910081707751536339554575497162041496605925409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d3d68018f793b471
  have hBridge46 : q11EdgeS001G000082E2AtanPositive.hi = N3.frac (279306239401219391803843229175031532906941843629462670352884303996412579289603141708138711021808792601860146557164026322143584047406662596108404051985338409355929771991007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a947e237224ef04d
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (279306239401037465280358368008391675410855337789722308923453516590837199581910403229487939303882564476374901261925794484555609910081707751536339554575497162041496605925409 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (279306239401037465280358368008391675410855337789722308923453516590837199581910403229487939303882564476374901261925794484555609910081707751536339554575497162041496605925409 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G000082E2AtanShifted.hi) = q11EdgeS001G000082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (279306239401219391803843229175031532906941843629462670352884303996412579289603141708138711021808792601860146557164026322143584047406662596108404051985338409355929771991007 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (279306239401219391803843229175031532906941843629462670352884303996412579289603141708138711021808792601860146557164026322143584047406662596108404051985338409355929771991007 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G000082E2AtanShifted.lo) = q11EdgeS001G000082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G000082E2AtanValue_exact : atanI q11EdgeS001G000082E2AtanArgument = q11EdgeS001G000082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G000082E2AtanArgument q11EdgeS001G000082E2AtanMagnitude q11EdgeS001G000082E2AtanPositive q11EdgeS001G000082E2AtanValue
    q11EdgeS001G000082E2AtanMagnitude_exact q11EdgeS001G000082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082E2AtanArgument = N3.frac (505404875464961431441) (88946765925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt7 : (0 : Int) * 88946765925000000000 ≤ (505404875464961431441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 505404875464961431441 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G000082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G000082E2AtanPositive.lo = N3.frac (279306239401037465280358368008391675410855337789722308923453516590837199581910403229487939303882564476374901261925794484555609910081707751536339554575497162041496605925409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d3d68018f793b471
  have hBridge10 : q11EdgeS001G000082E2AtanPositive.hi = N3.frac (279306239401219391803843229175031532906941843629462670352884303996412579289603141708138711021808792601860146557164026322143584047406662596108404051985338409355929771991007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a947e237224ef04d
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1535566022348 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (279306239401037465280358368008391675410855337789722308923453516590837199581910403229487939303882564476374901261925794484555609910081707751536339554575497162041496605925409 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 81105576624321294381503156440375546240091781880500593635769302054404293641222950472587689612029443444566017707081296923838270191637424947099378840842372440225656428560384 rfl
  have hInt13 : (279306239401037465280358368008391675410855337789722308923453516590837199581910403229487939303882564476374901261925794484555609910081707751536339554575497162041496605925409 : Int) * 1099511627776 < ((1535566022348 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 118886122503122431929727488489093859971386409531188118172871729407035521434526514214799600574630106195817134808280496965335708922280499762762794994421627559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS001G000082E2AtanPositive.lo) = N3.frac (1535566022348) 1099511627776 := root129_rdn_cert (1535566022348 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1535566022350 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (279306239401219391803843229175031532906941843629462670352884303996412579289603141708138711021808792601860146557164026322143584047406662596108404051985338409355929771991007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 81144205469345961495832615393655725589668174948823095260713910867486432481853321600851404761565138242216854646140608367014750498847213921191090642016971359772639003410431 rfl
  have hInt17 : (279306239401219391803843229175031532906941843629462670352884303996412579289603141708138711021808792601860146557164026322143584047406662596108404051985338409355929771991007 : Int) * 1099511627776 ≤ (1535566022350 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 118847493658097764815398029535813680621810016462865616547927120593953382593896143086535885425094411398166297869221185522159228615070710788671083193247028640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS001G000082E2AtanPositive.hi) = N3.frac (1535566022350) 1099511627776 := root129_rup_cert (1535566022350 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G000082E2AtanValue.lo = N3.frac (383891505587) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G000082E2AtanValue.hi = N3.frac (767783011175) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1535566022348 : Int) * 274877906944 = (383891505587 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G000082E2AtanPositive.lo) = q11EdgeS001G000082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1535566022350 : Int) * 549755813888 = (767783011175 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G000082E2AtanPositive.hi) = q11EdgeS001G000082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G000082E2 : EV := ⟨⟨((-730800528791 : Rat) / 1099511627776), ((-22837516507 : Rat) / 34359738368)⟩, ⟨((-979942613931 : Rat) / 1099511627776), ((-979942612531 : Rat) / 1099511627776)⟩, ⟨((383891505587 : Rat) / 274877906944), ((767783011175 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G000082E2AtU_exact : edge q11EdgeS001G000082E2U q11EdgeS001G000082Y = q11EdgeS001G000082E2 := by
  refine q11Edge082_exact q11EdgeS001G000082E2U q11EdgeS001G000082Y q11EdgeS001G000082E2LogArgument q11EdgeS001G000082E2AtanArgument q11EdgeS001G000082E2LogValue q11EdgeS001G000082E2AtanValue q11EdgeS001G000082E2
    q11EdgeS001G000082E2LogArgument_exact q11EdgeS001G000082E2AtanArgument_exact q11EdgeS001G000082E2LogValue_exact q11EdgeS001G000082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082E2U = N3.frac (505404875464961431441) (1251206922395609045000) := rfl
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
  have hInt18 : (0 : Int) * 1251206922395609045000 ≤ (505404875464961431441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 505404875464961431441 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G000082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250241384479121809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250241384479121808 rfl
  have hInt22 : (0 : Int) * 250241384479121809 ≤ (17789353185000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17789353185000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G000082E2LogValue.lo = N3.frac (-979942613931) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G000082E2LogValue.hi = N3.frac (-979942612531) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-979942613931 : Int) * (1099511627776 : Int) = (-979942613931 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082E2LogValue.lo) = N3.frac (-979942613931) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-979942612531 : Int) * (1099511627776 : Int) = (-979942612531 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082E2LogValue.hi) = N3.frac (-979942612531) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G000082E2AtanValue.lo = N3.frac (383891505587) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G000082E2AtanValue.hi = N3.frac (767783011175) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-979942613931 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2079454241707 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2079454241707) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1375716559927795410502858833920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (505404875464961431441 : Int) * (-2079454241707 : Int) * (1375716559927795410502858833920000 : Int) = (-1050966312065012142465145923309787 : Int) * 1251206922395609045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082E2LogValue.lo) - (1 : Rat))) = N3.frac (-1050966312065012142465145923309787) (1375716559927795410502858833920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074778562443590164455358464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (17789353185000000 : Int) * (383891505587 : Int) * (1074778562443590164455358464 : Int) = (106705962150133496009296875 : Int) * 250241384479121809 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G000082Y * q11EdgeS001G000082E2AtanValue.lo) = N3.frac (106705962150133496009296875) (1074778562443590164455358464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1375716559927795410502858833920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074778562443590164455358464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1375716559927795410502858833920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1050966312065012142465145923309787 : Int) * 1074778562443590164455358464 + (106705962150133496009296875 : Int) * 1375716559927795410502858833920000) * (1375716559927795410502858833920000 : Int) = (-914382680512841267573245923309787 : Int) * 1375716559927795410502858833920000 * 1074778562443590164455358464 := rfl
  have hBridge57 : ((q11EdgeS001G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082E2AtanValue.lo)) = N3.frac (-914382680512841267573245923309787) (1375716559927795410502858833920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-979942612531 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2079454240307 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2079454240307) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1375716559927795410502858833920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (505404875464961431441 : Int) * (-2079454240307 : Int) * (1375716559927795410502858833920000 : Int) = (-1050966311357445316814199919292387 : Int) * 1251206922395609045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082E2LogValue.hi) - (1 : Rat))) = N3.frac (-1050966311357445316814199919292387) (1375716559927795410502858833920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149557124887180328910716928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (17789353185000000 : Int) * (767783011175 : Int) * (2149557124887180328910716928 : Int) = (213411924300544950662109375 : Int) * 250241384479121809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G000082Y * q11EdgeS001G000082E2AtanValue.hi) = N3.frac (213411924300544950662109375) (2149557124887180328910716928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1375716559927795410502858833920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149557124887180328910716928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1375716559927795410502858833920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1050966311357445316814199919292387 : Int) * 2149557124887180328910716928 + (213411924300544950662109375 : Int) * 1375716559927795410502858833920000) * (1375716559927795410502858833920000 : Int) = (-914382679805096548390449919292387 : Int) * 1375716559927795410502858833920000 * 2149557124887180328910716928 := rfl
  have hBridge77 : ((q11EdgeS001G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082E2AtanValue.hi)) = N3.frac (-914382679805096548390449919292387) (1375716559927795410502858833920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1375716559927795410502858833920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-730800528791 : Int) * 1375716559927795410502858833920000 ≤ (-914382680512841267573245923309787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 912070194185360599661681508876288 rfl
  have hInt80 : (-914382680512841267573245923309787 : Int) * 1099511627776 < ((-730800528791 : Int)+1) * 1375716559927795410502858833920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 463646365742434810841177325043711 rfl
  have hBridge81 : (rdn ((q11EdgeS001G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082E2AtanValue.lo))) = N3.frac (-730800528791) 1099511627776 := root129_rdn_cert (-730800528791 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1375716559927795410502858833920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-730800528224 : Int)-1) * 1375716559927795410502858833920000 < (-914382679805096548390449919292387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 430045513597205127163290937458687 rfl
  have hInt84 : (-914382679805096548390449919292387 : Int) * 1099511627776 ≤ (-730800528224 : Int) * 1375716559927795410502858833920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 945671046330590283339567896461312 rfl
  have hBridge85 : (rup ((q11EdgeS001G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082E2AtanValue.hi))) = N3.frac (-730800528224) 1099511627776 := root129_rup_cert (-730800528224 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G000082E2.g.lo = N3.frac (-730800528791) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-730800528791 : Int) * 1099511627776 = (-730800528791 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082E2AtanValue.lo))) = q11EdgeS001G000082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G000082E2.g.hi = N3.frac (-22837516507) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-730800528224 : Int) * 34359738368 = (-22837516507 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G000082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082E2AtanValue.hi))) = q11EdgeS001G000082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G000082E2.l.lo = N3.frac (-979942613931) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-979942613931 : Int) * 1099511627776 = (-979942613931 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082E2LogValue.lo) = q11EdgeS001G000082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G000082E2.l.hi = N3.frac (-979942612531) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-979942612531 : Int) * 1099511627776 = (-979942612531 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082E2LogValue.hi) = q11EdgeS001G000082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G000082E2.a.lo = N3.frac (383891505587) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (383891505587 : Int) * 274877906944 = (383891505587 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G000082E2AtanValue.lo = q11EdgeS001G000082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G000082E2.a.hi = N3.frac (767783011175) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (767783011175 : Int) * 549755813888 = (767783011175 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G000082E2AtanValue.hi = q11EdgeS001G000082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G000082E2_exact : edge (q11EdgeS001G000082X - 2) q11EdgeS001G000082Y = q11EdgeS001G000082E2 := by
  rw [q11EdgeS001G000082E2U_exact]
  exact q11EdgeS001G000082E2AtU_exact

end Li2Lean.P0.Q11Data
end
