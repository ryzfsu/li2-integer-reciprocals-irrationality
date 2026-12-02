/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G011.Coordinates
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
def q11EdgeS001G011082E2U : Rat := ((2015208284651394994529 : Rat) / 5007809373708773605000)
def q11EdgeS001G011082E2LogArgument : Rat := ((4265830113858516144588766395369435939931841 : Rat) / 25078154723405459334410359353144696025000000)
def q11EdgeS001G011082E2AtanArgument : Rat := ((2015208284651394994529 : Rat) / 452510423450000000000)
theorem q11EdgeS001G011082E2U_exact : q11EdgeS001G011082X - 2 = q11EdgeS001G011082E2U := by
  have hBridge1 : q11EdgeS001G011082X = N3.frac (12030827032068942204529) (5007809373708773605000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030827032068942204529 : Int) * 1 - (2 : Int) * 5007809373708773605000) * (5007809373708773605000 : Int) = (2015208284651394994529 : Int) * 5007809373708773605000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G011082X - (2 : Rat)) = N3.frac (2015208284651394994529) (5007809373708773605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G011082E2U = N3.frac (2015208284651394994529) (5007809373708773605000) := rfl
  have hInt9 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2015208284651394994529 : Int) * 5007809373708773605000 = (2015208284651394994529 : Int) * 5007809373708773605000 := rfl
  have hBridge12 : (q11EdgeS001G011082X - (2 : Rat)) = q11EdgeS001G011082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G011082E2LogArgument_exact : q11EdgeS001G011082E2U ^ 2 + q11EdgeS001G011082Y ^ 2 = q11EdgeS001G011082E2LogArgument := by
  have hBridge1 : q11EdgeS001G011082E2U = N3.frac (2015208284651394994529) (5007809373708773605000) := rfl
  have hInt2 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2015208284651394994529 : Int) * (2015208284651394994529 : Int) * (25078154723405459334410359353144696025000000 : Int) = (4061064430527617834686266395369435939931841 : Int) * 5007809373708773605000 * 5007809373708773605000 := rfl
  have hBridge6 : (q11EdgeS001G011082E2U * q11EdgeS001G011082E2U) = N3.frac (4061064430527617834686266395369435939931841) (25078154723405459334410359353144696025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082E2U ^ 2) = (q11EdgeS001G011082E2U * q11EdgeS001G011082E2U) := pow_two q11EdgeS001G011082E2U
  have hBridge8 : (q11EdgeS001G011082E2U ^ 2) = N3.frac (4061064430527617834686266395369435939931841) (25078154723405459334410359353144696025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
  have hInt10 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1003126188936218373376414374125787841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (90502084690000000 : Int) * (90502084690000000 : Int) * (1003126188936218373376414374125787841 : Int) = (8190627333235932396100000000000000 : Int) * 1001561874741754721 * 1001561874741754721 := rfl
  have hBridge14 : (q11EdgeS001G011082Y * q11EdgeS001G011082Y) = N3.frac (8190627333235932396100000000000000) (1003126188936218373376414374125787841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G011082Y ^ 2) = (q11EdgeS001G011082Y * q11EdgeS001G011082Y) := pow_two q11EdgeS001G011082Y
  have hBridge16 : (q11EdgeS001G011082Y ^ 2) = N3.frac (8190627333235932396100000000000000) (1003126188936218373376414374125787841) := hBridge15.trans hBridge14
  have hInt17 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003126188936218373376414374125787841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4061064430527617834686266395369435939931841 : Int) * 1003126188936218373376414374125787841 + (8190627333235932396100000000000000 : Int) * 25078154723405459334410359353144696025000000) * (25078154723405459334410359353144696025000000 : Int) = (4265830113858516144588766395369435939931841 : Int) * 25078154723405459334410359353144696025000000 * 1003126188936218373376414374125787841 := rfl
  have hBridge21 : ((q11EdgeS001G011082E2U ^ 2) + (q11EdgeS001G011082Y ^ 2)) = N3.frac (4265830113858516144588766395369435939931841) (25078154723405459334410359353144696025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G011082E2LogArgument = N3.frac (4265830113858516144588766395369435939931841) (25078154723405459334410359353144696025000000) := rfl
  have hInt23 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4265830113858516144588766395369435939931841 : Int) * 25078154723405459334410359353144696025000000 = (4265830113858516144588766395369435939931841 : Int) * 25078154723405459334410359353144696025000000 := rfl
  have hBridge26 : ((q11EdgeS001G011082E2U ^ 2) + (q11EdgeS001G011082Y ^ 2)) = q11EdgeS001G011082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G011082E2AtanArgument_exact : q11EdgeS001G011082E2U / q11EdgeS001G011082Y = q11EdgeS001G011082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G011082E2U = N3.frac (2015208284651394994529) (5007809373708773605000) := rfl
  have hBridge2 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (90502084690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2015208284651394994529 : Int) * 1001561874741754721 * (452510423450000000000 : Int) = (2015208284651394994529 : Int) * 5007809373708773605000 * (90502084690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G011082E2U / q11EdgeS001G011082Y) = N3.frac (2015208284651394994529) (452510423450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G011082E2AtanArgument = N3.frac (2015208284651394994529) (452510423450000000000) := rfl
  have hInt10 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2015208284651394994529 : Int) * 452510423450000000000 = (2015208284651394994529 : Int) * 452510423450000000000 := rfl
  have hBridge13 : (q11EdgeS001G011082E2U / q11EdgeS001G011082Y) = q11EdgeS001G011082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G011082E2LogK : Int := -2
def q11EdgeS001G011082E2LogDown : Rat := ((748114024183 : Rat) / 1099511627776)
def q11EdgeS001G011082E2LogUp : Rat := ((93514253023 : Rat) / 137438953472)
def q11EdgeS001G011082E2LogY : Rat := ((-351397603593 : Rat) / 1847625651959)
theorem q11EdgeS001G011082E2LogK_exact : logRed q11EdgeS001G011082E2LogArgument = q11EdgeS001G011082E2LogK := by
  have hBridge1 : q11EdgeS001G011082E2LogArgument = N3.frac (4265830113858516144588766395369435939931841) (25078154723405459334410359353144696025000000) := rfl
  have hInt2 : (25078154723405459334410359353144696025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3075654569855302834974973519563880553309761 : Int) * 4265830113858516144588766395369435939931841 + (-523173256909137800323548469285922187649012 : Int) * 25078154723405459334410359353144696025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G011082E2LogArgument.num = (4265830113858516144588766395369435939931841 : Int) ∧ q11EdgeS001G011082E2LogArgument.den = (25078154723405459334410359353144696025000000 : Nat) := N3.canonical hInt2 (3075654569855302834974973519563880553309761) (-523173256909137800323548469285922187649012) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4265830113858516144588766395369435939931841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4265830113858516144588766395369435939931841 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4265830113858516144588766395369435939931841 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25078154723405459334410359353144696025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25078154723405459334410359353144696025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25078154723405459334410359353144696025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3134769340425682416801294919143087003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4265830113858516144588766395369435939931841 : Int) * 8 * (3134769340425682416801294919143087003125000 : Int) = (4265830113858516144588766395369435939931841 : Int) * 25078154723405459334410359353144696025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G011082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4265830113858516144588766395369435939931841) (3134769340425682416801294919143087003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (3134769340425682416801294919143087003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3134769340425682416801294919143087003124999 rfl
  have hInt42 : (4 : Int) * 3134769340425682416801294919143087003125000 < (4265830113858516144588766395369435939931841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258412979872818766561119509535959807295522 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G011082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G011082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G011082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4265830113858516144588766395369435939931841 : Int) - (Nat.log2 25078154723405459334410359353144696025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G011082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G011082E2LogDown_exact : rdn (q11EdgeS001G011082E2LogArgument / pow2z q11EdgeS001G011082E2LogK) = q11EdgeS001G011082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G011082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G011082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G011082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G011082E2LogArgument = N3.frac (4265830113858516144588766395369435939931841) (25078154723405459334410359353144696025000000) := rfl
  have hInt11 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6269538680851364833602589838286174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4265830113858516144588766395369435939931841 : Int) * 4 * (6269538680851364833602589838286174006250000 : Int) = (4265830113858516144588766395369435939931841 : Int) * 25078154723405459334410359353144696025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G011082E2LogArgument / pow2z q11EdgeS001G011082E2LogK) = N3.frac (4265830113858516144588766395369435939931841) (6269538680851364833602589838286174006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6269538680851364833602589838286174006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (748114024183 : Int) * 6269538680851364833602589838286174006250000 ≤ (4265830113858516144588766395369435939931841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1764632142446648205403659407156563258665616 rfl
  have hInt19 : (4265830113858516144588766395369435939931841 : Int) * 1099511627776 < ((748114024183 : Int)+1) * 6269538680851364833602589838286174006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4504906538404716628198930431129610747584383 rfl
  have hBridge20 : (rdn (q11EdgeS001G011082E2LogArgument / pow2z q11EdgeS001G011082E2LogK)) = N3.frac (748114024183) 1099511627776 := root129_rdn_cert (748114024183 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G011082E2LogDown = N3.frac (748114024183) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (748114024183 : Int) * 1099511627776 = (748114024183 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G011082E2LogArgument / pow2z q11EdgeS001G011082E2LogK)) = q11EdgeS001G011082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G011082E2LogUp_exact : rup (q11EdgeS001G011082E2LogArgument / pow2z q11EdgeS001G011082E2LogK) = q11EdgeS001G011082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS001G011082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G011082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G011082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G011082E2LogArgument = N3.frac (4265830113858516144588766395369435939931841) (25078154723405459334410359353144696025000000) := rfl
  have hInt18 : (25078154723405459334410359353144696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6269538680851364833602589838286174006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4265830113858516144588766395369435939931841 : Int) * 4 * (6269538680851364833602589838286174006250000 : Int) = (4265830113858516144588766395369435939931841 : Int) * 25078154723405459334410359353144696025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G011082E2LogArgument / pow2z q11EdgeS001G011082E2LogK) = N3.frac (4265830113858516144588766395369435939931841) (6269538680851364833602589838286174006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6269538680851364833602589838286174006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((748114024184 : Int)-1) * 6269538680851364833602589838286174006250000 < (4265830113858516144588766395369435939931841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1764632142446648205403659407156563258665615 rfl
  have hInt26 : (4265830113858516144588766395369435939931841 : Int) * 1099511627776 ≤ (748114024184 : Int) * 6269538680851364833602589838286174006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4504906538404716628198930431129610747584384 rfl
  have hBridge27 : (rup (q11EdgeS001G011082E2LogArgument / pow2z q11EdgeS001G011082E2LogK)) = N3.frac (748114024184) 1099511627776 := root129_rup_cert (748114024184 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G011082E2LogUp = N3.frac (93514253023) (137438953472) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (748114024184 : Int) * 137438953472 = (93514253023 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G011082E2LogArgument / pow2z q11EdgeS001G011082E2LogK)) = q11EdgeS001G011082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G011082E2LogY_exact : logCoordinate q11EdgeS001G011082E2LogDown = q11EdgeS001G011082E2LogY := by
  have hBridge1 : q11EdgeS001G011082E2LogDown = N3.frac (748114024183) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((748114024183 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-351397603593 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G011082E2LogDown - (1 : Rat)) = N3.frac (-351397603593) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((748114024183 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1847625651959 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G011082E2LogDown + (1 : Rat)) = N3.frac (1847625651959) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-351397603593 : Int) * 1099511627776 * (1847625651959 : Int) = (-351397603593 : Int) * 1099511627776 * (1847625651959 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G011082E2LogDown - (1 : Rat)) / (q11EdgeS001G011082E2LogDown + (1 : Rat))) = N3.frac (-351397603593) (1847625651959) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G011082E2LogDown = ((q11EdgeS001G011082E2LogDown - (1 : Rat)) / (q11EdgeS001G011082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G011082E2LogDown = N3.frac (-351397603593) (1847625651959) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G011082E2LogY = N3.frac (-351397603593) (1847625651959) := rfl
  have hInt23 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-351397603593 : Int) * 1847625651959 = (-351397603593 : Int) * 1847625651959 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G011082E2LogDown = q11EdgeS001G011082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G011082E2LogH0 : Rat := ((180684503022429212793999473503223918191871980940717655354523320216086234551210964728233094075365080893750135784954551303168972 : Rat) / 178484522618142750152937441667017749617164403511100683970442207354825271690175431040700456681322021435092083789582250056474385)
def q11EdgeS001G011082E2LogH1 : Rat := ((53449355935732536609586253670102007162025437192264062518350866484789175059196842665443017257395525089 : Rat) / 156853368647711697204705436081447295212523024434751130279152814326372982768431727381100694292792754755)
def q11EdgeS001G011082E2LogH2 : Rat := ((3144631027583592515849268588634887005940628294368632200378862400162957057632 : Rat) / 15315974302384121532903666438070536083368792838382928901826528730555190012785)
def q11EdgeS001G011082E2LogH3 : Rat := ((131901498554277588130375270946729033131048084931735 : Rat) / 897318575381631139478628820278056098329765966047597)
def q11EdgeS001G011082E2LogH4 : Rat := ((38662248529844246304501332 : Rat) / 337958334427915060253230419)
def q11EdgeS001G011082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G011082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G011082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G011082E2LogP1 : Rat := ((123480275810903166509649 : Rat) / 3413720549776919800537681)
def q11EdgeS001G011082E2LogP2 : Rat := ((15247378514336717655528442802325531557210103201 : Rat) / 11653487991969235577644530133481248030256700857761)
def q11EdgeS001G011082E2LogP3 : Rat := ((1882750504343536856948839336922232764083582824174847920478206252286449 : Rat) / 39781751434763952033516016722261132684074786593202412732016957741701792241)
def q11EdgeS001G011082E2LogP4 : Rat := ((232482551559456971288491042979657089265749193521774276032866458581230853097348571269070446401 : Rat) / 135803782378971166411000377559694627889630324185931714527405034048807777288685478252035233153933121)
def q11EdgeS001G011082E2LogP5 : Rat := ((28707009587784262883176373500499048863288437340576798368417520445474564903547528054148503413844705137314689503823249 : Rat) / 463596162644526623773863484849396752252375074054806971351797941181364342052403716988832355016420834896343074778135714432401)
def q11EdgeS001G011082E2LogP6 : Rat := ((3544749461605842397244023899693006392978430528519826485944181604706348230566073169971313751490917975366740866019194923398010909440349029601 : Rat) / 1582587747217343756166249651315072846891645871634164597539542043320824043586598820695579659956917754964541680565049557584598049527609887511527802081)
theorem q11EdgeS001G011082E2LogH6_exact : hsum (q11EdgeS001G011082E2LogY ^ 2) 6 0 = q11EdgeS001G011082E2LogH6 := by
  have hBridge1 : q11EdgeS001G011082E2LogY = N3.frac (-351397603593) (1847625651959) := rfl
  have hInt2 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351397603593 : Int) * (-351397603593 : Int) * (3413720549776919800537681 : Int) = (123480275810903166509649 : Int) * 1847625651959 * 1847625651959 := rfl
  have hBridge6 : (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogY) = N3.frac (123480275810903166509649) (3413720549776919800537681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082E2LogY ^ 2) = (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogY) := pow_two q11EdgeS001G011082E2LogY
  have hBridge8 : (q11EdgeS001G011082E2LogY ^ 2) = N3.frac (123480275810903166509649) (3413720549776919800537681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G011082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G011082E2LogH5_exact : hsum (q11EdgeS001G011082E2LogY ^ 2) 5 1 = q11EdgeS001G011082E2LogH5 := by
  have hBridge1 : q11EdgeS001G011082E2LogY = N3.frac (-351397603593) (1847625651959) := rfl
  have hInt2 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351397603593 : Int) * (-351397603593 : Int) * (3413720549776919800537681 : Int) = (123480275810903166509649 : Int) * 1847625651959 * 1847625651959 := rfl
  have hBridge6 : (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogY) = N3.frac (123480275810903166509649) (3413720549776919800537681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082E2LogY ^ 2) = (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogY) := pow_two q11EdgeS001G011082E2LogY
  have hBridge8 : (q11EdgeS001G011082E2LogY ^ 2) = N3.frac (123480275810903166509649) (3413720549776919800537681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123480275810903166509649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3413720549776919800537681 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G011082E2LogY ^ 2) * q11EdgeS001G011082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G011082E2LogY ^ 2) * q11EdgeS001G011082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G011082E2LogY ^ 2) * q11EdgeS001G011082E2LogH6)) = q11EdgeS001G011082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082E2LogY ^ 2) 5 0 q11EdgeS001G011082E2LogH6 q11EdgeS001G011082E2LogH5 q11EdgeS001G011082E2LogH6_exact hBridge32
theorem q11EdgeS001G011082E2LogH4_exact : hsum (q11EdgeS001G011082E2LogY ^ 2) 4 2 = q11EdgeS001G011082E2LogH4 := by
  have hBridge1 : q11EdgeS001G011082E2LogY = N3.frac (-351397603593) (1847625651959) := rfl
  have hInt2 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351397603593 : Int) * (-351397603593 : Int) * (3413720549776919800537681 : Int) = (123480275810903166509649 : Int) * 1847625651959 * 1847625651959 := rfl
  have hBridge6 : (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogY) = N3.frac (123480275810903166509649) (3413720549776919800537681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082E2LogY ^ 2) = (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogY) := pow_two q11EdgeS001G011082E2LogY
  have hBridge8 : (q11EdgeS001G011082E2LogY ^ 2) = N3.frac (123480275810903166509649) (3413720549776919800537681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082E2LogH4 = N3.frac (38662248529844246304501332) (337958334427915060253230419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37550926047546117805914491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123480275810903166509649 : Int) * (1 : Int) * (37550926047546117805914491 : Int) = (123480275810903166509649 : Int) * 3413720549776919800537681 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G011082E2LogY ^ 2) * q11EdgeS001G011082E2LogH5) = N3.frac (123480275810903166509649) (37550926047546117805914491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37550926047546117805914491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (337958334427915060253230419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37550926047546117805914491 + (123480275810903166509649 : Int) * 9) * (337958334427915060253230419 : Int) = (38662248529844246304501332 : Int) * 9 * 37550926047546117805914491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G011082E2LogY ^ 2) * q11EdgeS001G011082E2LogH5)) = N3.frac (38662248529844246304501332) (337958334427915060253230419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (337958334427915060253230419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (337958334427915060253230419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38662248529844246304501332 : Int) * 337958334427915060253230419 = (38662248529844246304501332 : Int) * 337958334427915060253230419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G011082E2LogY ^ 2) * q11EdgeS001G011082E2LogH5)) = q11EdgeS001G011082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082E2LogY ^ 2) 4 1 q11EdgeS001G011082E2LogH5 q11EdgeS001G011082E2LogH4 q11EdgeS001G011082E2LogH5_exact hBridge32
theorem q11EdgeS001G011082E2LogH3_exact : hsum (q11EdgeS001G011082E2LogY ^ 2) 3 3 = q11EdgeS001G011082E2LogH3 := by
  have hBridge1 : q11EdgeS001G011082E2LogY = N3.frac (-351397603593) (1847625651959) := rfl
  have hInt2 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351397603593 : Int) * (-351397603593 : Int) * (3413720549776919800537681 : Int) = (123480275810903166509649 : Int) * 1847625651959 * 1847625651959 := rfl
  have hBridge6 : (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogY) = N3.frac (123480275810903166509649) (3413720549776919800537681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082E2LogY ^ 2) = (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogY) := pow_two q11EdgeS001G011082E2LogY
  have hBridge8 : (q11EdgeS001G011082E2LogY ^ 2) = N3.frac (123480275810903166509649) (3413720549776919800537681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082E2LogH3 = N3.frac (131901498554277588130375270946729033131048084931735) (897318575381631139478628820278056098329765966047597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082E2LogH4 = N3.frac (38662248529844246304501332) (337958334427915060253230419) := rfl
  have hInt19 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (337958334427915060253230419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128188367911661591354089831468293728332823709435371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123480275810903166509649 : Int) * (38662248529844246304501332 : Int) * (128188367911661591354089831468293728332823709435371 : Int) = (530447234659428110897919925490757828317767928052 : Int) * 3413720549776919800537681 * 337958334427915060253230419 := rfl
  have hBridge23 : ((q11EdgeS001G011082E2LogY ^ 2) * q11EdgeS001G011082E2LogH4) = N3.frac (530447234659428110897919925490757828317767928052) (128188367911661591354089831468293728332823709435371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128188367911661591354089831468293728332823709435371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (897318575381631139478628820278056098329765966047597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128188367911661591354089831468293728332823709435371 + (530447234659428110897919925490757828317767928052 : Int) * 7) * (897318575381631139478628820278056098329765966047597 : Int) = (131901498554277588130375270946729033131048084931735 : Int) * 7 * 128188367911661591354089831468293728332823709435371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G011082E2LogY ^ 2) * q11EdgeS001G011082E2LogH4)) = N3.frac (131901498554277588130375270946729033131048084931735) (897318575381631139478628820278056098329765966047597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (897318575381631139478628820278056098329765966047597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (897318575381631139478628820278056098329765966047597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (131901498554277588130375270946729033131048084931735 : Int) * 897318575381631139478628820278056098329765966047597 = (131901498554277588130375270946729033131048084931735 : Int) * 897318575381631139478628820278056098329765966047597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G011082E2LogY ^ 2) * q11EdgeS001G011082E2LogH4)) = q11EdgeS001G011082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082E2LogY ^ 2) 3 2 q11EdgeS001G011082E2LogH4 q11EdgeS001G011082E2LogH3 q11EdgeS001G011082E2LogH4_exact hBridge32
theorem q11EdgeS001G011082E2LogH2_exact : hsum (q11EdgeS001G011082E2LogY ^ 2) 2 4 = q11EdgeS001G011082E2LogH2 := by
  have hBridge1 : q11EdgeS001G011082E2LogY = N3.frac (-351397603593) (1847625651959) := rfl
  have hInt2 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351397603593 : Int) * (-351397603593 : Int) * (3413720549776919800537681 : Int) = (123480275810903166509649 : Int) * 1847625651959 * 1847625651959 := rfl
  have hBridge6 : (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogY) = N3.frac (123480275810903166509649) (3413720549776919800537681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082E2LogY ^ 2) = (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogY) := pow_two q11EdgeS001G011082E2LogY
  have hBridge8 : (q11EdgeS001G011082E2LogY ^ 2) = N3.frac (123480275810903166509649) (3413720549776919800537681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082E2LogH2 = N3.frac (3144631027583592515849268588634887005940628294368632200378862400162957057632) (15315974302384121532903666438070536083368792838382928901826528730555190012785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082E2LogH3 = N3.frac (131901498554277588130375270946729033131048084931735) (897318575381631139478628820278056098329765966047597) := rfl
  have hInt19 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (897318575381631139478628820278056098329765966047597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3063194860476824306580733287614107216673758567676585780365305746111038002557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123480275810903166509649 : Int) * (131901498554277588130375270946729033131048084931735 : Int) * (3063194860476824306580733287614107216673758567676585780365305746111038002557 : Int) = (16287233421353641853707060204155957853373945338409284002711330810383811015 : Int) * 3413720549776919800537681 * 897318575381631139478628820278056098329765966047597 := rfl
  have hBridge23 : ((q11EdgeS001G011082E2LogY ^ 2) * q11EdgeS001G011082E2LogH3) = N3.frac (16287233421353641853707060204155957853373945338409284002711330810383811015) (3063194860476824306580733287614107216673758567676585780365305746111038002557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3063194860476824306580733287614107216673758567676585780365305746111038002557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15315974302384121532903666438070536083368792838382928901826528730555190012785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3063194860476824306580733287614107216673758567676585780365305746111038002557 + (16287233421353641853707060204155957853373945338409284002711330810383811015 : Int) * 5) * (15315974302384121532903666438070536083368792838382928901826528730555190012785 : Int) = (3144631027583592515849268588634887005940628294368632200378862400162957057632 : Int) * 5 * 3063194860476824306580733287614107216673758567676585780365305746111038002557 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G011082E2LogY ^ 2) * q11EdgeS001G011082E2LogH3)) = N3.frac (3144631027583592515849268588634887005940628294368632200378862400162957057632) (15315974302384121532903666438070536083368792838382928901826528730555190012785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15315974302384121532903666438070536083368792838382928901826528730555190012785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15315974302384121532903666438070536083368792838382928901826528730555190012785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3144631027583592515849268588634887005940628294368632200378862400162957057632 : Int) * 15315974302384121532903666438070536083368792838382928901826528730555190012785 = (3144631027583592515849268588634887005940628294368632200378862400162957057632 : Int) * 15315974302384121532903666438070536083368792838382928901826528730555190012785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G011082E2LogY ^ 2) * q11EdgeS001G011082E2LogH3)) = q11EdgeS001G011082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082E2LogY ^ 2) 2 3 q11EdgeS001G011082E2LogH3 q11EdgeS001G011082E2LogH2 q11EdgeS001G011082E2LogH3_exact hBridge32
theorem q11EdgeS001G011082E2LogH1_exact : hsum (q11EdgeS001G011082E2LogY ^ 2) 1 5 = q11EdgeS001G011082E2LogH1 := by
  have hBridge1 : q11EdgeS001G011082E2LogY = N3.frac (-351397603593) (1847625651959) := rfl
  have hInt2 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351397603593 : Int) * (-351397603593 : Int) * (3413720549776919800537681 : Int) = (123480275810903166509649 : Int) * 1847625651959 * 1847625651959 := rfl
  have hBridge6 : (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogY) = N3.frac (123480275810903166509649) (3413720549776919800537681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082E2LogY ^ 2) = (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogY) := pow_two q11EdgeS001G011082E2LogY
  have hBridge8 : (q11EdgeS001G011082E2LogY ^ 2) = N3.frac (123480275810903166509649) (3413720549776919800537681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082E2LogH1 = N3.frac (53449355935732536609586253670102007162025437192264062518350866484789175059196842665443017257395525089) (156853368647711697204705436081447295212523024434751130279152814326372982768431727381100694292792754755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082E2LogH2 = N3.frac (3144631027583592515849268588634887005940628294368632200378862400162957057632) (15315974302384121532903666438070536083368792838382928901826528730555190012785) := rfl
  have hInt19 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15315974302384121532903666438070536083368792838382928901826528730555190012785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52284456215903899068235145360482431737507674811583710093050938108790994256143909127033564764264251585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123480275810903166509649 : Int) * (3144631027583592515849268588634887005940628294368632200378862400162957057632 : Int) * (52284456215903899068235145360482431737507674811583710093050938108790994256143909127033564764264251585 : Int) = (388299906609545847117036103206525141505920793560117475099976125332726934350977846136484164377091168 : Int) * 3413720549776919800537681 * 15315974302384121532903666438070536083368792838382928901826528730555190012785 := rfl
  have hBridge23 : ((q11EdgeS001G011082E2LogY ^ 2) * q11EdgeS001G011082E2LogH2) = N3.frac (388299906609545847117036103206525141505920793560117475099976125332726934350977846136484164377091168) (52284456215903899068235145360482431737507674811583710093050938108790994256143909127033564764264251585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52284456215903899068235145360482431737507674811583710093050938108790994256143909127033564764264251585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (156853368647711697204705436081447295212523024434751130279152814326372982768431727381100694292792754755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52284456215903899068235145360482431737507674811583710093050938108790994256143909127033564764264251585 + (388299906609545847117036103206525141505920793560117475099976125332726934350977846136484164377091168 : Int) * 3) * (156853368647711697204705436081447295212523024434751130279152814326372982768431727381100694292792754755 : Int) = (53449355935732536609586253670102007162025437192264062518350866484789175059196842665443017257395525089 : Int) * 3 * 52284456215903899068235145360482431737507674811583710093050938108790994256143909127033564764264251585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G011082E2LogY ^ 2) * q11EdgeS001G011082E2LogH2)) = N3.frac (53449355935732536609586253670102007162025437192264062518350866484789175059196842665443017257395525089) (156853368647711697204705436081447295212523024434751130279152814326372982768431727381100694292792754755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (156853368647711697204705436081447295212523024434751130279152814326372982768431727381100694292792754755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (156853368647711697204705436081447295212523024434751130279152814326372982768431727381100694292792754755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53449355935732536609586253670102007162025437192264062518350866484789175059196842665443017257395525089 : Int) * 156853368647711697204705436081447295212523024434751130279152814326372982768431727381100694292792754755 = (53449355935732536609586253670102007162025437192264062518350866484789175059196842665443017257395525089 : Int) * 156853368647711697204705436081447295212523024434751130279152814326372982768431727381100694292792754755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G011082E2LogY ^ 2) * q11EdgeS001G011082E2LogH2)) = q11EdgeS001G011082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082E2LogY ^ 2) 1 4 q11EdgeS001G011082E2LogH2 q11EdgeS001G011082E2LogH1 q11EdgeS001G011082E2LogH2_exact hBridge32
theorem q11EdgeS001G011082E2LogH0_exact : hsum (q11EdgeS001G011082E2LogY ^ 2) 0 6 = q11EdgeS001G011082E2LogH0 := by
  have hBridge1 : q11EdgeS001G011082E2LogY = N3.frac (-351397603593) (1847625651959) := rfl
  have hInt2 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351397603593 : Int) * (-351397603593 : Int) * (3413720549776919800537681 : Int) = (123480275810903166509649 : Int) * 1847625651959 * 1847625651959 := rfl
  have hBridge6 : (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogY) = N3.frac (123480275810903166509649) (3413720549776919800537681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082E2LogY ^ 2) = (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogY) := pow_two q11EdgeS001G011082E2LogY
  have hBridge8 : (q11EdgeS001G011082E2LogY ^ 2) = N3.frac (123480275810903166509649) (3413720549776919800537681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082E2LogH0 = N3.frac (180684503022429212793999473503223918191871980940717655354523320216086234551210964728233094075365080893750135784954551303168972) (178484522618142750152937441667017749617164403511100683970442207354825271690175431040700456681322021435092083789582250056474385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082E2LogH1 = N3.frac (53449355935732536609586253670102007162025437192264062518350866484789175059196842665443017257395525089) (156853368647711697204705436081447295212523024434751130279152814326372982768431727381100694292792754755) := rfl
  have hInt19 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (156853368647711697204705436081447295212523024434751130279152814326372982768431727381100694292792754755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (178484522618142750152937441667017749617164403511100683970442207354825271690175431040700456681322021435092083789582250056474385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123480275810903166509649 : Int) * (53449355935732536609586253670102007162025437192264062518350866484789175059196842665443017257395525089 : Int) * (178484522618142750152937441667017749617164403511100683970442207354825271690175431040700456681322021435092083789582250056474385 : Int) = (2199980404286462641062031836206168574707577429616971384081112861260962861035533687532637394043059458658051995372301246694587 : Int) * 3413720549776919800537681 * 156853368647711697204705436081447295212523024434751130279152814326372982768431727381100694292792754755 := rfl
  have hBridge23 : ((q11EdgeS001G011082E2LogY ^ 2) * q11EdgeS001G011082E2LogH1) = N3.frac (2199980404286462641062031836206168574707577429616971384081112861260962861035533687532637394043059458658051995372301246694587) (178484522618142750152937441667017749617164403511100683970442207354825271690175431040700456681322021435092083789582250056474385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (178484522618142750152937441667017749617164403511100683970442207354825271690175431040700456681322021435092083789582250056474385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (178484522618142750152937441667017749617164403511100683970442207354825271690175431040700456681322021435092083789582250056474385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 178484522618142750152937441667017749617164403511100683970442207354825271690175431040700456681322021435092083789582250056474385 + (2199980404286462641062031836206168574707577429616971384081112861260962861035533687532637394043059458658051995372301246694587 : Int) * 1) * (178484522618142750152937441667017749617164403511100683970442207354825271690175431040700456681322021435092083789582250056474385 : Int) = (180684503022429212793999473503223918191871980940717655354523320216086234551210964728233094075365080893750135784954551303168972 : Int) * 1 * 178484522618142750152937441667017749617164403511100683970442207354825271690175431040700456681322021435092083789582250056474385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G011082E2LogY ^ 2) * q11EdgeS001G011082E2LogH1)) = N3.frac (180684503022429212793999473503223918191871980940717655354523320216086234551210964728233094075365080893750135784954551303168972) (178484522618142750152937441667017749617164403511100683970442207354825271690175431040700456681322021435092083789582250056474385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (178484522618142750152937441667017749617164403511100683970442207354825271690175431040700456681322021435092083789582250056474385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (178484522618142750152937441667017749617164403511100683970442207354825271690175431040700456681322021435092083789582250056474385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (180684503022429212793999473503223918191871980940717655354523320216086234551210964728233094075365080893750135784954551303168972 : Int) * 178484522618142750152937441667017749617164403511100683970442207354825271690175431040700456681322021435092083789582250056474385 = (180684503022429212793999473503223918191871980940717655354523320216086234551210964728233094075365080893750135784954551303168972 : Int) * 178484522618142750152937441667017749617164403511100683970442207354825271690175431040700456681322021435092083789582250056474385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G011082E2LogY ^ 2) * q11EdgeS001G011082E2LogH1)) = q11EdgeS001G011082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082E2LogY ^ 2) 0 5 q11EdgeS001G011082E2LogH1 q11EdgeS001G011082E2LogH0 q11EdgeS001G011082E2LogH1_exact hBridge32
theorem q11EdgeS001G011082E2LogP0_exact : (q11EdgeS001G011082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G011082E2LogP0 := by
  have hBridge1 : q11EdgeS001G011082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G011082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G011082E2LogP1_exact : (q11EdgeS001G011082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G011082E2LogP1 := by
  have hBridge1 : q11EdgeS001G011082E2LogP1 = N3.frac (123480275810903166509649) (3413720549776919800537681) := rfl
  have hBridge2 : q11EdgeS001G011082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G011082E2LogY = N3.frac (-351397603593) (1847625651959) := rfl
  have hInt4 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351397603593 : Int) * (-351397603593 : Int) * (3413720549776919800537681 : Int) = (123480275810903166509649 : Int) * 1847625651959 * 1847625651959 := rfl
  have hBridge8 : (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogY) = N3.frac (123480275810903166509649) (3413720549776919800537681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082E2LogY ^ 2) = (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogY) := pow_two q11EdgeS001G011082E2LogY
  have hBridge10 : (q11EdgeS001G011082E2LogY ^ 2) = N3.frac (123480275810903166509649) (3413720549776919800537681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (123480275810903166509649 : Int) * (3413720549776919800537681 : Int) = (123480275810903166509649 : Int) * 1 * 3413720549776919800537681 := rfl
  have hBridge15 : (q11EdgeS001G011082E2LogP0 * (q11EdgeS001G011082E2LogY ^ 2)) = N3.frac (123480275810903166509649) (3413720549776919800537681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (123480275810903166509649 : Int) * 3413720549776919800537681 = (123480275810903166509649 : Int) * 3413720549776919800537681 := rfl
  have hBridge19 : (q11EdgeS001G011082E2LogP0 * (q11EdgeS001G011082E2LogY ^ 2)) = q11EdgeS001G011082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082E2LogY ^ 2) 0 q11EdgeS001G011082E2LogP0 q11EdgeS001G011082E2LogP1 q11EdgeS001G011082E2LogP0_exact hBridge19
theorem q11EdgeS001G011082E2LogP2_exact : (q11EdgeS001G011082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G011082E2LogP2 := by
  have hBridge1 : q11EdgeS001G011082E2LogP2 = N3.frac (15247378514336717655528442802325531557210103201) (11653487991969235577644530133481248030256700857761) := rfl
  have hBridge2 : q11EdgeS001G011082E2LogP1 = N3.frac (123480275810903166509649) (3413720549776919800537681) := rfl
  have hBridge3 : q11EdgeS001G011082E2LogY = N3.frac (-351397603593) (1847625651959) := rfl
  have hInt4 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351397603593 : Int) * (-351397603593 : Int) * (3413720549776919800537681 : Int) = (123480275810903166509649 : Int) * 1847625651959 * 1847625651959 := rfl
  have hBridge8 : (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogY) = N3.frac (123480275810903166509649) (3413720549776919800537681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082E2LogY ^ 2) = (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogY) := pow_two q11EdgeS001G011082E2LogY
  have hBridge10 : (q11EdgeS001G011082E2LogY ^ 2) = N3.frac (123480275810903166509649) (3413720549776919800537681) := hBridge9.trans hBridge8
  have hInt11 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11653487991969235577644530133481248030256700857761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (123480275810903166509649 : Int) * (123480275810903166509649 : Int) * (11653487991969235577644530133481248030256700857761 : Int) = (15247378514336717655528442802325531557210103201 : Int) * 3413720549776919800537681 * 3413720549776919800537681 := rfl
  have hBridge15 : (q11EdgeS001G011082E2LogP1 * (q11EdgeS001G011082E2LogY ^ 2)) = N3.frac (15247378514336717655528442802325531557210103201) (11653487991969235577644530133481248030256700857761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11653487991969235577644530133481248030256700857761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11653487991969235577644530133481248030256700857761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15247378514336717655528442802325531557210103201 : Int) * 11653487991969235577644530133481248030256700857761 = (15247378514336717655528442802325531557210103201 : Int) * 11653487991969235577644530133481248030256700857761 := rfl
  have hBridge19 : (q11EdgeS001G011082E2LogP1 * (q11EdgeS001G011082E2LogY ^ 2)) = q11EdgeS001G011082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082E2LogY ^ 2) 1 q11EdgeS001G011082E2LogP1 q11EdgeS001G011082E2LogP2 q11EdgeS001G011082E2LogP1_exact hBridge19
theorem q11EdgeS001G011082E2LogP3_exact : (q11EdgeS001G011082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G011082E2LogP3 := by
  have hBridge1 : q11EdgeS001G011082E2LogP3 = N3.frac (1882750504343536856948839336922232764083582824174847920478206252286449) (39781751434763952033516016722261132684074786593202412732016957741701792241) := rfl
  have hBridge2 : q11EdgeS001G011082E2LogP2 = N3.frac (15247378514336717655528442802325531557210103201) (11653487991969235577644530133481248030256700857761) := rfl
  have hBridge3 : q11EdgeS001G011082E2LogY = N3.frac (-351397603593) (1847625651959) := rfl
  have hInt4 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351397603593 : Int) * (-351397603593 : Int) * (3413720549776919800537681 : Int) = (123480275810903166509649 : Int) * 1847625651959 * 1847625651959 := rfl
  have hBridge8 : (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogY) = N3.frac (123480275810903166509649) (3413720549776919800537681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082E2LogY ^ 2) = (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogY) := pow_two q11EdgeS001G011082E2LogY
  have hBridge10 : (q11EdgeS001G011082E2LogY ^ 2) = N3.frac (123480275810903166509649) (3413720549776919800537681) := hBridge9.trans hBridge8
  have hInt11 : (11653487991969235577644530133481248030256700857761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39781751434763952033516016722261132684074786593202412732016957741701792241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15247378514336717655528442802325531557210103201 : Int) * (123480275810903166509649 : Int) * (39781751434763952033516016722261132684074786593202412732016957741701792241 : Int) = (1882750504343536856948839336922232764083582824174847920478206252286449 : Int) * 11653487991969235577644530133481248030256700857761 * 3413720549776919800537681 := rfl
  have hBridge15 : (q11EdgeS001G011082E2LogP2 * (q11EdgeS001G011082E2LogY ^ 2)) = N3.frac (1882750504343536856948839336922232764083582824174847920478206252286449) (39781751434763952033516016722261132684074786593202412732016957741701792241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39781751434763952033516016722261132684074786593202412732016957741701792241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39781751434763952033516016722261132684074786593202412732016957741701792241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1882750504343536856948839336922232764083582824174847920478206252286449 : Int) * 39781751434763952033516016722261132684074786593202412732016957741701792241 = (1882750504343536856948839336922232764083582824174847920478206252286449 : Int) * 39781751434763952033516016722261132684074786593202412732016957741701792241 := rfl
  have hBridge19 : (q11EdgeS001G011082E2LogP2 * (q11EdgeS001G011082E2LogY ^ 2)) = q11EdgeS001G011082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082E2LogY ^ 2) 2 q11EdgeS001G011082E2LogP2 q11EdgeS001G011082E2LogP3 q11EdgeS001G011082E2LogP2_exact hBridge19
theorem q11EdgeS001G011082E2LogP4_exact : (q11EdgeS001G011082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G011082E2LogP4 := by
  have hBridge1 : q11EdgeS001G011082E2LogP4 = N3.frac (232482551559456971288491042979657089265749193521774276032866458581230853097348571269070446401) (135803782378971166411000377559694627889630324185931714527405034048807777288685478252035233153933121) := rfl
  have hBridge2 : q11EdgeS001G011082E2LogP3 = N3.frac (1882750504343536856948839336922232764083582824174847920478206252286449) (39781751434763952033516016722261132684074786593202412732016957741701792241) := rfl
  have hBridge3 : q11EdgeS001G011082E2LogY = N3.frac (-351397603593) (1847625651959) := rfl
  have hInt4 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351397603593 : Int) * (-351397603593 : Int) * (3413720549776919800537681 : Int) = (123480275810903166509649 : Int) * 1847625651959 * 1847625651959 := rfl
  have hBridge8 : (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogY) = N3.frac (123480275810903166509649) (3413720549776919800537681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082E2LogY ^ 2) = (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogY) := pow_two q11EdgeS001G011082E2LogY
  have hBridge10 : (q11EdgeS001G011082E2LogY ^ 2) = N3.frac (123480275810903166509649) (3413720549776919800537681) := hBridge9.trans hBridge8
  have hInt11 : (39781751434763952033516016722261132684074786593202412732016957741701792241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (135803782378971166411000377559694627889630324185931714527405034048807777288685478252035233153933121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1882750504343536856948839336922232764083582824174847920478206252286449 : Int) * (123480275810903166509649 : Int) * (135803782378971166411000377559694627889630324185931714527405034048807777288685478252035233153933121 : Int) = (232482551559456971288491042979657089265749193521774276032866458581230853097348571269070446401 : Int) * 39781751434763952033516016722261132684074786593202412732016957741701792241 * 3413720549776919800537681 := rfl
  have hBridge15 : (q11EdgeS001G011082E2LogP3 * (q11EdgeS001G011082E2LogY ^ 2)) = N3.frac (232482551559456971288491042979657089265749193521774276032866458581230853097348571269070446401) (135803782378971166411000377559694627889630324185931714527405034048807777288685478252035233153933121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (135803782378971166411000377559694627889630324185931714527405034048807777288685478252035233153933121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (135803782378971166411000377559694627889630324185931714527405034048807777288685478252035233153933121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (232482551559456971288491042979657089265749193521774276032866458581230853097348571269070446401 : Int) * 135803782378971166411000377559694627889630324185931714527405034048807777288685478252035233153933121 = (232482551559456971288491042979657089265749193521774276032866458581230853097348571269070446401 : Int) * 135803782378971166411000377559694627889630324185931714527405034048807777288685478252035233153933121 := rfl
  have hBridge19 : (q11EdgeS001G011082E2LogP3 * (q11EdgeS001G011082E2LogY ^ 2)) = q11EdgeS001G011082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082E2LogY ^ 2) 3 q11EdgeS001G011082E2LogP3 q11EdgeS001G011082E2LogP4 q11EdgeS001G011082E2LogP3_exact hBridge19
theorem q11EdgeS001G011082E2LogP5_exact : (q11EdgeS001G011082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G011082E2LogP5 := by
  have hBridge1 : q11EdgeS001G011082E2LogP5 = N3.frac (28707009587784262883176373500499048863288437340576798368417520445474564903547528054148503413844705137314689503823249) (463596162644526623773863484849396752252375074054806971351797941181364342052403716988832355016420834896343074778135714432401) := rfl
  have hBridge2 : q11EdgeS001G011082E2LogP4 = N3.frac (232482551559456971288491042979657089265749193521774276032866458581230853097348571269070446401) (135803782378971166411000377559694627889630324185931714527405034048807777288685478252035233153933121) := rfl
  have hBridge3 : q11EdgeS001G011082E2LogY = N3.frac (-351397603593) (1847625651959) := rfl
  have hInt4 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351397603593 : Int) * (-351397603593 : Int) * (3413720549776919800537681 : Int) = (123480275810903166509649 : Int) * 1847625651959 * 1847625651959 := rfl
  have hBridge8 : (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogY) = N3.frac (123480275810903166509649) (3413720549776919800537681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082E2LogY ^ 2) = (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogY) := pow_two q11EdgeS001G011082E2LogY
  have hBridge10 : (q11EdgeS001G011082E2LogY ^ 2) = N3.frac (123480275810903166509649) (3413720549776919800537681) := hBridge9.trans hBridge8
  have hInt11 : (135803782378971166411000377559694627889630324185931714527405034048807777288685478252035233153933121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (463596162644526623773863484849396752252375074054806971351797941181364342052403716988832355016420834896343074778135714432401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (232482551559456971288491042979657089265749193521774276032866458581230853097348571269070446401 : Int) * (123480275810903166509649 : Int) * (463596162644526623773863484849396752252375074054806971351797941181364342052403716988832355016420834896343074778135714432401 : Int) = (28707009587784262883176373500499048863288437340576798368417520445474564903547528054148503413844705137314689503823249 : Int) * 135803782378971166411000377559694627889630324185931714527405034048807777288685478252035233153933121 * 3413720549776919800537681 := rfl
  have hBridge15 : (q11EdgeS001G011082E2LogP4 * (q11EdgeS001G011082E2LogY ^ 2)) = N3.frac (28707009587784262883176373500499048863288437340576798368417520445474564903547528054148503413844705137314689503823249) (463596162644526623773863484849396752252375074054806971351797941181364342052403716988832355016420834896343074778135714432401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (463596162644526623773863484849396752252375074054806971351797941181364342052403716988832355016420834896343074778135714432401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (463596162644526623773863484849396752252375074054806971351797941181364342052403716988832355016420834896343074778135714432401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28707009587784262883176373500499048863288437340576798368417520445474564903547528054148503413844705137314689503823249 : Int) * 463596162644526623773863484849396752252375074054806971351797941181364342052403716988832355016420834896343074778135714432401 = (28707009587784262883176373500499048863288437340576798368417520445474564903547528054148503413844705137314689503823249 : Int) * 463596162644526623773863484849396752252375074054806971351797941181364342052403716988832355016420834896343074778135714432401 := rfl
  have hBridge19 : (q11EdgeS001G011082E2LogP4 * (q11EdgeS001G011082E2LogY ^ 2)) = q11EdgeS001G011082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082E2LogY ^ 2) 4 q11EdgeS001G011082E2LogP4 q11EdgeS001G011082E2LogP5 q11EdgeS001G011082E2LogP4_exact hBridge19
theorem q11EdgeS001G011082E2LogP6_exact : (q11EdgeS001G011082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G011082E2LogP6 := by
  have hBridge1 : q11EdgeS001G011082E2LogP6 = N3.frac (3544749461605842397244023899693006392978430528519826485944181604706348230566073169971313751490917975366740866019194923398010909440349029601) (1582587747217343756166249651315072846891645871634164597539542043320824043586598820695579659956917754964541680565049557584598049527609887511527802081) := rfl
  have hBridge2 : q11EdgeS001G011082E2LogP5 = N3.frac (28707009587784262883176373500499048863288437340576798368417520445474564903547528054148503413844705137314689503823249) (463596162644526623773863484849396752252375074054806971351797941181364342052403716988832355016420834896343074778135714432401) := rfl
  have hBridge3 : q11EdgeS001G011082E2LogY = N3.frac (-351397603593) (1847625651959) := rfl
  have hInt4 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351397603593 : Int) * (-351397603593 : Int) * (3413720549776919800537681 : Int) = (123480275810903166509649 : Int) * 1847625651959 * 1847625651959 := rfl
  have hBridge8 : (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogY) = N3.frac (123480275810903166509649) (3413720549776919800537681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082E2LogY ^ 2) = (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogY) := pow_two q11EdgeS001G011082E2LogY
  have hBridge10 : (q11EdgeS001G011082E2LogY ^ 2) = N3.frac (123480275810903166509649) (3413720549776919800537681) := hBridge9.trans hBridge8
  have hInt11 : (463596162644526623773863484849396752252375074054806971351797941181364342052403716988832355016420834896343074778135714432401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1582587747217343756166249651315072846891645871634164597539542043320824043586598820695579659956917754964541680565049557584598049527609887511527802081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28707009587784262883176373500499048863288437340576798368417520445474564903547528054148503413844705137314689503823249 : Int) * (123480275810903166509649 : Int) * (1582587747217343756166249651315072846891645871634164597539542043320824043586598820695579659956917754964541680565049557584598049527609887511527802081 : Int) = (3544749461605842397244023899693006392978430528519826485944181604706348230566073169971313751490917975366740866019194923398010909440349029601 : Int) * 463596162644526623773863484849396752252375074054806971351797941181364342052403716988832355016420834896343074778135714432401 * 3413720549776919800537681 := rfl
  have hBridge15 : (q11EdgeS001G011082E2LogP5 * (q11EdgeS001G011082E2LogY ^ 2)) = N3.frac (3544749461605842397244023899693006392978430528519826485944181604706348230566073169971313751490917975366740866019194923398010909440349029601) (1582587747217343756166249651315072846891645871634164597539542043320824043586598820695579659956917754964541680565049557584598049527609887511527802081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1582587747217343756166249651315072846891645871634164597539542043320824043586598820695579659956917754964541680565049557584598049527609887511527802081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1582587747217343756166249651315072846891645871634164597539542043320824043586598820695579659956917754964541680565049557584598049527609887511527802081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3544749461605842397244023899693006392978430528519826485944181604706348230566073169971313751490917975366740866019194923398010909440349029601 : Int) * 1582587747217343756166249651315072846891645871634164597539542043320824043586598820695579659956917754964541680565049557584598049527609887511527802081 = (3544749461605842397244023899693006392978430528519826485944181604706348230566073169971313751490917975366740866019194923398010909440349029601 : Int) * 1582587747217343756166249651315072846891645871634164597539542043320824043586598820695579659956917754964541680565049557584598049527609887511527802081 := rfl
  have hBridge19 : (q11EdgeS001G011082E2LogP5 * (q11EdgeS001G011082E2LogY ^ 2)) = q11EdgeS001G011082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082E2LogY ^ 2) 5 q11EdgeS001G011082E2LogP5 q11EdgeS001G011082E2LogP6 q11EdgeS001G011082E2LogP5_exact hBridge19
def q11EdgeS001G011082E2LogPositive : QI := ⟨((-973815646661 : Rat) / 549755813888), ((-121726955711 : Rat) / 68719476736)⟩
theorem q11EdgeS001G011082E2LogPositive_exact : logPos q11EdgeS001G011082E2LogArgument q11EdgeS001G011082E2LogK = q11EdgeS001G011082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G011082E2LogArgument q11EdgeS001G011082E2LogK q11EdgeS001G011082E2LogDown q11EdgeS001G011082E2LogUp q11EdgeS001G011082E2LogY q11EdgeS001G011082E2LogH0 q11EdgeS001G011082E2LogP6 q11EdgeS001G011082E2LogPositive
    q11EdgeS001G011082E2LogDown_exact q11EdgeS001G011082E2LogUp_exact q11EdgeS001G011082E2LogY_exact q11EdgeS001G011082E2LogH0_exact q11EdgeS001G011082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082E2LogDown = N3.frac (748114024183) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G011082E2LogUp = N3.frac (93514253023) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G011082E2LogY = N3.frac (-351397603593) (1847625651959) := rfl
  have hBridge7 : q11EdgeS001G011082E2LogH0 = N3.frac (180684503022429212793999473503223918191871980940717655354523320216086234551210964728233094075365080893750135784954551303168972) (178484522618142750152937441667017749617164403511100683970442207354825271690175431040700456681322021435092083789582250056474385) := rfl
  have hBridge8 : q11EdgeS001G011082E2LogP6 = N3.frac (3544749461605842397244023899693006392978430528519826485944181604706348230566073169971313751490917975366740866019194923398010909440349029601) (1582587747217343756166249651315072846891645871634164597539542043320824043586598820695579659956917754964541680565049557584598049527609887511527802081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (748114024183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 748114024182 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G011082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1847625651959 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1847625651958 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-351397603593 : Int) * 1 < (0 : Int) * 1847625651959 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 351397603592 rfl
  have hBridge16 : q11EdgeS001G011082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G011082E2LogY) = N3.frac (351397603593) (1847625651959) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-351397603593) (1847625651959))
  have hInt18 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (178484522618142750152937441667017749617164403511100683970442207354825271690175431040700456681322021435092083789582250056474385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (329772582466936880353050287618965201423638403694084749914579104049490107451089686631658027139856637352035784112926760132847650154608570215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-351397603593 : Int) * (180684503022429212793999473503223918191871980940717655354523320216086234551210964728233094075365080893750135784954551303168972 : Int) * (329772582466936880353050287618965201423638403694084749914579104049490107451089686631658027139856637352035784112926760132847650154608570215 : Int) = (-63492101368473790905288870959136585412303691673209953889205179556766473750730450841686757767199015562656388365751383312352151987553316396 : Int) * 1847625651959 * 178484522618142750152937441667017749617164403511100683970442207354825271690175431040700456681322021435092083789582250056474385 := rfl
  have hBridge22 : (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogH0) = N3.frac (-63492101368473790905288870959136585412303691673209953889205179556766473750730450841686757767199015562656388365751383312352151987553316396) (329772582466936880353050287618965201423638403694084749914579104049490107451089686631658027139856637352035784112926760132847650154608570215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (329772582466936880353050287618965201423638403694084749914579104049490107451089686631658027139856637352035784112926760132847650154608570215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (329772582466936880353050287618965201423638403694084749914579104049490107451089686631658027139856637352035784112926760132847650154608570215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-63492101368473790905288870959136585412303691673209953889205179556766473750730450841686757767199015562656388365751383312352151987553316396 : Int) * (329772582466936880353050287618965201423638403694084749914579104049490107451089686631658027139856637352035784112926760132847650154608570215 : Int) = (-126984202736947581810577741918273170824607383346419907778410359113532947501460901683373515534398031125312776731502766624704303975106632792 : Int) * 1 * 329772582466936880353050287618965201423638403694084749914579104049490107451089686631658027139856637352035784112926760132847650154608570215 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogH0)) = N3.frac (-126984202736947581810577741918273170824607383346419907778410359113532947501460901683373515534398031125312776731502766624704303975106632792) (329772582466936880353050287618965201423638403694084749914579104049490107451089686631658027139856637352035784112926760132847650154608570215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1582587747217343756166249651315072846891645871634164597539542043320824043586598820695579659956917754964541680565049557584598049527609887511527802081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2924029718234769845558884938402967890461755390208624189267313215072928544932812278763050911097319692868503931481629208341387484555409990384501207448061941926679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (351397603593 : Int) * (3544749461605842397244023899693006392978430528519826485944181604706348230566073169971313751490917975366740866019194923398010909440349029601 : Int) * (2924029718234769845558884938402967890461755390208624189267313215072928544932812278763050911097319692868503931481629208341387484555409990384501207448061941926679 : Int) = (1245616466145869979919588345992541054874249309460099468548955713855403978695073945776212620827835307447600145633766581621212238120209189783294420956393 : Int) * 1847625651959 * 1582587747217343756166249651315072846891645871634164597539542043320824043586598820695579659956917754964541680565049557584598049527609887511527802081 := rfl
  have hBridge32 : ((-q11EdgeS001G011082E2LogY) * q11EdgeS001G011082E2LogP6) = N3.frac (1245616466145869979919588345992541054874249309460099468548955713855403978695073945776212620827835307447600145633766581621212238120209189783294420956393) (2924029718234769845558884938402967890461755390208624189267313215072928544932812278763050911097319692868503931481629208341387484555409990384501207448061941926679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1847625651959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-351397603593 : Int) * (-351397603593 : Int) * (3413720549776919800537681 : Int) = (123480275810903166509649 : Int) * 1847625651959 * 1847625651959 := rfl
  have hBridge37 : (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogY) = N3.frac (123480275810903166509649) (3413720549776919800537681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G011082E2LogY ^ 2) = (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogY) := pow_two q11EdgeS001G011082E2LogY
  have hBridge39 : (q11EdgeS001G011082E2LogY ^ 2) = N3.frac (123480275810903166509649) (3413720549776919800537681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3413720549776919800537681 - (123480275810903166509649 : Int) * 1) * (3413720549776919800537681 : Int) = (3290240273966016634028032 : Int) * 1 * 3413720549776919800537681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G011082E2LogY ^ 2)) = N3.frac (3290240273966016634028032) (3413720549776919800537681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2924029718234769845558884938402967890461755390208624189267313215072928544932812278763050911097319692868503931481629208341387484555409990384501207448061941926679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3413720549776919800537681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2818262420993494064405273977140208128358632088645817213870342404008976140210135971821678553411380111621838465713355710553450962401091524804025466521508944805888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3290240273966016634028032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1245616466145869979919588345992541054874249309460099468548955713855403978695073945776212620827835307447600145633766581621212238120209189783294420956393 : Int) * 3413720549776919800537681 * (2818262420993494064405273977140208128358632088645817213870342404008976140210135971821678553411380111621838465713355710553450962401091524804025466521508944805888 : Int) = (1245616466145869979919588345992541054874249309460099468548955713855403978695073945776212620827835307447600145633766581621212238120209189783294420956393 : Int) * 2924029718234769845558884938402967890461755390208624189267313215072928544932812278763050911097319692868503931481629208341387484555409990384501207448061941926679 * (3290240273966016634028032 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G011082E2LogY) * q11EdgeS001G011082E2LogP6) / ((1 : Rat) - (q11EdgeS001G011082E2LogY ^ 2))) = N3.frac (1245616466145869979919588345992541054874249309460099468548955713855403978695073945776212620827835307447600145633766581621212238120209189783294420956393) (2818262420993494064405273977140208128358632088645817213870342404008976140210135971821678553411380111621838465713355710553450962401091524804025466521508944805888) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2818262420993494064405273977140208128358632088645817213870342404008976140210135971821678553411380111621838465713355710553450962401091524804025466521508944805888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1409131210496747032202636988570104064179316044322908606935171202004488070105067985910839276705690055810919232856677855276725481200545762402012733260754472402944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1245616466145869979919588345992541054874249309460099468548955713855403978695073945776212620827835307447600145633766581621212238120209189783294420956393 : Int) * (1409131210496747032202636988570104064179316044322908606935171202004488070105067985910839276705690055810919232856677855276725481200545762402012733260754472402944 : Int) = (1245616466145869979919588345992541054874249309460099468548955713855403978695073945776212620827835307447600145633766581621212238120209189783294420956393 : Int) * 1 * 2818262420993494064405273977140208128358632088645817213870342404008976140210135971821678553411380111621838465713355710553450962401091524804025466521508944805888 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G011082E2LogY) * q11EdgeS001G011082E2LogP6) / ((1 : Rat) - (q11EdgeS001G011082E2LogY ^ 2)))) = N3.frac (1245616466145869979919588345992541054874249309460099468548955713855403978695073945776212620827835307447600145633766581621212238120209189783294420956393) (1409131210496747032202636988570104064179316044322908606935171202004488070105067985910839276705690055810919232856677855276725481200545762402012733260754472402944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G011082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G011082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G011082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G011082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((93514253023 : Int) * 1099511627776 - (748114024183 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G011082E2LogUp - q11EdgeS001G011082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (748114024183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (748114024183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (748114024183 : Int) = (1 : Int) * 1099511627776 * (748114024183 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G011082E2LogUp - q11EdgeS001G011082E2LogDown) / q11EdgeS001G011082E2LogDown) = N3.frac (1) (748114024183) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (329772582466936880353050287618965201423638403694084749914579104049490107451089686631658027139856637352035784112926760132847650154608570215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1409131210496747032202636988570104064179316044322908606935171202004488070105067985910839276705690055810919232856677855276725481200545762402012733260754472402944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (542515516041247607398015240599490064709036677064319813670040912771727906990451174575673121531690671487203904649820974281539310262210118524774902305390471875133440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-126984202736947581810577741918273170824607383346419907778410359113532947501460901683373515534398031125312776731502766624704303975106632792 : Int) * 1409131210496747032202636988570104064179316044322908606935171202004488070105067985910839276705690055810919232856677855276725481200545762402012733260754472402944 - (1245616466145869979919588345992541054874249309460099468548955713855403978695073945776212620827835307447600145633766581621212238120209189783294420956393 : Int) * 329772582466936880353050287618965201423638403694084749914579104049490107451089686631658027139856637352035784112926760132847650154608570215) * (542515516041247607398015240599490064709036677064319813670040912771727906990451174575673121531690671487203904649820974281539310262210118524774902305390471875133440 : Int) = (-208904269480847644899062169990600869066656755593329760791079961845545909343396584814433249735844803047559509044730974540693618818742567279795474299484377697423977 : Int) * 329772582466936880353050287618965201423638403694084749914579104049490107451089686631658027139856637352035784112926760132847650154608570215 * 1409131210496747032202636988570104064179316044322908606935171202004488070105067985910839276705690055810919232856677855276725481200545762402012733260754472402944 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082E2LogY) * q11EdgeS001G011082E2LogP6) / ((1 : Rat) - (q11EdgeS001G011082E2LogY ^ 2))))) = N3.frac (-208904269480847644899062169990600869066656755593329760791079961845545909343396584814433249735844803047559509044730974540693618818742567279795474299484377697423977) (542515516041247607398015240599490064709036677064319813670040912771727906990451174575673121531690671487203904649820974281539310262210118524774902305390471875133440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G011082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (542515516041247607398015240599490064709036677064319813670040912771727906990451174575673121531690671487203904649820974281539310262210118524774902305390471875133440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (51738311390042076816369556484173780890372913080627423636440364148304739665074460465972244408768717907638922181112382343439036394330036022641649466074988544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-208904269480847644899062169990600869066656755593329760791079961845545909343396584814433249735844803047559509044730974540693618818742567279795474299484377697423977 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 542515516041247607398015240599490064709036677064319813670040912771727906990451174575673121531690671487203904649820974281539310262210118524774902305390471875133440) * (51738311390042076816369556484173780890372913080627423636440364148304739665074460465972244408768717907638922181112382343439036394330036022641649466074988544000000000000000000000 : Int) = (-91647192973029782045935596578424894733615083907487339427670553598079929769156673788891955142709329984498977328099129431772247840719230116446450871922422332386519215227092880409 : Int) * 542515516041247607398015240599490064709036677064319813670040912771727906990451174575673121531690671487203904649820974281539310262210118524774902305390471875133440 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082E2LogY) * q11EdgeS001G011082E2LogP6) / ((1 : Rat) - (q11EdgeS001G011082E2LogY ^ 2))))) + ((q11EdgeS001G011082E2LogK : Rat) * L2.hi)) = N3.frac (-91647192973029782045935596578424894733615083907487339427670553598079929769156673788891955142709329984498977328099129431772247840719230116446450871922422332386519215227092880409) (51738311390042076816369556484173780890372913080627423636440364148304739665074460465972244408768717907638922181112382343439036394330036022641649466074988544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (329772582466936880353050287618965201423638403694084749914579104049490107451089686631658027139856637352035784112926760132847650154608570215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1409131210496747032202636988570104064179316044322908606935171202004488070105067985910839276705690055810919232856677855276725481200545762402012733260754472402944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (542515516041247607398015240599490064709036677064319813670040912771727906990451174575673121531690671487203904649820974281539310262210118524774902305390471875133440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-126984202736947581810577741918273170824607383346419907778410359113532947501460901683373515534398031125312776731502766624704303975106632792 : Int) * 1409131210496747032202636988570104064179316044322908606935171202004488070105067985910839276705690055810919232856677855276725481200545762402012733260754472402944 + (1245616466145869979919588345992541054874249309460099468548955713855403978695073945776212620827835307447600145633766581621212238120209189783294420956393 : Int) * 329772582466936880353050287618965201423638403694084749914579104049490107451089686631658027139856637352035784112926760132847650154608570215) * (542515516041247607398015240599490064709036677064319813670040912771727906990451174575673121531690671487203904649820974281539310262210118524774902305390471875133440 : Int) = (-208904268521722965966742285452517842652400143340157792506803371062850009674735521219226311488161085010126322310078862402693350970409143927234398166347673561001367 : Int) * 329772582466936880353050287618965201423638403694084749914579104049490107451089686631658027139856637352035784112926760132847650154608570215 * 1409131210496747032202636988570104064179316044322908606935171202004488070105067985910839276705690055810919232856677855276725481200545762402012733260754472402944 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082E2LogY) * q11EdgeS001G011082E2LogP6) / ((1 : Rat) - (q11EdgeS001G011082E2LogY ^ 2))))) = N3.frac (-208904268521722965966742285452517842652400143340157792506803371062850009674735521219226311488161085010126322310078862402693350970409143927234398166347673561001367) (542515516041247607398015240599490064709036677064319813670040912771727906990451174575673121531690671487203904649820974281539310262210118524774902305390471875133440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (542515516041247607398015240599490064709036677064319813670040912771727906990451174575673121531690671487203904649820974281539310262210118524774902305390471875133440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (748114024183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (542515516041247607398015240599490064709036677064319813670040912771727906990451174575673121531690671487203904649820974281539310262210118524774902305390471875133440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-208904268521722965966742285452517842652400143340157792506803371062850009674735521219226311488161085010126322310078862402693350970409143927234398166347673561001367 : Int) * 748114024183 + (1 : Int) * 542515516041247607398015240599490064709036677064319813670040912771727906990451174575673121531690671487203904649820974281539310262210118524774902305390471875133440) * (542515516041247607398015240599490064709036677064319813670040912771727906990451174575673121531690671487203904649820974281539310262210118524774902305390471875133440 : Int) = (-208904268520997788388854051518482583301786716524425783759183152393007856179440780136613597952854404882217681196194433228018541725934869483578977672137244280417687 : Int) * 542515516041247607398015240599490064709036677064319813670040912771727906990451174575673121531690671487203904649820974281539310262210118524774902305390471875133440 * 748114024183 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082E2LogY) * q11EdgeS001G011082E2LogP6) / ((1 : Rat) - (q11EdgeS001G011082E2LogY ^ 2))))) + ((q11EdgeS001G011082E2LogUp - q11EdgeS001G011082E2LogDown) / q11EdgeS001G011082E2LogDown)) = N3.frac (-208904268520997788388854051518482583301786716524425783759183152393007856179440780136613597952854404882217681196194433228018541725934869483578977672137244280417687) (542515516041247607398015240599490064709036677064319813670040912771727906990451174575673121531690671487203904649820974281539310262210118524774902305390471875133440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G011082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (542515516041247607398015240599490064709036677064319813670040912771727906990451174575673121531690671487203904649820974281539310262210118524774902305390471875133440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (51738311390042076816369556484173780890372913080627423636440364148304739665074460465972244408768717907638922181112382343439036394330036022641649466074988544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-208904268520997788388854051518482583301786716524425783759183152393007856179440780136613597952854404882217681196194433228018541725934869483578977672137244280417687 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 542515516041247607398015240599490064709036677064319813670040912771727906990451174575673121531690671487203904649820974281539310262210118524774902305390471875133440) * (51738311390042076816369556484173780890372913080627423636440364148304739665074460465972244408768717907638922181112382343439036394330036022641649466074988544000000000000000000000 : Int) = (-91647192881491366469831132094763168642262042301528118812158193711274710806363715862774715419792602869393045655850296475873058377856515373330112595262308649252836982884298372071 : Int) * 542515516041247607398015240599490064709036677064319813670040912771727906990451174575673121531690671487203904649820974281539310262210118524774902305390471875133440 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082E2LogY) * q11EdgeS001G011082E2LogP6) / ((1 : Rat) - (q11EdgeS001G011082E2LogY ^ 2))))) + ((q11EdgeS001G011082E2LogUp - q11EdgeS001G011082E2LogDown) / q11EdgeS001G011082E2LogDown)) + ((q11EdgeS001G011082E2LogK : Rat) * L2.lo)) = N3.frac (-91647192881491366469831132094763168642262042301528118812158193711274710806363715862774715419792602869393045655850296475873058377856515373330112595262308649252836982884298372071) (51738311390042076816369556484173780890372913080627423636440364148304739665074460465972244408768717907638922181112382343439036394330036022641649466074988544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (51738311390042076816369556484173780890372913080627423636440364148304739665074460465972244408768717907638922181112382343439036394330036022641649466074988544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1947631293322 : Int) * 51738311390042076816369556484173780890372913080627423636440364148304739665074460465972244408768717907638922181112382343439036394330036022641649466074988544000000000000000000000 ≤ (-91647192973029782045935596578424894733615083907487339427670553598079929769156673788891955142709329984498977328099129431772247840719230116446450871922422332386519215227092880409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6849138011564197173300049401074589950853192031664151999483879030270234374454163653791505951780341160429318764313478098733766568845397629563627911817438034957021565159909359616 rfl
  have hInt115 : (-91647192973029782045935596578424894733615083907487339427670553598079929769156673788891955142709329984498977328099129431772247840719230116446450871922422332386519215227092880409 : Int) * 1099511627776 < ((-1947631293322 : Int)+1) * 51738311390042076816369556484173780890372913080627423636440364148304739665074460465972244408768717907638922181112382343439036394330036022641649466074988544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44889173378477879643069507083099190939519721048963271636956485118034505290620296812180738456988376747209603416798904244705269825484638393078021554257550509042978434840090640383 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082E2LogY) * q11EdgeS001G011082E2LogP6) / ((1 : Rat) - (q11EdgeS001G011082E2LogY ^ 2))))) + ((q11EdgeS001G011082E2LogK : Rat) * L2.hi))) = N3.frac (-1947631293322) 1099511627776 := root129_rdn_cert (-1947631293322 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (51738311390042076816369556484173780890372913080627423636440364148304739665074460465972244408768717907638922181112382343439036394330036022641649466074988544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1947631291376 : Int)-1) * 51738311390042076816369556484173780890372913080627423636440364148304739665074460465972244408768717907638922181112382343439036394330036022641649466074988544000000000000000000000 < (-91647192881491366469831132094763168642262042301528118812158193711274710806363715862774715419792602869393045655850296475873058377856515373330112595262308649252836982884298372071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23385798498297342786196499336503612632413091049616634511309016610139134419675948497953971725143462430073726357761248181018567619124123102771640831490347850912445452547893755903 rfl
  have hInt119 : (-91647192881491366469831132094763168642262042301528118812158193711274710806363715862774715419792602869393045655850296475873058377856515373330112595262308649252836982884298372071 : Int) * 1099511627776 ≤ (-1947631291376 : Int) * 51738311390042076816369556484173780890372913080627423636440364148304739665074460465972244408768717907638922181112382343439036394330036022641649466074988544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28352512891744734030173057147670168257959822031010789125131347538165605245398511968018272683625255477565195823351134162420468775205912919870008634584640693087554547452106244096 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082E2LogY) * q11EdgeS001G011082E2LogP6) / ((1 : Rat) - (q11EdgeS001G011082E2LogY ^ 2))))) + ((q11EdgeS001G011082E2LogUp - q11EdgeS001G011082E2LogDown) / q11EdgeS001G011082E2LogDown)) + ((q11EdgeS001G011082E2LogK : Rat) * L2.lo))) = N3.frac (-1947631291376) 1099511627776 := root129_rup_cert (-1947631291376 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G011082E2LogPositive.lo = N3.frac (-973815646661) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G011082E2LogPositive.hi = N3.frac (-121726955711) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1947631293322 : Int) * 549755813888 = (-973815646661 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082E2LogY) * q11EdgeS001G011082E2LogP6) / ((1 : Rat) - (q11EdgeS001G011082E2LogY ^ 2))))) + ((q11EdgeS001G011082E2LogK : Rat) * L2.hi))) = q11EdgeS001G011082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1947631291376 : Int) * 68719476736 = (-121726955711 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G011082E2LogY * q11EdgeS001G011082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082E2LogY) * q11EdgeS001G011082E2LogP6) / ((1 : Rat) - (q11EdgeS001G011082E2LogY ^ 2))))) + ((q11EdgeS001G011082E2LogUp - q11EdgeS001G011082E2LogDown) / q11EdgeS001G011082E2LogDown)) + ((q11EdgeS001G011082E2LogK : Rat) * L2.lo))) = q11EdgeS001G011082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G011082E2LogValue : QI := ⟨((-973815646661 : Rat) / 549755813888), ((-121726955711 : Rat) / 68719476736)⟩
theorem q11EdgeS001G011082E2LogValue_exact : logI q11EdgeS001G011082E2LogArgument = q11EdgeS001G011082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G011082E2LogArgument q11EdgeS001G011082E2LogK q11EdgeS001G011082E2LogPositive q11EdgeS001G011082E2LogValue q11EdgeS001G011082E2LogK_exact q11EdgeS001G011082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082E2LogArgument = N3.frac (4265830113858516144588766395369435939931841) (25078154723405459334410359353144696025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25078154723405459334410359353144696025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25078154723405459334410359353144696024999999 rfl
  have hInt7 : (0 : Int) * 25078154723405459334410359353144696025000000 < (4265830113858516144588766395369435939931841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4265830113858516144588766395369435939931840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G011082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G011082E2LogPositive.lo = N3.frac (-973815646661) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G011082E2LogPositive.hi = N3.frac (-121726955711) (68719476736) := rfl
  have hBridge11 : q11EdgeS001G011082E2LogValue.lo = N3.frac (-973815646661) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G011082E2LogValue.hi = N3.frac (-121726955711) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-973815646661 : Int) * 549755813888 = (-973815646661 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G011082E2LogPositive.lo = q11EdgeS001G011082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-121726955711 : Int) * 68719476736 = (-121726955711 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS001G011082E2LogPositive.hi = q11EdgeS001G011082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G011082E2AtanMagnitude : Rat := ((2015208284651394994529 : Rat) / 452510423450000000000)
def q11EdgeS001G011082E2AtanReduced : Rat := ((452510423450000000000 : Rat) / 2015208284651394994529)
def q11EdgeS001G011082E2AtanRatio : Rat := ((-205166590851394994529 : Rat) / 8513343562055579978116)
def q11EdgeS001G011082E2AtanDown : Rat := ((-13248792947 : Rat) / 549755813888)
def q11EdgeS001G011082E2AtanUp : Rat := ((-26497585893 : Rat) / 1099511627776)
def q11EdgeS001G011082E2AtanIndex : Nat := 1
theorem q11EdgeS001G011082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G011082E2AtanArgument = q11EdgeS001G011082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G011082E2AtanArgument = N3.frac (2015208284651394994529) (452510423450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt5 : (0 : Int) * 452510423450000000000 ≤ (2015208284651394994529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2015208284651394994529 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G011082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G011082E2AtanMagnitude = N3.frac (2015208284651394994529) (452510423450000000000) := rfl
  have hInt8 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2015208284651394994529 : Int) * 452510423450000000000 = (2015208284651394994529 : Int) * 452510423450000000000 := rfl
  have hBridge11 : q11EdgeS001G011082E2AtanArgument = q11EdgeS001G011082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G011082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G011082E2AtanMagnitude = q11EdgeS001G011082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G011082E2AtanMagnitude = N3.frac (2015208284651394994529) (452510423450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt5 : (1 : Int) * 452510423450000000000 < (2015208284651394994529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562697861201394994528 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G011082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (452510423450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2015208284651394994529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2015208284651394994529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 452510423450000000000 * (2015208284651394994529 : Int) = (452510423450000000000 : Int) * 1 * (2015208284651394994529 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G011082E2AtanMagnitude) = N3.frac (452510423450000000000) (2015208284651394994529) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G011082E2AtanReduced = N3.frac (452510423450000000000) (2015208284651394994529) := rfl
  have hInt14 : (2015208284651394994529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2015208284651394994529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (452510423450000000000 : Int) * 2015208284651394994529 = (452510423450000000000 : Int) * 2015208284651394994529 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G011082E2AtanMagnitude) = q11EdgeS001G011082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G011082E2AtanIndex_exact : atIdx q11EdgeS001G011082E2AtanReduced = q11EdgeS001G011082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G011082E2AtanReduced = N3.frac (452510423450000000000) (2015208284651394994529) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2015208284651394994529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2015208284651394994528 rfl
  have hInt12 : (1 : Int) * 2015208284651394994529 ≤ (452510423450000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1604875102948605005471 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G011082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2015208284651394994529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2015208284651394994528 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (452510423450000000000 : Int) * 8 < (3 : Int) * 2015208284651394994529 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2425541466354184983586 rfl
  have hBridge25 : q11EdgeS001G011082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G011082E2AtanIndex]
theorem q11EdgeS001G011082E2AtanRatio_exact : (q11EdgeS001G011082E2AtanReduced - (q11EdgeS001G011082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G011082E2AtanReduced * ((q11EdgeS001G011082E2AtanIndex : Rat) / 4)) = q11EdgeS001G011082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G011082E2AtanReduced = N3.frac (452510423450000000000) (2015208284651394994529) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G011082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G011082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G011082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G011082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2015208284651394994529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8060833138605579978116 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((452510423450000000000 : Int) * 4 - (1 : Int) * 2015208284651394994529) * (8060833138605579978116 : Int) = (-205166590851394994529 : Int) * 2015208284651394994529 * 4 := rfl
  have hBridge16 : (q11EdgeS001G011082E2AtanReduced - ((q11EdgeS001G011082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-205166590851394994529) (8060833138605579978116) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2015208284651394994529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2015208284651394994529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (452510423450000000000 : Int) * (1 : Int) * (2015208284651394994529 : Int) = (113127605862500000000 : Int) * 2015208284651394994529 * 4 := rfl
  have hBridge22 : (q11EdgeS001G011082E2AtanReduced * ((q11EdgeS001G011082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (113127605862500000000) (2015208284651394994529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2015208284651394994529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2015208284651394994529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2015208284651394994529 + (113127605862500000000 : Int) * 1) * (2015208284651394994529 : Int) = (2128335890513894994529 : Int) * 1 * 2015208284651394994529 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G011082E2AtanReduced * ((q11EdgeS001G011082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2128335890513894994529) (2015208284651394994529) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8060833138605579978116 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2015208284651394994529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8513343562055579978116 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2128335890513894994529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-205166590851394994529 : Int) * 2015208284651394994529 * (8513343562055579978116 : Int) = (-205166590851394994529 : Int) * 8060833138605579978116 * (2128335890513894994529 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G011082E2AtanReduced - ((q11EdgeS001G011082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G011082E2AtanReduced * ((q11EdgeS001G011082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-205166590851394994529) (8513343562055579978116) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G011082E2AtanRatio = N3.frac (-205166590851394994529) (8513343562055579978116) := rfl
  have hInt35 : (8513343562055579978116 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8513343562055579978116 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-205166590851394994529 : Int) * 8513343562055579978116 = (-205166590851394994529 : Int) * 8513343562055579978116 := rfl
  have hBridge38 : ((q11EdgeS001G011082E2AtanReduced - ((q11EdgeS001G011082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G011082E2AtanReduced * ((q11EdgeS001G011082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G011082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G011082E2AtanDown_exact : rdn q11EdgeS001G011082E2AtanRatio = q11EdgeS001G011082E2AtanDown := by
  have hBridge1 : q11EdgeS001G011082E2AtanRatio = N3.frac (-205166590851394994529) (8513343562055579978116) := rfl
  have hInt2 : 0 < (8513343562055579978116 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-26497585894 : Int) * 8513343562055579978116 ≤ (-205166590851394994529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8429749517195945858200 rfl
  have hInt4 : (-205166590851394994529 : Int) * 1099511627776 < ((-26497585894 : Int)+1) * 8513343562055579978116 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83594044859634119915 rfl
  have hBridge5 : (rdn q11EdgeS001G011082E2AtanRatio) = N3.frac (-26497585894) 1099511627776 := root129_rdn_cert (-26497585894 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G011082E2AtanDown = N3.frac (-13248792947) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-26497585894 : Int) * 549755813888 = (-13248792947 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G011082E2AtanRatio) = q11EdgeS001G011082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G011082E2AtanUp_exact : rup q11EdgeS001G011082E2AtanRatio = q11EdgeS001G011082E2AtanUp := by
  have hBridge1 : q11EdgeS001G011082E2AtanRatio = N3.frac (-205166590851394994529) (8513343562055579978116) := rfl
  have hInt2 : 0 < (8513343562055579978116 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-26497585893 : Int)-1) * 8513343562055579978116 < (-205166590851394994529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8429749517195945858199 rfl
  have hInt4 : (-205166590851394994529 : Int) * 1099511627776 ≤ (-26497585893 : Int) * 8513343562055579978116 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83594044859634119916 rfl
  have hBridge5 : (rup q11EdgeS001G011082E2AtanRatio) = N3.frac (-26497585893) 1099511627776 := root129_rup_cert (-26497585893 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G011082E2AtanUp = N3.frac (-26497585893) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-26497585893 : Int) * 1099511627776 = (-26497585893 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G011082E2AtanRatio) = q11EdgeS001G011082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G011082E2AtanH0 : Rat := ((8736097900545023390387302927114415785910720656544858639221103562242200894640242895751540490619309094937689561367844094637 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G011082E2AtanH1 : Rat := ((9633615965449568566991280783086571781934062213947668324252983048507523741055220017067642536379547 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G011082E2AtanH2 : Rat := ((19123707808202288697724300432613441826424942588995438092317409339151372637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G011082E2AtanH3 : Rat := ((9038958407180463699399159345813618648369190310575 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G011082E2AtanH4 : Rat := ((3322966229309257937938703 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G011082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G011082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G011082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G011082E2AtanP1 : Rat := ((175530514552476944809 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G011082E2AtanP2 : Rat := ((30810961539057320496177578197486832046481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G011082E2AtanP3 : Rat := ((5408263932807308439882778289934181502626696032281935959667129 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G011082E2AtanP4 : Rat := ((949315350961269447727250802353145501042906498937486644272500837790994878544483361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G011082E2AtanP5 : Rat := ((166633812026796865011426190912546291331808648119665990291720454031797016918942475211599746086615823049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G011082E2AtanP6 : Rat := ((29249318766904374859486187183913310397434051295871386377582310186427873815230211057741783296978007455617680990228483102641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G011082E2AtanH6_exact : hsum (-q11EdgeS001G011082E2AtanDown ^ 2) 6 0 = q11EdgeS001G011082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G011082E2AtanDown = N3.frac (-13248792947) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13248792947 : Int) * (-13248792947 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (175530514552476944809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanDown) = N3.frac (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082E2AtanDown ^ 2) = (q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanDown) := pow_two q11EdgeS001G011082E2AtanDown
  have hBridge8 : (q11EdgeS001G011082E2AtanDown ^ 2) = N3.frac (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082E2AtanDown ^ 2)) = N3.frac (-175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G011082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G011082E2AtanH5_exact : hsum (-q11EdgeS001G011082E2AtanDown ^ 2) 5 1 = q11EdgeS001G011082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G011082E2AtanDown = N3.frac (-13248792947) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13248792947 : Int) * (-13248792947 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (175530514552476944809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanDown) = N3.frac (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082E2AtanDown ^ 2) = (q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanDown) := pow_two q11EdgeS001G011082E2AtanDown
  have hBridge8 : (q11EdgeS001G011082E2AtanDown ^ 2) = N3.frac (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082E2AtanDown ^ 2)) = N3.frac (-175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-175530514552476944809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G011082E2AtanDown ^ 2)) * q11EdgeS001G011082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G011082E2AtanDown ^ 2)) * q11EdgeS001G011082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G011082E2AtanDown ^ 2)) * q11EdgeS001G011082E2AtanH6)) = q11EdgeS001G011082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082E2AtanDown ^ 2) 5 0 q11EdgeS001G011082E2AtanH6 q11EdgeS001G011082E2AtanH5 q11EdgeS001G011082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4fdf7c01e9e3b797 : q11EdgeS001G011082E2AtanH4 = N3.frac (3322966229309257937938703) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G011082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082E2AtanH4_exact : hsum (-q11EdgeS001G011082E2AtanDown ^ 2) 4 2 = q11EdgeS001G011082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G011082E2AtanDown = N3.frac (-13248792947) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13248792947 : Int) * (-13248792947 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (175530514552476944809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanDown) = N3.frac (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082E2AtanDown ^ 2) = (q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanDown) := pow_two q11EdgeS001G011082E2AtanDown
  have hBridge8 : (q11EdgeS001G011082E2AtanDown ^ 2) = N3.frac (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082E2AtanDown ^ 2)) = N3.frac (-175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082E2AtanH4 = N3.frac (3322966229309257937938703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4fdf7c01e9e3b797
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-175530514552476944809 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-175530514552476944809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G011082E2AtanDown ^ 2)) * q11EdgeS001G011082E2AtanH5) = N3.frac (-175530514552476944809) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-175530514552476944809 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322966229309257937938703 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G011082E2AtanDown ^ 2)) * q11EdgeS001G011082E2AtanH5)) = N3.frac (3322966229309257937938703) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322966229309257937938703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322966229309257937938703 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G011082E2AtanDown ^ 2)) * q11EdgeS001G011082E2AtanH5)) = q11EdgeS001G011082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082E2AtanDown ^ 2) 4 1 q11EdgeS001G011082E2AtanH5 q11EdgeS001G011082E2AtanH4 q11EdgeS001G011082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ac6411752aaa1cc3 : q11EdgeS001G011082E2AtanH3 = N3.frac (9038958407180463699399159345813618648369190310575) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G011082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082E2AtanH3_exact : hsum (-q11EdgeS001G011082E2AtanDown ^ 2) 3 3 = q11EdgeS001G011082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G011082E2AtanDown = N3.frac (-13248792947) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13248792947 : Int) * (-13248792947 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (175530514552476944809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanDown) = N3.frac (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082E2AtanDown ^ 2) = (q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanDown) := pow_two q11EdgeS001G011082E2AtanDown
  have hBridge8 : (q11EdgeS001G011082E2AtanDown ^ 2) = N3.frac (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082E2AtanDown ^ 2)) = N3.frac (-175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082E2AtanH3 = N3.frac (9038958407180463699399159345813618648369190310575) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ac6411752aaa1cc3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082E2AtanH4 = N3.frac (3322966229309257937938703) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4fdf7c01e9e3b797
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-175530514552476944809 : Int) * (3322966229309257937938703 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-583281972071158140877222374054647964556042727 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082E2AtanDown ^ 2)) * q11EdgeS001G011082E2AtanH4) = N3.frac (-583281972071158140877222374054647964556042727) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-583281972071158140877222374054647964556042727 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9038958407180463699399159345813618648369190310575 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G011082E2AtanDown ^ 2)) * q11EdgeS001G011082E2AtanH4)) = N3.frac (9038958407180463699399159345813618648369190310575) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9038958407180463699399159345813618648369190310575 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9038958407180463699399159345813618648369190310575 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G011082E2AtanDown ^ 2)) * q11EdgeS001G011082E2AtanH4)) = q11EdgeS001G011082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082E2AtanDown ^ 2) 3 2 q11EdgeS001G011082E2AtanH4 q11EdgeS001G011082E2AtanH3 q11EdgeS001G011082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d7b2839351abec1f : q11EdgeS001G011082E2AtanH2 = N3.frac (19123707808202288697724300432613441826424942588995438092317409339151372637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G011082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082E2AtanH2_exact : hsum (-q11EdgeS001G011082E2AtanDown ^ 2) 2 4 = q11EdgeS001G011082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G011082E2AtanDown = N3.frac (-13248792947) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13248792947 : Int) * (-13248792947 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (175530514552476944809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanDown) = N3.frac (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082E2AtanDown ^ 2) = (q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanDown) := pow_two q11EdgeS001G011082E2AtanDown
  have hBridge8 : (q11EdgeS001G011082E2AtanDown ^ 2) = N3.frac (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082E2AtanDown ^ 2)) = N3.frac (-175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082E2AtanH2 = N3.frac (19123707808202288697724300432613441826424942588995438092317409339151372637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d7b2839351abec1f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082E2AtanH3 = N3.frac (9038958407180463699399159345813618648369190310575) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ac6411752aaa1cc3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-175530514552476944809 : Int) * (9038958407180463699399159345813618648369190310575 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1586613020230824208968563523694545553906296372174687718621561844055175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082E2AtanDown ^ 2)) * q11EdgeS001G011082E2AtanH3) = N3.frac (-1586613020230824208968563523694545553906296372174687718621561844055175) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1586613020230824208968563523694545553906296372174687718621561844055175 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19123707808202288697724300432613441826424942588995438092317409339151372637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G011082E2AtanDown ^ 2)) * q11EdgeS001G011082E2AtanH3)) = N3.frac (19123707808202288697724300432613441826424942588995438092317409339151372637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19123707808202288697724300432613441826424942588995438092317409339151372637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19123707808202288697724300432613441826424942588995438092317409339151372637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G011082E2AtanDown ^ 2)) * q11EdgeS001G011082E2AtanH3)) = q11EdgeS001G011082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082E2AtanDown ^ 2) 2 3 q11EdgeS001G011082E2AtanH3 q11EdgeS001G011082E2AtanH2 q11EdgeS001G011082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6ad7e7e7218e08d9 : q11EdgeS001G011082E2AtanH1 = N3.frac (9633615965449568566991280783086571781934062213947668324252983048507523741055220017067642536379547) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G011082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082E2AtanH1_exact : hsum (-q11EdgeS001G011082E2AtanDown ^ 2) 1 5 = q11EdgeS001G011082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G011082E2AtanDown = N3.frac (-13248792947) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13248792947 : Int) * (-13248792947 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (175530514552476944809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanDown) = N3.frac (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082E2AtanDown ^ 2) = (q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanDown) := pow_two q11EdgeS001G011082E2AtanDown
  have hBridge8 : (q11EdgeS001G011082E2AtanDown ^ 2) = N3.frac (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082E2AtanDown ^ 2)) = N3.frac (-175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082E2AtanH1 = N3.frac (9633615965449568566991280783086571781934062213947668324252983048507523741055220017067642536379547) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6ad7e7e7218e08d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082E2AtanH2 = N3.frac (19123707808202288697724300432613441826424942588995438092317409339151372637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d7b2839351abec1f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-175530514552476944809 : Int) * (19123707808202288697724300432613441826424942588995438092317409339151372637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-3356794271724968814383555295587172621108580278636165156521080534131662369154339481268441791333 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082E2AtanDown ^ 2)) * q11EdgeS001G011082E2AtanH2) = N3.frac (-3356794271724968814383555295587172621108580278636165156521080534131662369154339481268441791333) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-3356794271724968814383555295587172621108580278636165156521080534131662369154339481268441791333 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9633615965449568566991280783086571781934062213947668324252983048507523741055220017067642536379547 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G011082E2AtanDown ^ 2)) * q11EdgeS001G011082E2AtanH2)) = N3.frac (9633615965449568566991280783086571781934062213947668324252983048507523741055220017067642536379547) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9633615965449568566991280783086571781934062213947668324252983048507523741055220017067642536379547 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9633615965449568566991280783086571781934062213947668324252983048507523741055220017067642536379547 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G011082E2AtanDown ^ 2)) * q11EdgeS001G011082E2AtanH2)) = q11EdgeS001G011082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082E2AtanDown ^ 2) 1 4 q11EdgeS001G011082E2AtanH2 q11EdgeS001G011082E2AtanH1 q11EdgeS001G011082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_612c9f1061c9a6ad : q11EdgeS001G011082E2AtanH0 = N3.frac (8736097900545023390387302927114415785910720656544858639221103562242200894640242895751540490619309094937689561367844094637) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G011082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082E2AtanH0_exact : hsum (-q11EdgeS001G011082E2AtanDown ^ 2) 0 6 = q11EdgeS001G011082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G011082E2AtanDown = N3.frac (-13248792947) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-13248792947 : Int) * (-13248792947 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (175530514552476944809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanDown) = N3.frac (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082E2AtanDown ^ 2) = (q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanDown) := pow_two q11EdgeS001G011082E2AtanDown
  have hBridge8 : (q11EdgeS001G011082E2AtanDown ^ 2) = N3.frac (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082E2AtanDown ^ 2)) = N3.frac (-175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082E2AtanH0 = N3.frac (8736097900545023390387302927114415785910720656544858639221103562242200894640242895751540490619309094937689561367844094637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_612c9f1061c9a6ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082E2AtanH1 = N3.frac (9633615965449568566991280783086571781934062213947668324252983048507523741055220017067642536379547) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6ad7e7e7218e08d9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-175530514552476944809 : Int) * (9633615965449568566991280783086571781934062213947668324252983048507523741055220017067642536379547 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-1690993567416319727697005493432011503762324073558813863109983083330365406978529435687194063969797567588261762595421523 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082E2AtanDown ^ 2)) * q11EdgeS001G011082E2AtanH1) = N3.frac (-1690993567416319727697005493432011503762324073558813863109983083330365406978529435687194063969797567588261762595421523) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-1690993567416319727697005493432011503762324073558813863109983083330365406978529435687194063969797567588261762595421523 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736097900545023390387302927114415785910720656544858639221103562242200894640242895751540490619309094937689561367844094637 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G011082E2AtanDown ^ 2)) * q11EdgeS001G011082E2AtanH1)) = N3.frac (8736097900545023390387302927114415785910720656544858639221103562242200894640242895751540490619309094937689561367844094637) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736097900545023390387302927114415785910720656544858639221103562242200894640242895751540490619309094937689561367844094637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736097900545023390387302927114415785910720656544858639221103562242200894640242895751540490619309094937689561367844094637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G011082E2AtanDown ^ 2)) * q11EdgeS001G011082E2AtanH1)) = q11EdgeS001G011082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082E2AtanDown ^ 2) 0 5 q11EdgeS001G011082E2AtanH1 q11EdgeS001G011082E2AtanH0 q11EdgeS001G011082E2AtanH1_exact hBridge33
theorem q11EdgeS001G011082E2AtanP0_exact : (q11EdgeS001G011082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G011082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G011082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G011082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0b71c8f6ce4a2524 : q11EdgeS001G011082E2AtanP1 = N3.frac (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G011082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082E2AtanP1_exact : (q11EdgeS001G011082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G011082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G011082E2AtanP1 = N3.frac (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0b71c8f6ce4a2524
  have hBridge2 : q11EdgeS001G011082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G011082E2AtanDown = N3.frac (-13248792947) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13248792947 : Int) * (-13248792947 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (175530514552476944809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanDown) = N3.frac (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082E2AtanDown ^ 2) = (q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanDown) := pow_two q11EdgeS001G011082E2AtanDown
  have hBridge10 : (q11EdgeS001G011082E2AtanDown ^ 2) = N3.frac (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (175530514552476944809 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (175530514552476944809 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082E2AtanP0 * (q11EdgeS001G011082E2AtanDown ^ 2)) = N3.frac (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (175530514552476944809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (175530514552476944809 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082E2AtanP0 * (q11EdgeS001G011082E2AtanDown ^ 2)) = q11EdgeS001G011082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082E2AtanDown ^ 2) 0 q11EdgeS001G011082E2AtanP0 q11EdgeS001G011082E2AtanP1 q11EdgeS001G011082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c4f0cc1c10ceed31 : q11EdgeS001G011082E2AtanP2 = N3.frac (30810961539057320496177578197486832046481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G011082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082E2AtanP2_exact : (q11EdgeS001G011082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G011082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G011082E2AtanP2 = N3.frac (30810961539057320496177578197486832046481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c4f0cc1c10ceed31
  have hBridge2 : q11EdgeS001G011082E2AtanP1 = N3.frac (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0b71c8f6ce4a2524
  have hBridge3 : q11EdgeS001G011082E2AtanDown = N3.frac (-13248792947) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13248792947 : Int) * (-13248792947 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (175530514552476944809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanDown) = N3.frac (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082E2AtanDown ^ 2) = (q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanDown) := pow_two q11EdgeS001G011082E2AtanDown
  have hBridge10 : (q11EdgeS001G011082E2AtanDown ^ 2) = N3.frac (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (175530514552476944809 : Int) * (175530514552476944809 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (30810961539057320496177578197486832046481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082E2AtanP1 * (q11EdgeS001G011082E2AtanDown ^ 2)) = N3.frac (30810961539057320496177578197486832046481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30810961539057320496177578197486832046481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (30810961539057320496177578197486832046481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082E2AtanP1 * (q11EdgeS001G011082E2AtanDown ^ 2)) = q11EdgeS001G011082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082E2AtanDown ^ 2) 1 q11EdgeS001G011082E2AtanP1 q11EdgeS001G011082E2AtanP2 q11EdgeS001G011082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2adbc93f626acb71 : q11EdgeS001G011082E2AtanP3 = N3.frac (5408263932807308439882778289934181502626696032281935959667129) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G011082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082E2AtanP3_exact : (q11EdgeS001G011082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G011082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G011082E2AtanP3 = N3.frac (5408263932807308439882778289934181502626696032281935959667129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2adbc93f626acb71
  have hBridge2 : q11EdgeS001G011082E2AtanP2 = N3.frac (30810961539057320496177578197486832046481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c4f0cc1c10ceed31
  have hBridge3 : q11EdgeS001G011082E2AtanDown = N3.frac (-13248792947) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13248792947 : Int) * (-13248792947 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (175530514552476944809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanDown) = N3.frac (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082E2AtanDown ^ 2) = (q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanDown) := pow_two q11EdgeS001G011082E2AtanDown
  have hBridge10 : (q11EdgeS001G011082E2AtanDown ^ 2) = N3.frac (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30810961539057320496177578197486832046481 : Int) * (175530514552476944809 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (5408263932807308439882778289934181502626696032281935959667129 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082E2AtanP2 * (q11EdgeS001G011082E2AtanDown ^ 2)) = N3.frac (5408263932807308439882778289934181502626696032281935959667129) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5408263932807308439882778289934181502626696032281935959667129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (5408263932807308439882778289934181502626696032281935959667129 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082E2AtanP2 * (q11EdgeS001G011082E2AtanDown ^ 2)) = q11EdgeS001G011082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082E2AtanDown ^ 2) 2 q11EdgeS001G011082E2AtanP2 q11EdgeS001G011082E2AtanP3 q11EdgeS001G011082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_64570c6115babe90 : q11EdgeS001G011082E2AtanP4 = N3.frac (949315350961269447727250802353145501042906498937486644272500837790994878544483361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G011082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082E2AtanP4_exact : (q11EdgeS001G011082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G011082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G011082E2AtanP4 = N3.frac (949315350961269447727250802353145501042906498937486644272500837790994878544483361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_64570c6115babe90
  have hBridge2 : q11EdgeS001G011082E2AtanP3 = N3.frac (5408263932807308439882778289934181502626696032281935959667129) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2adbc93f626acb71
  have hBridge3 : q11EdgeS001G011082E2AtanDown = N3.frac (-13248792947) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13248792947 : Int) * (-13248792947 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (175530514552476944809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanDown) = N3.frac (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082E2AtanDown ^ 2) = (q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanDown) := pow_two q11EdgeS001G011082E2AtanDown
  have hBridge10 : (q11EdgeS001G011082E2AtanDown ^ 2) = N3.frac (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5408263932807308439882778289934181502626696032281935959667129 : Int) * (175530514552476944809 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (949315350961269447727250802353145501042906498937486644272500837790994878544483361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082E2AtanP3 * (q11EdgeS001G011082E2AtanDown ^ 2)) = N3.frac (949315350961269447727250802353145501042906498937486644272500837790994878544483361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (949315350961269447727250802353145501042906498937486644272500837790994878544483361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (949315350961269447727250802353145501042906498937486644272500837790994878544483361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082E2AtanP3 * (q11EdgeS001G011082E2AtanDown ^ 2)) = q11EdgeS001G011082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082E2AtanDown ^ 2) 3 q11EdgeS001G011082E2AtanP3 q11EdgeS001G011082E2AtanP4 q11EdgeS001G011082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_af375dd439938316 : q11EdgeS001G011082E2AtanP5 = N3.frac (166633812026796865011426190912546291331808648119665990291720454031797016918942475211599746086615823049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G011082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082E2AtanP5_exact : (q11EdgeS001G011082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G011082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G011082E2AtanP5 = N3.frac (166633812026796865011426190912546291331808648119665990291720454031797016918942475211599746086615823049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_af375dd439938316
  have hBridge2 : q11EdgeS001G011082E2AtanP4 = N3.frac (949315350961269447727250802353145501042906498937486644272500837790994878544483361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_64570c6115babe90
  have hBridge3 : q11EdgeS001G011082E2AtanDown = N3.frac (-13248792947) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13248792947 : Int) * (-13248792947 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (175530514552476944809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanDown) = N3.frac (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082E2AtanDown ^ 2) = (q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanDown) := pow_two q11EdgeS001G011082E2AtanDown
  have hBridge10 : (q11EdgeS001G011082E2AtanDown ^ 2) = N3.frac (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (949315350961269447727250802353145501042906498937486644272500837790994878544483361 : Int) * (175530514552476944809 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (166633812026796865011426190912546291331808648119665990291720454031797016918942475211599746086615823049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082E2AtanP4 * (q11EdgeS001G011082E2AtanDown ^ 2)) = N3.frac (166633812026796865011426190912546291331808648119665990291720454031797016918942475211599746086615823049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (166633812026796865011426190912546291331808648119665990291720454031797016918942475211599746086615823049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (166633812026796865011426190912546291331808648119665990291720454031797016918942475211599746086615823049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082E2AtanP4 * (q11EdgeS001G011082E2AtanDown ^ 2)) = q11EdgeS001G011082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082E2AtanDown ^ 2) 4 q11EdgeS001G011082E2AtanP4 q11EdgeS001G011082E2AtanP5 q11EdgeS001G011082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a131bdbbb7974758 : q11EdgeS001G011082E2AtanP6 = N3.frac (29249318766904374859486187183913310397434051295871386377582310186427873815230211057741783296978007455617680990228483102641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G011082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082E2AtanP6_exact : (q11EdgeS001G011082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G011082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G011082E2AtanP6 = N3.frac (29249318766904374859486187183913310397434051295871386377582310186427873815230211057741783296978007455617680990228483102641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a131bdbbb7974758
  have hBridge2 : q11EdgeS001G011082E2AtanP5 = N3.frac (166633812026796865011426190912546291331808648119665990291720454031797016918942475211599746086615823049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_af375dd439938316
  have hBridge3 : q11EdgeS001G011082E2AtanDown = N3.frac (-13248792947) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-13248792947 : Int) * (-13248792947 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (175530514552476944809 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanDown) = N3.frac (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082E2AtanDown ^ 2) = (q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanDown) := pow_two q11EdgeS001G011082E2AtanDown
  have hBridge10 : (q11EdgeS001G011082E2AtanDown ^ 2) = N3.frac (175530514552476944809) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (166633812026796865011426190912546291331808648119665990291720454031797016918942475211599746086615823049 : Int) * (175530514552476944809 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (29249318766904374859486187183913310397434051295871386377582310186427873815230211057741783296978007455617680990228483102641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082E2AtanP5 * (q11EdgeS001G011082E2AtanDown ^ 2)) = N3.frac (29249318766904374859486187183913310397434051295871386377582310186427873815230211057741783296978007455617680990228483102641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29249318766904374859486187183913310397434051295871386377582310186427873815230211057741783296978007455617680990228483102641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (29249318766904374859486187183913310397434051295871386377582310186427873815230211057741783296978007455617680990228483102641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082E2AtanP5 * (q11EdgeS001G011082E2AtanDown ^ 2)) = q11EdgeS001G011082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082E2AtanDown ^ 2) 5 q11EdgeS001G011082E2AtanP5 q11EdgeS001G011082E2AtanP6 q11EdgeS001G011082E2AtanP5_exact hBridge19
def q11EdgeS001G011082E2AtanSeries : QI := ⟨((-34981100406781640954742336514923209393197943181357010545821803395351539350112841328022025142799709814579722173304887959674175428896018227870011077419927751 : Rat) / (3465 * 2 ^ 507)), ((-34981100405461223629481448843268532092236233066431660768746155323878656377597810760495221312107549325790449932331875783794883965455501263093340533810984761 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS001G011082E2AtanShifted : QI := ⟨((30582657051965556774255591705622589215582591083190630315315351416954366824305091696620496123950629890237510487652170139423824455774267056477691864840709032713994152507369 : Rat) / (330448150634765625 * 2 ^ 507)), ((30582657052091481583536417900050353248455574052817944246690654516776880706310620083946049860966827381497364627330150772152249862013683927564259421112777549355041109248023 : Rat) / (330448150634765625 * 2 ^ 507))⟩
def q11EdgeS001G011082E2AtanPositive : QI := ⟨((186903191979426105273932112635043908103420860873676257957033263063908000924780704027838486156347319173177710736982622425059187332432418230329969206991704723626901120808937 : Rat) / (330448150634765625 * 2 ^ 507)), ((186903191979552030083905217787989746573525026844982504448371375287847898809200759062530562330164187888355443958075963037312015958917318234109831306350412210417470986979351 : Rat) / (330448150634765625 * 2 ^ 507))⟩
def q11EdgeS001G011082E2AtanValue : QI := ⟨((742122197711 : Rat) / 549755813888), ((46382637357 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_a435c0b8100e2a01 : q11EdgeS001G011082E2AtanSeries.lo = N3.frac (-34981100406781640954742336514923209393197943181357010545821803395351539350112841328022025142799709814579722173304887959674175428896018227870011077419927751) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G011082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_90bb1076ed948d43 : q11EdgeS001G011082E2AtanSeries.hi = N3.frac (-34981100405461223629481448843268532092236233066431660768746155323878656377597810760495221312107549325790449932331875783794883965455501263093340533810984761) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G011082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082E2AtanSeries_exact : atser q11EdgeS001G011082E2AtanRatio = q11EdgeS001G011082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G011082E2AtanRatio q11EdgeS001G011082E2AtanDown q11EdgeS001G011082E2AtanUp q11EdgeS001G011082E2AtanH0 q11EdgeS001G011082E2AtanP6 q11EdgeS001G011082E2AtanSeries
    q11EdgeS001G011082E2AtanDown_exact q11EdgeS001G011082E2AtanUp_exact q11EdgeS001G011082E2AtanH0_exact q11EdgeS001G011082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082E2AtanDown = N3.frac (-13248792947) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G011082E2AtanUp = N3.frac (-26497585893) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G011082E2AtanH0 = N3.frac (8736097900545023390387302927114415785910720656544858639221103562242200894640242895751540490619309094937689561367844094637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_612c9f1061c9a6ad
  have hBridge7 : q11EdgeS001G011082E2AtanP6 = N3.frac (29249318766904374859486187183913310397434051295871386377582310186427873815230211057741783296978007455617680990228483102641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a131bdbbb7974758
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-13248792947 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13248792946 rfl
  have hBridge11 : q11EdgeS001G011082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-13248792947 : Int) * (8736097900545023390387302927114415785910720656544858639221103562242200894640242895751540490619309094937689561367844094637 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-115742752249042413350513326619105926926399417806118732528424574448991046718666740179599865916502021999023414865125816513622286125239 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanH0) = N3.frac (-115742752249042413350513326619105926926399417806118732528424574448991046718666740179599865916502021999023414865125816513622286125239) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS001G011082E2AtanDown) = N3.frac (13248792947) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-13248792947) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (13248792947 : Int) * (29249318766904374859486187183913310397434051295871386377582310186427873815230211057741783296978007455617680990228483102641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (387518168183517418661804712806152458652946025706377034058424390109911869727428001443130748292204631592100947431835102848778757873027 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS001G011082E2AtanDown) * q11EdgeS001G011082E2AtanP6) = N3.frac (387518168183517418661804712806152458652946025706377034058424390109911869727428001443130748292204631592100947431835102848778757873027) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (387518168183517418661804712806152458652946025706377034058424390109911869727428001443130748292204631592100947431835102848778757873027 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (29809089860270570666292670215857881434842001977413618004494183854608605363648307803317749868631125507084688263987315603752212144079 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS001G011082E2AtanDown) * q11EdgeS001G011082E2AtanP6) / (13 : Rat)) = N3.frac (29809089860270570666292670215857881434842001977413618004494183854608605363648307803317749868631125507084688263987315603752212144079) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-115742752249042413350513326619105926926399417806118732528424574448991046718666740179599865916502021999023414865125816513622286125239 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (29809089860270570666292670215857881434842001977413618004494183854608605363648307803317749868631125507084688263987315603752212144079 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (-34981100406781640954742336514923209393197943181357010545821803395351539350112841328022025142799709814579722173304887959674175428896018227870011077419927751 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanH0) - (((-q11EdgeS001G011082E2AtanDown) * q11EdgeS001G011082E2AtanP6) / (13 : Rat))) = N3.frac (-34981100406781640954742336514923209393197943181357010545821803395351539350112841328022025142799709814579722173304887959674175428896018227870011077419927751) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-115742752249042413350513326619105926926399417806118732528424574448991046718666740179599865916502021999023414865125816513622286125239 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (29809089860270570666292670215857881434842001977413618004494183854608605363648307803317749868631125507084688263987315603752212144079 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (-34981100406781640954535759522191534338480534976761115427478348321648062977341696633909587507629627041502730166715274259910078539226586130736008247261460281 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanH0) + (((-q11EdgeS001G011082E2AtanDown) * q11EdgeS001G011082E2AtanP6) / (13 : Rat))) = N3.frac (-34981100406781640954535759522191534338480534976761115427478348321648062977341696633909587507629627041502730166715274259910078539226586130736008247261460281) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-26497585893 : Int) * 549755813888 - (-13248792947 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS001G011082E2AtanUp - q11EdgeS001G011082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-34981100406781640954535759522191534338480534976761115427478348321648062977341696633909587507629627041502730166715274259910078539226586130736008247261460281 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 507 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (-34981100405461223629481448843268532092236233066431660768746155323878656377597810760495221312107549325790449932331875783794883965455501263093340533810984761 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanH0) + (((-q11EdgeS001G011082E2AtanDown) * q11EdgeS001G011082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G011082E2AtanUp - q11EdgeS001G011082E2AtanDown)) = N3.frac (-34981100405461223629481448843268532092236233066431660768746155323878656377597810760495221312107549325790449932331875783794883965455501263093340533810984761) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS001G011082E2AtanSeries.lo = N3.frac (-34981100406781640954742336514923209393197943181357010545821803395351539350112841328022025142799709814579722173304887959674175428896018227870011077419927751) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a435c0b8100e2a01
  have hBridge53 : q11EdgeS001G011082E2AtanSeries.hi = N3.frac (-34981100405461223629481448843268532092236233066431660768746155323878656377597810760495221312107549325790449932331875783794883965455501263093340533810984761) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_90bb1076ed948d43
  have hInt54 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-34981100406781640954742336514923209393197943181357010545821803395351539350112841328022025142799709814579722173304887959674175428896018227870011077419927751 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (-34981100406781640954742336514923209393197943181357010545821803395351539350112841328022025142799709814579722173304887959674175428896018227870011077419927751 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanH0) - (((-q11EdgeS001G011082E2AtanDown) * q11EdgeS001G011082E2AtanP6) / (13 : Rat))) = q11EdgeS001G011082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-34981100405461223629481448843268532092236233066431660768746155323878656377597810760495221312107549325790449932331875783794883965455501263093340533810984761 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (-34981100405461223629481448843268532092236233066431660768746155323878656377597810760495221312107549325790449932331875783794883965455501263093340533810984761 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS001G011082E2AtanDown * q11EdgeS001G011082E2AtanH0) + (((-q11EdgeS001G011082E2AtanDown) * q11EdgeS001G011082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G011082E2AtanUp - q11EdgeS001G011082E2AtanDown)) = q11EdgeS001G011082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b8a555d36f470ba4 : q11EdgeS001G011082E2AtanShifted.lo = N3.frac (30582657051965556774255591705622589215582591083190630315315351416954366824305091696620496123950629890237510487652170139423824455774267056477691864840709032713994152507369) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G011082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ac1b2e7b09e08e2a : q11EdgeS001G011082E2AtanShifted.hi = N3.frac (30582657052091481583536417900050353248455574052817944246690654516776880706310620083946049860966827381497364627330150772152249862013683927564259421112777549355041109248023) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G011082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082E2AtanShifted_exact : atanS q11EdgeS001G011082E2AtanReduced = q11EdgeS001G011082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G011082E2AtanReduced q11EdgeS001G011082E2AtanRatio q11EdgeS001G011082E2AtanIndex q11EdgeS001G011082E2AtanSeries q11EdgeS001G011082E2AtanShifted
    q11EdgeS001G011082E2AtanIndex_exact q11EdgeS001G011082E2AtanRatio_exact q11EdgeS001G011082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G011082E2AtanSeries.lo = N3.frac (-34981100406781640954742336514923209393197943181357010545821803395351539350112841328022025142799709814579722173304887959674175428896018227870011077419927751) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a435c0b8100e2a01
  have hBridge9 : q11EdgeS001G011082E2AtanSeries.hi = N3.frac (-34981100405461223629481448843268532092236233066431660768746155323878656377597810760495221312107549325790449932331875783794883965455501263093340533810984761) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_90bb1076ed948d43
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (-34981100406781640954742336514923209393197943181357010545821803395351539350112841328022025142799709814579722173304887959674175428896018227870011077419927751 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (30582657051965556774255591705622589215582591083190630315315351416954366824305091696620496123950629890237510487652170139423824455774267056477691864840709032713994152507369 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G011082E2AtanSeries.lo) = N3.frac (30582657051965556774255591705622589215582591083190630315315351416954366824305091696620496123950629890237510487652170139423824455774267056477691864840709032713994152507369) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (-34981100405461223629481448843268532092236233066431660768746155323878656377597810760495221312107549325790449932331875783794883965455501263093340533810984761 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (30582657052091481583536417900050353248455574052817944246690654516776880706310620083946049860966827381497364627330150772152249862013683927564259421112777549355041109248023 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G011082E2AtanSeries.hi) = N3.frac (30582657052091481583536417900050353248455574052817944246690654516776880706310620083946049860966827381497364627330150772152249862013683927564259421112777549355041109248023) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G011082E2AtanShifted.lo = N3.frac (30582657051965556774255591705622589215582591083190630315315351416954366824305091696620496123950629890237510487652170139423824455774267056477691864840709032713994152507369) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8a555d36f470ba4
  have hBridge21 : q11EdgeS001G011082E2AtanShifted.hi = N3.frac (30582657052091481583536417900050353248455574052817944246690654516776880706310620083946049860966827381497364627330150772152249862013683927564259421112777549355041109248023) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ac1b2e7b09e08e2a
  have hInt22 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (30582657051965556774255591705622589215582591083190630315315351416954366824305091696620496123950629890237510487652170139423824455774267056477691864840709032713994152507369 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (30582657051965556774255591705622589215582591083190630315315351416954366824305091696620496123950629890237510487652170139423824455774267056477691864840709032713994152507369 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G011082E2AtanSeries.lo) = q11EdgeS001G011082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (30582657052091481583536417900050353248455574052817944246690654516776880706310620083946049860966827381497364627330150772152249862013683927564259421112777549355041109248023 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (30582657052091481583536417900050353248455574052817944246690654516776880706310620083946049860966827381497364627330150772152249862013683927564259421112777549355041109248023 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G011082E2AtanSeries.hi) = q11EdgeS001G011082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G011082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_dde21ecb93bb309a : q11EdgeS001G011082E2AtanPositive.lo = N3.frac (186903191979426105273932112635043908103420860873676257957033263063908000924780704027838486156347319173177710736982622425059187332432418230329969206991704723626901120808937) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G011082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7776ff541e003b0 : q11EdgeS001G011082E2AtanPositive.hi = N3.frac (186903191979552030083905217787989746573525026844982504448371375287847898809200759062530562330164187888355443958075963037312015958917318234109831306350412210417470986979351) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G011082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082E2AtanPositive_exact : atanP q11EdgeS001G011082E2AtanMagnitude = q11EdgeS001G011082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G011082E2AtanMagnitude q11EdgeS001G011082E2AtanReduced q11EdgeS001G011082E2AtanShifted q11EdgeS001G011082E2AtanPositive
    q11EdgeS001G011082E2AtanReduced_exact q11EdgeS001G011082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082E2AtanMagnitude = N3.frac (2015208284651394994529) (452510423450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt7 : (1 : Int) * 452510423450000000000 < (2015208284651394994529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562697861201394994528 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G011082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G011082E2AtanShifted.lo = N3.frac (30582657051965556774255591705622589215582591083190630315315351416954366824305091696620496123950629890237510487652170139423824455774267056477691864840709032713994152507369) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8a555d36f470ba4
  have hBridge24 : q11EdgeS001G011082E2AtanShifted.hi = N3.frac (30582657052091481583536417900050353248455574052817944246690654516776880706310620083946049860966827381497364627330150772152249862013683927564259421112777549355041109248023) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ac1b2e7b09e08e2a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) - (30582657052091481583536417900050353248455574052817944246690654516776880706310620083946049860966827381497364627330150772152249862013683927564259421112777549355041109248023 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (186903191979426105273932112635043908103420860873676257957033263063908000924780704027838486156347319173177710736982622425059187332432418230329969206991704723626901120808937 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G011082E2AtanShifted.hi) = N3.frac (186903191979426105273932112635043908103420860873676257957033263063908000924780704027838486156347319173177710736982622425059187332432418230329969206991704723626901120808937) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) - (30582657051965556774255591705622589215582591083190630315315351416954366824305091696620496123950629890237510487652170139423824455774267056477691864840709032713994152507369 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (186903191979552030083905217787989746573525026844982504448371375287847898809200759062530562330164187888355443958075963037312015958917318234109831306350412210417470986979351 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G011082E2AtanShifted.lo) = N3.frac (186903191979552030083905217787989746573525026844982504448371375287847898809200759062530562330164187888355443958075963037312015958917318234109831306350412210417470986979351) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G011082E2AtanPositive.lo = N3.frac (186903191979426105273932112635043908103420860873676257957033263063908000924780704027838486156347319173177710736982622425059187332432418230329969206991704723626901120808937) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dde21ecb93bb309a
  have hBridge46 : q11EdgeS001G011082E2AtanPositive.hi = N3.frac (186903191979552030083905217787989746573525026844982504448371375287847898809200759062530562330164187888355443958075963037312015958917318234109831306350412210417470986979351) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e7776ff541e003b0
  have hInt47 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (186903191979426105273932112635043908103420860873676257957033263063908000924780704027838486156347319173177710736982622425059187332432418230329969206991704723626901120808937 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (186903191979426105273932112635043908103420860873676257957033263063908000924780704027838486156347319173177710736982622425059187332432418230329969206991704723626901120808937 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G011082E2AtanShifted.hi) = q11EdgeS001G011082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (186903191979552030083905217787989746573525026844982504448371375287847898809200759062530562330164187888355443958075963037312015958917318234109831306350412210417470986979351 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (186903191979552030083905217787989746573525026844982504448371375287847898809200759062530562330164187888355443958075963037312015958917318234109831306350412210417470986979351 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G011082E2AtanShifted.lo) = q11EdgeS001G011082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G011082E2AtanValue_exact : atanI q11EdgeS001G011082E2AtanArgument = q11EdgeS001G011082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G011082E2AtanArgument q11EdgeS001G011082E2AtanMagnitude q11EdgeS001G011082E2AtanPositive q11EdgeS001G011082E2AtanValue
    q11EdgeS001G011082E2AtanMagnitude_exact q11EdgeS001G011082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082E2AtanArgument = N3.frac (2015208284651394994529) (452510423450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (452510423450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452510423449999999999 rfl
  have hInt7 : (0 : Int) * 452510423450000000000 ≤ (2015208284651394994529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2015208284651394994529 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G011082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G011082E2AtanPositive.lo = N3.frac (186903191979426105273932112635043908103420860873676257957033263063908000924780704027838486156347319173177710736982622425059187332432418230329969206991704723626901120808937) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dde21ecb93bb309a
  have hBridge10 : q11EdgeS001G011082E2AtanPositive.hi = N3.frac (186903191979552030083905217787989746573525026844982504448371375287847898809200759062530562330164187888355443958075963037312015958917318234109831306350412210417470986979351) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e7776ff541e003b0
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1484244395422 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) ≤ (186903191979426105273932112635043908103420860873676257957033263063908000924780704027838486156347319173177710736982622425059187332432418230329969206991704723626901120808937 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22782482491015148917610336762749447132616290789376949007766682353652287926928858216744763776007825219631243070515305626449802829454606712886345892418257843233146758234112 rfl
  have hInt13 : (186903191979426105273932112635043908103420860873676257957033263063908000924780704027838486156347319173177710736982622425059187332432418230329969206991704723626901120808937 : Int) * 1099511627776 < ((1484244395422 : Int)+1) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 115673309212599738528626263573037064859945534034099851475138647119652199433205386566831052507064170685249400978581320912209105787873187317018235993533742156766853241765887 rfl
  have hBridge14 : (rdn q11EdgeS001G011082E2AtanPositive.lo) = N3.frac (1484244395422) 1099511627776 := root129_rdn_cert (1484244395422 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1484244395424 : Int)-1) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) < (186903191979552030083905217787989746573525026844982504448371375287847898809200759062530562330164187888355443958075963037312015958917318234109831306350412210417470986979351 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22782483578312586968066034256355974529853654653756604255981911770261221500583438235540179445295000388961234033134732654573602452711542317682878527003749402919519310053375 rfl
  have hInt17 : (186903191979552030083905217787989746573525026844982504448371375287847898809200759062530562330164187888355443958075963037312015958917318234109831306350412210417470986979351 : Int) * 1099511627776 ≤ (1484244395424 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 115673308125302300478170566079430537462708170169720196226923417703043265859550806548035636837776995515919410015961893884085306164616251712221703358948250597080480689946624 rfl
  have hBridge18 : (rup q11EdgeS001G011082E2AtanPositive.hi) = N3.frac (1484244395424) 1099511627776 := root129_rup_cert (1484244395424 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G011082E2AtanValue.lo = N3.frac (742122197711) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G011082E2AtanValue.hi = N3.frac (46382637357) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1484244395422 : Int) * 549755813888 = (742122197711 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G011082E2AtanPositive.lo) = q11EdgeS001G011082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1484244395424 : Int) * 34359738368 = (46382637357 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G011082E2AtanPositive.hi) = q11EdgeS001G011082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G011082E2 : EV := ⟨⟨((-87527049721 : Rat) / 137438953472), ((-700216397375 : Rat) / 1099511627776)⟩, ⟨((-973815646661 : Rat) / 1099511627776), ((-121726955711 : Rat) / 137438953472)⟩, ⟨((742122197711 : Rat) / 549755813888), ((46382637357 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS001G011082E2AtU_exact : edge q11EdgeS001G011082E2U q11EdgeS001G011082Y = q11EdgeS001G011082E2 := by
  refine q11Edge082_exact q11EdgeS001G011082E2U q11EdgeS001G011082Y q11EdgeS001G011082E2LogArgument q11EdgeS001G011082E2AtanArgument q11EdgeS001G011082E2LogValue q11EdgeS001G011082E2AtanValue q11EdgeS001G011082E2
    q11EdgeS001G011082E2LogArgument_exact q11EdgeS001G011082E2AtanArgument_exact q11EdgeS001G011082E2LogValue_exact q11EdgeS001G011082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082E2U = N3.frac (2015208284651394994529) (5007809373708773605000) := rfl
  have hBridge5 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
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
  have hInt17 : 0 < (5007809373708773605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5007809373708773604999 rfl
  have hInt18 : (0 : Int) * 5007809373708773605000 ≤ (2015208284651394994529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2015208284651394994529 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G011082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001561874741754721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001561874741754720 rfl
  have hInt22 : (0 : Int) * 1001561874741754721 ≤ (90502084690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90502084690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G011082E2LogValue.lo = N3.frac (-973815646661) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G011082E2LogValue.hi = N3.frac (-121726955711) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-973815646661 : Int) * (1099511627776 : Int) = (-973815646661 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082E2LogValue.lo) = N3.frac (-973815646661) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-121726955711 : Int) * (137438953472 : Int) = (-121726955711 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082E2LogValue.hi) = N3.frac (-121726955711) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G011082E2AtanValue.lo = N3.frac (742122197711) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G011082E2AtanValue.hi = N3.frac (46382637357) (34359738368) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-973815646661 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2073327274437 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2073327274437) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5506144636078444764606213652480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2015208284651394994529 : Int) * (-2073327274437 : Int) * (5506144636078444764606213652480000 : Int) = (-4178186300239138844696716096555173 : Int) * 5007809373708773605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082E2LogValue.lo) - (1 : Rat))) = N3.frac (-4178186300239138844696716096555173) (5506144636078444764606213652480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4301675496936284972348604416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (90502084690000000 : Int) * (742122197711 : Int) * (4301675496936284972348604416 : Int) = (524715671777889423004609375 : Int) * 1001561874741754721 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G011082Y * q11EdgeS001G011082E2AtanValue.lo) = N3.frac (524715671777889423004609375) (4301675496936284972348604416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5506144636078444764606213652480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4301675496936284972348604416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5506144636078444764606213652480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4178186300239138844696716096555173 : Int) * 4301675496936284972348604416 + (524715671777889423004609375 : Int) * 5506144636078444764606213652480000) * (5506144636078444764606213652480000 : Int) = (-3506550240363440383250816096555173 : Int) * 5506144636078444764606213652480000 * 4301675496936284972348604416 := rfl
  have hBridge57 : ((q11EdgeS001G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082E2AtanValue.lo)) = N3.frac (-3506550240363440383250816096555173) (5506144636078444764606213652480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-121726955711 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-259165909183 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082E2LogValue.hi) - (1 : Rat)) = N3.frac (-259165909183) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688268079509805595575776706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2015208284651394994529 : Int) * (-259165909183 : Int) * (688268079509805595575776706560000 : Int) = (-522273287284792647966363595859807 : Int) * 5007809373708773605000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS001G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082E2LogValue.hi) - (1 : Rat))) = N3.frac (-522273287284792647966363595859807) (688268079509805595575776706560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (268854718558517810771787776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (90502084690000000 : Int) * (46382637357 : Int) * (268854718558517810771787776 : Int) = (32794729486162279408828125 : Int) * 1001561874741754721 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS001G011082Y * q11EdgeS001G011082E2AtanValue.hi) = N3.frac (32794729486162279408828125) (268854718558517810771787776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688268079509805595575776706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (268854718558517810771787776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688268079509805595575776706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-522273287284792647966363595859807 : Int) * 268854718558517810771787776 + (32794729486162279408828125 : Int) * 688268079509805595575776706560000) * (688268079509805595575776706560000 : Int) = (-438318779800217212679763595859807 : Int) * 688268079509805595575776706560000 * 268854718558517810771787776 := rfl
  have hBridge77 : ((q11EdgeS001G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082E2AtanValue.hi)) = N3.frac (-438318779800217212679763595859807) (688268079509805595575776706560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5506144636078444764606213652480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-700216397768 : Int) * 5506144636078444764606213652480000 ≤ (-3506550240363440383250816096555173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4113489316683533965527148241354752 rfl
  have hInt80 : (-3506550240363440383250816096555173 : Int) * 1099511627776 < ((-700216397768 : Int)+1) * 5506144636078444764606213652480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1392655319394910799079065411125247 rfl
  have hBridge81 : (rdn ((q11EdgeS001G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082E2AtanValue.lo))) = N3.frac (-700216397768) 1099511627776 := root129_rdn_cert (-700216397768 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688268079509805595575776706560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-700216397375 : Int)-1) * 688268079509805595575776706560000 < (-438318779800217212679763595859807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327462608295951581778097123360767 rfl
  have hInt84 : (-438318779800217212679763595859807 : Int) * 1099511627776 ≤ (-700216397375 : Int) * 688268079509805595575776706560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360805471213854013797679583199232 rfl
  have hBridge85 : (rup ((q11EdgeS001G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082E2AtanValue.hi))) = N3.frac (-700216397375) 1099511627776 := root129_rup_cert (-700216397375 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G011082E2.g.lo = N3.frac (-87527049721) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-700216397768 : Int) * 137438953472 = (-87527049721 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082E2AtanValue.lo))) = q11EdgeS001G011082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G011082E2.g.hi = N3.frac (-700216397375) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-700216397375 : Int) * 1099511627776 = (-700216397375 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082E2AtanValue.hi))) = q11EdgeS001G011082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G011082E2.l.lo = N3.frac (-973815646661) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-973815646661 : Int) * 1099511627776 = (-973815646661 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082E2LogValue.lo) = q11EdgeS001G011082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G011082E2.l.hi = N3.frac (-121726955711) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-121726955711 : Int) * 137438953472 = (-121726955711 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082E2LogValue.hi) = q11EdgeS001G011082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G011082E2.a.lo = N3.frac (742122197711) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (742122197711 : Int) * 549755813888 = (742122197711 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G011082E2AtanValue.lo = q11EdgeS001G011082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G011082E2.a.hi = N3.frac (46382637357) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (46382637357 : Int) * 34359738368 = (46382637357 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS001G011082E2AtanValue.hi = q11EdgeS001G011082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G011082E2_exact : edge (q11EdgeS001G011082X - 2) q11EdgeS001G011082Y = q11EdgeS001G011082E2 := by
  rw [q11EdgeS001G011082E2U_exact]
  exact q11EdgeS001G011082E2AtU_exact

end Li2Lean.P0.Q11Data
end
