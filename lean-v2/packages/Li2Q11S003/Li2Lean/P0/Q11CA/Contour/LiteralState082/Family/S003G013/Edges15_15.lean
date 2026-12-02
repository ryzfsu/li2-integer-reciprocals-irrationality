/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G013.Coordinates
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
def q11EdgeS003G013082E2U : Rat := ((472108188085502885489 : Rat) / 1266692313233418805000)
def q11EdgeS003G013082E2LogArgument : Rat := ((332306341041591012806902311290945046769121 : Rat) / 1604509416404629581060776268527628025000000)
def q11EdgeS003G013082E2AtanArgument : Rat := ((472108188085502885489 : Rat) / 330787242475000000000)
theorem q11EdgeS003G013082E2U_exact : q11EdgeS003G013082X - 2 = q11EdgeS003G013082E2U := by
  have hBridge1 : q11EdgeS003G013082X = N3.frac (3005492814552340495489) (1266692313233418805000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3005492814552340495489 : Int) * 1 - (2 : Int) * 1266692313233418805000) * (1266692313233418805000 : Int) = (472108188085502885489 : Int) * 1266692313233418805000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G013082X - (2 : Rat)) = N3.frac (472108188085502885489) (1266692313233418805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G013082E2U = N3.frac (472108188085502885489) (1266692313233418805000) := rfl
  have hInt9 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (472108188085502885489 : Int) * 1266692313233418805000 = (472108188085502885489 : Int) * 1266692313233418805000 := rfl
  have hBridge12 : (q11EdgeS003G013082X - (2 : Rat)) = q11EdgeS003G013082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G013082E2LogArgument_exact : q11EdgeS003G013082E2U ^ 2 + q11EdgeS003G013082Y ^ 2 = q11EdgeS003G013082E2LogArgument := by
  have hBridge1 : q11EdgeS003G013082E2U = N3.frac (472108188085502885489) (1266692313233418805000) := rfl
  have hInt2 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (472108188085502885489 : Int) * (472108188085502885489 : Int) * (1604509416404629581060776268527628025000000 : Int) = (222886141257376568681277311290945046769121 : Int) * 1266692313233418805000 * 1266692313233418805000 := rfl
  have hBridge6 : (q11EdgeS003G013082E2U * q11EdgeS003G013082E2U) = N3.frac (222886141257376568681277311290945046769121) (1604509416404629581060776268527628025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082E2U ^ 2) = (q11EdgeS003G013082E2U * q11EdgeS003G013082E2U) := pow_two q11EdgeS003G013082E2U
  have hBridge8 : (q11EdgeS003G013082E2U ^ 2) = N3.frac (222886141257376568681277311290945046769121) (1604509416404629581060776268527628025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
  have hInt10 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64180376656185183242431050741105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (66157448495000000 : Int) * (66157448495000000 : Int) * (64180376656185183242431050741105121 : Int) = (4376807991368577765025000000000000 : Int) * 253338462646683761 * 253338462646683761 := rfl
  have hBridge14 : (q11EdgeS003G013082Y * q11EdgeS003G013082Y) = N3.frac (4376807991368577765025000000000000) (64180376656185183242431050741105121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G013082Y ^ 2) = (q11EdgeS003G013082Y * q11EdgeS003G013082Y) := pow_two q11EdgeS003G013082Y
  have hBridge16 : (q11EdgeS003G013082Y ^ 2) = N3.frac (4376807991368577765025000000000000) (64180376656185183242431050741105121) := hBridge15.trans hBridge14
  have hInt17 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64180376656185183242431050741105121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((222886141257376568681277311290945046769121 : Int) * 64180376656185183242431050741105121 + (4376807991368577765025000000000000 : Int) * 1604509416404629581060776268527628025000000) * (1604509416404629581060776268527628025000000 : Int) = (332306341041591012806902311290945046769121 : Int) * 1604509416404629581060776268527628025000000 * 64180376656185183242431050741105121 := rfl
  have hBridge21 : ((q11EdgeS003G013082E2U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = N3.frac (332306341041591012806902311290945046769121) (1604509416404629581060776268527628025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G013082E2LogArgument = N3.frac (332306341041591012806902311290945046769121) (1604509416404629581060776268527628025000000) := rfl
  have hInt23 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (332306341041591012806902311290945046769121 : Int) * 1604509416404629581060776268527628025000000 = (332306341041591012806902311290945046769121 : Int) * 1604509416404629581060776268527628025000000 := rfl
  have hBridge26 : ((q11EdgeS003G013082E2U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = q11EdgeS003G013082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G013082E2AtanArgument_exact : q11EdgeS003G013082E2U / q11EdgeS003G013082Y = q11EdgeS003G013082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G013082E2U = N3.frac (472108188085502885489) (1266692313233418805000) := rfl
  have hBridge2 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (66157448495000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (472108188085502885489 : Int) * 253338462646683761 * (330787242475000000000 : Int) = (472108188085502885489 : Int) * 1266692313233418805000 * (66157448495000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G013082E2U / q11EdgeS003G013082Y) = N3.frac (472108188085502885489) (330787242475000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G013082E2AtanArgument = N3.frac (472108188085502885489) (330787242475000000000) := rfl
  have hInt10 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (472108188085502885489 : Int) * 330787242475000000000 = (472108188085502885489 : Int) * 330787242475000000000 := rfl
  have hBridge13 : (q11EdgeS003G013082E2U / q11EdgeS003G013082Y) = q11EdgeS003G013082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G013082E2LogK : Int := -2
def q11EdgeS003G013082E2LogDown : Rat := ((227717383409 : Rat) / 274877906944)
def q11EdgeS003G013082E2LogUp : Rat := ((910869533637 : Rat) / 1099511627776)
def q11EdgeS003G013082E2LogY : Rat := ((-47160523535 : Rat) / 502595290353)
theorem q11EdgeS003G013082E2LogK_exact : logRed q11EdgeS003G013082E2LogArgument = q11EdgeS003G013082E2LogK := by
  have hBridge1 : q11EdgeS003G013082E2LogArgument = N3.frac (332306341041591012806902311290945046769121) (1604509416404629581060776268527628025000000) := rfl
  have hInt2 : (1604509416404629581060776268527628025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-487597908779446966575873783884893012562719 : Int) * 332306341041591012806902311290945046769121 + (100985307602063860762488635235198398294853 : Int) * 1604509416404629581060776268527628025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G013082E2LogArgument.num = (332306341041591012806902311290945046769121 : Int) ∧ q11EdgeS003G013082E2LogArgument.den = (1604509416404629581060776268527628025000000 : Nat) := N3.canonical hInt2 (-487597908779446966575873783884893012562719) (100985307602063860762488635235198398294853) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 332306341041591012806902311290945046769121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (332306341041591012806902311290945046769121 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 332306341041591012806902311290945046769121 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1604509416404629581060776268527628025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1604509416404629581060776268527628025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1604509416404629581060776268527628025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (200563677050578697632597033565953503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (332306341041591012806902311290945046769121 : Int) * 8 * (200563677050578697632597033565953503125000 : Int) = (332306341041591012806902311290945046769121 : Int) * 1604509416404629581060776268527628025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G013082E2LogArgument / pow2z (-3 : Int)) = N3.frac (332306341041591012806902311290945046769121) (200563677050578697632597033565953503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (200563677050578697632597033565953503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200563677050578697632597033565953503124999 rfl
  have hInt42 : (4 : Int) * 200563677050578697632597033565953503125000 < (332306341041591012806902311290945046769121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194664314922458247890318799609021127807362 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G013082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (137 : Int) - 140 = -3 := rfl
  have he : (Nat.log2 q11EdgeS003G013082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G013082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 332306341041591012806902311290945046769121 : Int) - (Nat.log2 1604509416404629581060776268527628025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS003G013082E2LogArgument (-3) he hBridge43
theorem q11EdgeS003G013082E2LogDown_exact : rdn (q11EdgeS003G013082E2LogArgument / pow2z q11EdgeS003G013082E2LogK) = q11EdgeS003G013082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G013082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G013082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G013082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G013082E2LogArgument = N3.frac (332306341041591012806902311290945046769121) (1604509416404629581060776268527628025000000) := rfl
  have hInt11 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (401127354101157395265194067131907006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (332306341041591012806902311290945046769121 : Int) * 4 * (401127354101157395265194067131907006250000 : Int) = (332306341041591012806902311290945046769121 : Int) * 1604509416404629581060776268527628025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G013082E2LogArgument / pow2z q11EdgeS003G013082E2LogK) = N3.frac (332306341041591012806902311290945046769121) (401127354101157395265194067131907006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (401127354101157395265194067131907006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (910869533636 : Int) * 401127354101157395265194067131907006250000 ≤ (332306341041591012806902311290945046769121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162461215129788584249441424222243137704896 rfl
  have hInt19 : (332306341041591012806902311290945046769121 : Int) * 1099511627776 < ((910869533636 : Int)+1) * 401127354101157395265194067131907006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 238666138971368811015752642909663868545103 rfl
  have hBridge20 : (rdn (q11EdgeS003G013082E2LogArgument / pow2z q11EdgeS003G013082E2LogK)) = N3.frac (910869533636) 1099511627776 := root129_rdn_cert (910869533636 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G013082E2LogDown = N3.frac (227717383409) (274877906944) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (910869533636 : Int) * 274877906944 = (227717383409 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G013082E2LogArgument / pow2z q11EdgeS003G013082E2LogK)) = q11EdgeS003G013082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G013082E2LogUp_exact : rup (q11EdgeS003G013082E2LogArgument / pow2z q11EdgeS003G013082E2LogK) = q11EdgeS003G013082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS003G013082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G013082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G013082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G013082E2LogArgument = N3.frac (332306341041591012806902311290945046769121) (1604509416404629581060776268527628025000000) := rfl
  have hInt18 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (401127354101157395265194067131907006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (332306341041591012806902311290945046769121 : Int) * 4 * (401127354101157395265194067131907006250000 : Int) = (332306341041591012806902311290945046769121 : Int) * 1604509416404629581060776268527628025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G013082E2LogArgument / pow2z q11EdgeS003G013082E2LogK) = N3.frac (332306341041591012806902311290945046769121) (401127354101157395265194067131907006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (401127354101157395265194067131907006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((910869533637 : Int)-1) * 401127354101157395265194067131907006250000 < (332306341041591012806902311290945046769121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162461215129788584249441424222243137704895 rfl
  have hInt26 : (332306341041591012806902311290945046769121 : Int) * 1099511627776 ≤ (910869533637 : Int) * 401127354101157395265194067131907006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 238666138971368811015752642909663868545104 rfl
  have hBridge27 : (rup (q11EdgeS003G013082E2LogArgument / pow2z q11EdgeS003G013082E2LogK)) = N3.frac (910869533637) 1099511627776 := root129_rup_cert (910869533637 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G013082E2LogUp = N3.frac (910869533637) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (910869533637 : Int) * 1099511627776 = (910869533637 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G013082E2LogArgument / pow2z q11EdgeS003G013082E2LogK)) = q11EdgeS003G013082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G013082E2LogY_exact : logCoordinate q11EdgeS003G013082E2LogDown = q11EdgeS003G013082E2LogY := by
  have hBridge1 : q11EdgeS003G013082E2LogDown = N3.frac (227717383409) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((227717383409 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-47160523535 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G013082E2LogDown - (1 : Rat)) = N3.frac (-47160523535) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((227717383409 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (502595290353 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G013082E2LogDown + (1 : Rat)) = N3.frac (502595290353) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-47160523535 : Int) * 274877906944 * (502595290353 : Int) = (-47160523535 : Int) * 274877906944 * (502595290353 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G013082E2LogDown - (1 : Rat)) / (q11EdgeS003G013082E2LogDown + (1 : Rat))) = N3.frac (-47160523535) (502595290353) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G013082E2LogDown = ((q11EdgeS003G013082E2LogDown - (1 : Rat)) / (q11EdgeS003G013082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G013082E2LogDown = N3.frac (-47160523535) (502595290353) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G013082E2LogY = N3.frac (-47160523535) (502595290353) := rfl
  have hInt23 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-47160523535 : Int) * 502595290353 = (-47160523535 : Int) * 502595290353 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G013082E2LogDown = q11EdgeS003G013082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G013082E2LogH0 : Rat := ((26474827229320976359193321256948807577169597957268107921314204042316800330895030149893724051873602447317274150518062516 : Rat) / 26396941926668411734392508949414324802315385513764686041064980941217710689837890162596334133651371481980827507127992591)
def q11EdgeS003G013082E2LogH1 : Rat := ((35018559449308571683419959654845900442416940907343617090750082457388520463293538711949528477253 : Rat) / 104500119641495727028942213486420447010521649621665462005223548617955232915049321108064268130799)
def q11EdgeS003G013082E2LogH2 : Rat := ((416314437729133601541155556825427638620119766729833987147931038441365536 : Rat) / 2068473506405365162857852018225468288944864210603439891660246658672044555)
def q11EdgeS003G013082E2LogH3 : Rat := ((235575630891918210124114958099464638117348956797 : Rat) / 1637733109351171722150098074286899104719071887279)
def q11EdgeS003G013082E2LogH4 : Rat := ((103653308131705100873212 : Rat) / 926207428245060041170233)
def q11EdgeS003G013082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082E2LogP1 : Rat := ((2224114980095288896225 : Rat) / 252602025885016374864609)
def q11EdgeS003G013082E2LogP2 : Rat := ((4946687444684267323052455874743778819250625 : Rat) / 63807783481214482681172652244944120963080722881)
def q11EdgeS003G013082E2LogP3 : Rat := ((11002001647571564710099496013643146151781878975234425837891390625 : Rat) / 16117975374587261009281963778380272381388552290416414740209714223418529)
def q11EdgeS003G013082E2LogP4 : Rat := ((24469716675396966287034372227315548815576273659205587082259916050808353894086562890625 : Rat) / 4071433232785547806322423902068329104306038296948005013190527868232022061625298224989516940161)
def q11EdgeS003G013082E2LogP5 : Rat := ((54423463416437882458485180576873519165821141019434930333633013745566966684021947003327853194951701650390625 : Rat) / 1028452282857210846794513335691467200090209825211611144457077179527962754149528188153103927285118369427824448329662049)
def q11EdgeS003G013082E2LogP6 : Rat := ((121044040253167424373090151569774777784709990144760178963801609478763060069129468221009387815755497549870299306513733496337890625 : Rat) / 259789130175801356847779030697609318448331649345982765413175325661830479884621644521016301860192864284068703930445057384938956697251100523841)
theorem q11EdgeS003G013082E2LogH6_exact : hsum (q11EdgeS003G013082E2LogY ^ 2) 6 0 = q11EdgeS003G013082E2LogH6 := by
  have hBridge1 : q11EdgeS003G013082E2LogY = N3.frac (-47160523535) (502595290353) := rfl
  have hInt2 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-47160523535 : Int) * (-47160523535 : Int) * (252602025885016374864609 : Int) = (2224114980095288896225 : Int) * 502595290353 * 502595290353 := rfl
  have hBridge6 : (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogY) = N3.frac (2224114980095288896225) (252602025885016374864609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082E2LogY ^ 2) = (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogY) := pow_two q11EdgeS003G013082E2LogY
  have hBridge8 : (q11EdgeS003G013082E2LogY ^ 2) = N3.frac (2224114980095288896225) (252602025885016374864609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G013082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G013082E2LogH5_exact : hsum (q11EdgeS003G013082E2LogY ^ 2) 5 1 = q11EdgeS003G013082E2LogH5 := by
  have hBridge1 : q11EdgeS003G013082E2LogY = N3.frac (-47160523535) (502595290353) := rfl
  have hInt2 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-47160523535 : Int) * (-47160523535 : Int) * (252602025885016374864609 : Int) = (2224114980095288896225 : Int) * 502595290353 * 502595290353 := rfl
  have hBridge6 : (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogY) = N3.frac (2224114980095288896225) (252602025885016374864609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082E2LogY ^ 2) = (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogY) := pow_two q11EdgeS003G013082E2LogY
  have hBridge8 : (q11EdgeS003G013082E2LogY ^ 2) = N3.frac (2224114980095288896225) (252602025885016374864609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2224114980095288896225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 252602025885016374864609 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G013082E2LogY ^ 2) * q11EdgeS003G013082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082E2LogY ^ 2) * q11EdgeS003G013082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082E2LogY ^ 2) * q11EdgeS003G013082E2LogH6)) = q11EdgeS003G013082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082E2LogY ^ 2) 5 0 q11EdgeS003G013082E2LogH6 q11EdgeS003G013082E2LogH5 q11EdgeS003G013082E2LogH6_exact hBridge32
theorem q11EdgeS003G013082E2LogH4_exact : hsum (q11EdgeS003G013082E2LogY ^ 2) 4 2 = q11EdgeS003G013082E2LogH4 := by
  have hBridge1 : q11EdgeS003G013082E2LogY = N3.frac (-47160523535) (502595290353) := rfl
  have hInt2 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-47160523535 : Int) * (-47160523535 : Int) * (252602025885016374864609 : Int) = (2224114980095288896225 : Int) * 502595290353 * 502595290353 := rfl
  have hBridge6 : (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogY) = N3.frac (2224114980095288896225) (252602025885016374864609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082E2LogY ^ 2) = (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogY) := pow_two q11EdgeS003G013082E2LogY
  have hBridge8 : (q11EdgeS003G013082E2LogY ^ 2) = N3.frac (2224114980095288896225) (252602025885016374864609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082E2LogH4 = N3.frac (103653308131705100873212) (926207428245060041170233) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2778622284735180123510699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2224114980095288896225 : Int) * (1 : Int) * (2778622284735180123510699 : Int) = (2224114980095288896225 : Int) * 252602025885016374864609 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G013082E2LogY ^ 2) * q11EdgeS003G013082E2LogH5) = N3.frac (2224114980095288896225) (2778622284735180123510699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2778622284735180123510699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (926207428245060041170233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2778622284735180123510699 + (2224114980095288896225 : Int) * 9) * (926207428245060041170233 : Int) = (103653308131705100873212 : Int) * 9 * 2778622284735180123510699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082E2LogY ^ 2) * q11EdgeS003G013082E2LogH5)) = N3.frac (103653308131705100873212) (926207428245060041170233) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (926207428245060041170233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (926207428245060041170233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (103653308131705100873212 : Int) * 926207428245060041170233 = (103653308131705100873212 : Int) * 926207428245060041170233 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082E2LogY ^ 2) * q11EdgeS003G013082E2LogH5)) = q11EdgeS003G013082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082E2LogY ^ 2) 4 1 q11EdgeS003G013082E2LogH5 q11EdgeS003G013082E2LogH4 q11EdgeS003G013082E2LogH5_exact hBridge32
theorem q11EdgeS003G013082E2LogH3_exact : hsum (q11EdgeS003G013082E2LogY ^ 2) 3 3 = q11EdgeS003G013082E2LogH3 := by
  have hBridge1 : q11EdgeS003G013082E2LogY = N3.frac (-47160523535) (502595290353) := rfl
  have hInt2 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-47160523535 : Int) * (-47160523535 : Int) * (252602025885016374864609 : Int) = (2224114980095288896225 : Int) * 502595290353 * 502595290353 := rfl
  have hBridge6 : (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogY) = N3.frac (2224114980095288896225) (252602025885016374864609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082E2LogY ^ 2) = (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogY) := pow_two q11EdgeS003G013082E2LogY
  have hBridge8 : (q11EdgeS003G013082E2LogY ^ 2) = N3.frac (2224114980095288896225) (252602025885016374864609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082E2LogH3 = N3.frac (235575630891918210124114958099464638117348956797) (1637733109351171722150098074286899104719071887279) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082E2LogH4 = N3.frac (103653308131705100873212) (926207428245060041170233) := rfl
  have hInt19 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (926207428245060041170233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (233961872764453103164299724898128443531295983897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2224114980095288896225 : Int) * (103653308131705100873212 : Int) * (233961872764453103164299724898128443531295983897 : Int) = (230536875352158137116461885905170655150424700 : Int) * 252602025885016374864609 * 926207428245060041170233 := rfl
  have hBridge23 : ((q11EdgeS003G013082E2LogY ^ 2) * q11EdgeS003G013082E2LogH4) = N3.frac (230536875352158137116461885905170655150424700) (233961872764453103164299724898128443531295983897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (233961872764453103164299724898128443531295983897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1637733109351171722150098074286899104719071887279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 233961872764453103164299724898128443531295983897 + (230536875352158137116461885905170655150424700 : Int) * 7) * (1637733109351171722150098074286899104719071887279 : Int) = (235575630891918210124114958099464638117348956797 : Int) * 7 * 233961872764453103164299724898128443531295983897 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082E2LogY ^ 2) * q11EdgeS003G013082E2LogH4)) = N3.frac (235575630891918210124114958099464638117348956797) (1637733109351171722150098074286899104719071887279) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1637733109351171722150098074286899104719071887279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1637733109351171722150098074286899104719071887279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (235575630891918210124114958099464638117348956797 : Int) * 1637733109351171722150098074286899104719071887279 = (235575630891918210124114958099464638117348956797 : Int) * 1637733109351171722150098074286899104719071887279 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082E2LogY ^ 2) * q11EdgeS003G013082E2LogH4)) = q11EdgeS003G013082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082E2LogY ^ 2) 3 2 q11EdgeS003G013082E2LogH4 q11EdgeS003G013082E2LogH3 q11EdgeS003G013082E2LogH4_exact hBridge32
theorem q11EdgeS003G013082E2LogH2_exact : hsum (q11EdgeS003G013082E2LogY ^ 2) 2 4 = q11EdgeS003G013082E2LogH2 := by
  have hBridge1 : q11EdgeS003G013082E2LogY = N3.frac (-47160523535) (502595290353) := rfl
  have hInt2 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-47160523535 : Int) * (-47160523535 : Int) * (252602025885016374864609 : Int) = (2224114980095288896225 : Int) * 502595290353 * 502595290353 := rfl
  have hBridge6 : (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogY) = N3.frac (2224114980095288896225) (252602025885016374864609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082E2LogY ^ 2) = (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogY) := pow_two q11EdgeS003G013082E2LogY
  have hBridge8 : (q11EdgeS003G013082E2LogY ^ 2) = N3.frac (2224114980095288896225) (252602025885016374864609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082E2LogH2 = N3.frac (416314437729133601541155556825427638620119766729833987147931038441365536) (2068473506405365162857852018225468288944864210603439891660246658672044555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082E2LogH3 = N3.frac (235575630891918210124114958099464638117348956797) (1637733109351171722150098074286899104719071887279) := rfl
  have hInt19 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1637733109351171722150098074286899104719071887279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (413694701281073032571570403645093657788972842120687978332049331734408911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2224114980095288896225 : Int) * (235575630891918210124114958099464638117348956797 : Int) * (413694701281073032571570403645093657788972842120687978332049331734408911 : Int) = (523947289612113793917030636066796166229384921829201763176341341391325 : Int) * 252602025885016374864609 * 1637733109351171722150098074286899104719071887279 := rfl
  have hBridge23 : ((q11EdgeS003G013082E2LogY ^ 2) * q11EdgeS003G013082E2LogH3) = N3.frac (523947289612113793917030636066796166229384921829201763176341341391325) (413694701281073032571570403645093657788972842120687978332049331734408911) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (413694701281073032571570403645093657788972842120687978332049331734408911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2068473506405365162857852018225468288944864210603439891660246658672044555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 413694701281073032571570403645093657788972842120687978332049331734408911 + (523947289612113793917030636066796166229384921829201763176341341391325 : Int) * 5) * (2068473506405365162857852018225468288944864210603439891660246658672044555 : Int) = (416314437729133601541155556825427638620119766729833987147931038441365536 : Int) * 5 * 413694701281073032571570403645093657788972842120687978332049331734408911 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082E2LogY ^ 2) * q11EdgeS003G013082E2LogH3)) = N3.frac (416314437729133601541155556825427638620119766729833987147931038441365536) (2068473506405365162857852018225468288944864210603439891660246658672044555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2068473506405365162857852018225468288944864210603439891660246658672044555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2068473506405365162857852018225468288944864210603439891660246658672044555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (416314437729133601541155556825427638620119766729833987147931038441365536 : Int) * 2068473506405365162857852018225468288944864210603439891660246658672044555 = (416314437729133601541155556825427638620119766729833987147931038441365536 : Int) * 2068473506405365162857852018225468288944864210603439891660246658672044555 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082E2LogY ^ 2) * q11EdgeS003G013082E2LogH3)) = q11EdgeS003G013082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082E2LogY ^ 2) 2 3 q11EdgeS003G013082E2LogH3 q11EdgeS003G013082E2LogH2 q11EdgeS003G013082E2LogH3_exact hBridge32
theorem q11EdgeS003G013082E2LogH1_exact : hsum (q11EdgeS003G013082E2LogY ^ 2) 1 5 = q11EdgeS003G013082E2LogH1 := by
  have hBridge1 : q11EdgeS003G013082E2LogY = N3.frac (-47160523535) (502595290353) := rfl
  have hInt2 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-47160523535 : Int) * (-47160523535 : Int) * (252602025885016374864609 : Int) = (2224114980095288896225 : Int) * 502595290353 * 502595290353 := rfl
  have hBridge6 : (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogY) = N3.frac (2224114980095288896225) (252602025885016374864609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082E2LogY ^ 2) = (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogY) := pow_two q11EdgeS003G013082E2LogY
  have hBridge8 : (q11EdgeS003G013082E2LogY ^ 2) = N3.frac (2224114980095288896225) (252602025885016374864609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082E2LogH1 = N3.frac (35018559449308571683419959654845900442416940907343617090750082457388520463293538711949528477253) (104500119641495727028942213486420447010521649621665462005223548617955232915049321108064268130799) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082E2LogH2 = N3.frac (416314437729133601541155556825427638620119766729833987147931038441365536) (2068473506405365162857852018225468288944864210603439891660246658672044555) := rfl
  have hInt19 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2068473506405365162857852018225468288944864210603439891660246658672044555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (104500119641495727028942213486420447010521649621665462005223548617955232915049321108064268130799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2224114980095288896225 : Int) * (416314437729133601541155556825427638620119766729833987147931038441365536 : Int) * (104500119641495727028942213486420447010521649621665462005223548617955232915049321108064268130799 : Int) = (185186235476662673772555159372418105576391033455129755675566251403442824943765009261439100320 : Int) * 252602025885016374864609 * 2068473506405365162857852018225468288944864210603439891660246658672044555 := rfl
  have hBridge23 : ((q11EdgeS003G013082E2LogY ^ 2) * q11EdgeS003G013082E2LogH2) = N3.frac (185186235476662673772555159372418105576391033455129755675566251403442824943765009261439100320) (104500119641495727028942213486420447010521649621665462005223548617955232915049321108064268130799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (104500119641495727028942213486420447010521649621665462005223548617955232915049321108064268130799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (104500119641495727028942213486420447010521649621665462005223548617955232915049321108064268130799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 104500119641495727028942213486420447010521649621665462005223548617955232915049321108064268130799 + (185186235476662673772555159372418105576391033455129755675566251403442824943765009261439100320 : Int) * 3) * (104500119641495727028942213486420447010521649621665462005223548617955232915049321108064268130799 : Int) = (35018559449308571683419959654845900442416940907343617090750082457388520463293538711949528477253 : Int) * 3 * 104500119641495727028942213486420447010521649621665462005223548617955232915049321108064268130799 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082E2LogY ^ 2) * q11EdgeS003G013082E2LogH2)) = N3.frac (35018559449308571683419959654845900442416940907343617090750082457388520463293538711949528477253) (104500119641495727028942213486420447010521649621665462005223548617955232915049321108064268130799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104500119641495727028942213486420447010521649621665462005223548617955232915049321108064268130799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (104500119641495727028942213486420447010521649621665462005223548617955232915049321108064268130799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35018559449308571683419959654845900442416940907343617090750082457388520463293538711949528477253 : Int) * 104500119641495727028942213486420447010521649621665462005223548617955232915049321108064268130799 = (35018559449308571683419959654845900442416940907343617090750082457388520463293538711949528477253 : Int) * 104500119641495727028942213486420447010521649621665462005223548617955232915049321108064268130799 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082E2LogY ^ 2) * q11EdgeS003G013082E2LogH2)) = q11EdgeS003G013082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082E2LogY ^ 2) 1 4 q11EdgeS003G013082E2LogH2 q11EdgeS003G013082E2LogH1 q11EdgeS003G013082E2LogH2_exact hBridge32
theorem q11EdgeS003G013082E2LogH0_exact : hsum (q11EdgeS003G013082E2LogY ^ 2) 0 6 = q11EdgeS003G013082E2LogH0 := by
  have hBridge1 : q11EdgeS003G013082E2LogY = N3.frac (-47160523535) (502595290353) := rfl
  have hInt2 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-47160523535 : Int) * (-47160523535 : Int) * (252602025885016374864609 : Int) = (2224114980095288896225 : Int) * 502595290353 * 502595290353 := rfl
  have hBridge6 : (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogY) = N3.frac (2224114980095288896225) (252602025885016374864609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082E2LogY ^ 2) = (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogY) := pow_two q11EdgeS003G013082E2LogY
  have hBridge8 : (q11EdgeS003G013082E2LogY ^ 2) = N3.frac (2224114980095288896225) (252602025885016374864609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082E2LogH0 = N3.frac (26474827229320976359193321256948807577169597957268107921314204042316800330895030149893724051873602447317274150518062516) (26396941926668411734392508949414324802315385513764686041064980941217710689837890162596334133651371481980827507127992591) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082E2LogH1 = N3.frac (35018559449308571683419959654845900442416940907343617090750082457388520463293538711949528477253) (104500119641495727028942213486420447010521649621665462005223548617955232915049321108064268130799) := rfl
  have hInt19 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (104500119641495727028942213486420447010521649621665462005223548617955232915049321108064268130799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26396941926668411734392508949414324802315385513764686041064980941217710689837890162596334133651371481980827507127992591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2224114980095288896225 : Int) * (35018559449308571683419959654845900442416940907343617090750082457388520463293538711949528477253 : Int) * (26396941926668411734392508949414324802315385513764686041064980941217710689837890162596334133651371481980827507127992591 : Int) = (77885302652564624800812307534482774854212443503421880249223101099089641057139987297389918222230965336446643390069925 : Int) * 252602025885016374864609 * 104500119641495727028942213486420447010521649621665462005223548617955232915049321108064268130799 := rfl
  have hBridge23 : ((q11EdgeS003G013082E2LogY ^ 2) * q11EdgeS003G013082E2LogH1) = N3.frac (77885302652564624800812307534482774854212443503421880249223101099089641057139987297389918222230965336446643390069925) (26396941926668411734392508949414324802315385513764686041064980941217710689837890162596334133651371481980827507127992591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26396941926668411734392508949414324802315385513764686041064980941217710689837890162596334133651371481980827507127992591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26396941926668411734392508949414324802315385513764686041064980941217710689837890162596334133651371481980827507127992591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26396941926668411734392508949414324802315385513764686041064980941217710689837890162596334133651371481980827507127992591 + (77885302652564624800812307534482774854212443503421880249223101099089641057139987297389918222230965336446643390069925 : Int) * 1) * (26396941926668411734392508949414324802315385513764686041064980941217710689837890162596334133651371481980827507127992591 : Int) = (26474827229320976359193321256948807577169597957268107921314204042316800330895030149893724051873602447317274150518062516 : Int) * 1 * 26396941926668411734392508949414324802315385513764686041064980941217710689837890162596334133651371481980827507127992591 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082E2LogY ^ 2) * q11EdgeS003G013082E2LogH1)) = N3.frac (26474827229320976359193321256948807577169597957268107921314204042316800330895030149893724051873602447317274150518062516) (26396941926668411734392508949414324802315385513764686041064980941217710689837890162596334133651371481980827507127992591) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26396941926668411734392508949414324802315385513764686041064980941217710689837890162596334133651371481980827507127992591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26396941926668411734392508949414324802315385513764686041064980941217710689837890162596334133651371481980827507127992591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26474827229320976359193321256948807577169597957268107921314204042316800330895030149893724051873602447317274150518062516 : Int) * 26396941926668411734392508949414324802315385513764686041064980941217710689837890162596334133651371481980827507127992591 = (26474827229320976359193321256948807577169597957268107921314204042316800330895030149893724051873602447317274150518062516 : Int) * 26396941926668411734392508949414324802315385513764686041064980941217710689837890162596334133651371481980827507127992591 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082E2LogY ^ 2) * q11EdgeS003G013082E2LogH1)) = q11EdgeS003G013082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082E2LogY ^ 2) 0 5 q11EdgeS003G013082E2LogH1 q11EdgeS003G013082E2LogH0 q11EdgeS003G013082E2LogH1_exact hBridge32
theorem q11EdgeS003G013082E2LogP0_exact : (q11EdgeS003G013082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G013082E2LogP0 := by
  have hBridge1 : q11EdgeS003G013082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G013082E2LogP1_exact : (q11EdgeS003G013082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G013082E2LogP1 := by
  have hBridge1 : q11EdgeS003G013082E2LogP1 = N3.frac (2224114980095288896225) (252602025885016374864609) := rfl
  have hBridge2 : q11EdgeS003G013082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082E2LogY = N3.frac (-47160523535) (502595290353) := rfl
  have hInt4 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-47160523535 : Int) * (-47160523535 : Int) * (252602025885016374864609 : Int) = (2224114980095288896225 : Int) * 502595290353 * 502595290353 := rfl
  have hBridge8 : (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogY) = N3.frac (2224114980095288896225) (252602025885016374864609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082E2LogY ^ 2) = (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogY) := pow_two q11EdgeS003G013082E2LogY
  have hBridge10 : (q11EdgeS003G013082E2LogY ^ 2) = N3.frac (2224114980095288896225) (252602025885016374864609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2224114980095288896225 : Int) * (252602025885016374864609 : Int) = (2224114980095288896225 : Int) * 1 * 252602025885016374864609 := rfl
  have hBridge15 : (q11EdgeS003G013082E2LogP0 * (q11EdgeS003G013082E2LogY ^ 2)) = N3.frac (2224114980095288896225) (252602025885016374864609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2224114980095288896225 : Int) * 252602025885016374864609 = (2224114980095288896225 : Int) * 252602025885016374864609 := rfl
  have hBridge19 : (q11EdgeS003G013082E2LogP0 * (q11EdgeS003G013082E2LogY ^ 2)) = q11EdgeS003G013082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082E2LogY ^ 2) 0 q11EdgeS003G013082E2LogP0 q11EdgeS003G013082E2LogP1 q11EdgeS003G013082E2LogP0_exact hBridge19
theorem q11EdgeS003G013082E2LogP2_exact : (q11EdgeS003G013082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G013082E2LogP2 := by
  have hBridge1 : q11EdgeS003G013082E2LogP2 = N3.frac (4946687444684267323052455874743778819250625) (63807783481214482681172652244944120963080722881) := rfl
  have hBridge2 : q11EdgeS003G013082E2LogP1 = N3.frac (2224114980095288896225) (252602025885016374864609) := rfl
  have hBridge3 : q11EdgeS003G013082E2LogY = N3.frac (-47160523535) (502595290353) := rfl
  have hInt4 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-47160523535 : Int) * (-47160523535 : Int) * (252602025885016374864609 : Int) = (2224114980095288896225 : Int) * 502595290353 * 502595290353 := rfl
  have hBridge8 : (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogY) = N3.frac (2224114980095288896225) (252602025885016374864609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082E2LogY ^ 2) = (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogY) := pow_two q11EdgeS003G013082E2LogY
  have hBridge10 : (q11EdgeS003G013082E2LogY ^ 2) = N3.frac (2224114980095288896225) (252602025885016374864609) := hBridge9.trans hBridge8
  have hInt11 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63807783481214482681172652244944120963080722881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2224114980095288896225 : Int) * (2224114980095288896225 : Int) * (63807783481214482681172652244944120963080722881 : Int) = (4946687444684267323052455874743778819250625 : Int) * 252602025885016374864609 * 252602025885016374864609 := rfl
  have hBridge15 : (q11EdgeS003G013082E2LogP1 * (q11EdgeS003G013082E2LogY ^ 2)) = N3.frac (4946687444684267323052455874743778819250625) (63807783481214482681172652244944120963080722881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63807783481214482681172652244944120963080722881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63807783481214482681172652244944120963080722881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4946687444684267323052455874743778819250625 : Int) * 63807783481214482681172652244944120963080722881 = (4946687444684267323052455874743778819250625 : Int) * 63807783481214482681172652244944120963080722881 := rfl
  have hBridge19 : (q11EdgeS003G013082E2LogP1 * (q11EdgeS003G013082E2LogY ^ 2)) = q11EdgeS003G013082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082E2LogY ^ 2) 1 q11EdgeS003G013082E2LogP1 q11EdgeS003G013082E2LogP2 q11EdgeS003G013082E2LogP1_exact hBridge19
theorem q11EdgeS003G013082E2LogP3_exact : (q11EdgeS003G013082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G013082E2LogP3 := by
  have hBridge1 : q11EdgeS003G013082E2LogP3 = N3.frac (11002001647571564710099496013643146151781878975234425837891390625) (16117975374587261009281963778380272381388552290416414740209714223418529) := rfl
  have hBridge2 : q11EdgeS003G013082E2LogP2 = N3.frac (4946687444684267323052455874743778819250625) (63807783481214482681172652244944120963080722881) := rfl
  have hBridge3 : q11EdgeS003G013082E2LogY = N3.frac (-47160523535) (502595290353) := rfl
  have hInt4 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-47160523535 : Int) * (-47160523535 : Int) * (252602025885016374864609 : Int) = (2224114980095288896225 : Int) * 502595290353 * 502595290353 := rfl
  have hBridge8 : (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogY) = N3.frac (2224114980095288896225) (252602025885016374864609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082E2LogY ^ 2) = (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogY) := pow_two q11EdgeS003G013082E2LogY
  have hBridge10 : (q11EdgeS003G013082E2LogY ^ 2) = N3.frac (2224114980095288896225) (252602025885016374864609) := hBridge9.trans hBridge8
  have hInt11 : (63807783481214482681172652244944120963080722881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16117975374587261009281963778380272381388552290416414740209714223418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4946687444684267323052455874743778819250625 : Int) * (2224114980095288896225 : Int) * (16117975374587261009281963778380272381388552290416414740209714223418529 : Int) = (11002001647571564710099496013643146151781878975234425837891390625 : Int) * 63807783481214482681172652244944120963080722881 * 252602025885016374864609 := rfl
  have hBridge15 : (q11EdgeS003G013082E2LogP2 * (q11EdgeS003G013082E2LogY ^ 2)) = N3.frac (11002001647571564710099496013643146151781878975234425837891390625) (16117975374587261009281963778380272381388552290416414740209714223418529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16117975374587261009281963778380272381388552290416414740209714223418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16117975374587261009281963778380272381388552290416414740209714223418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11002001647571564710099496013643146151781878975234425837891390625 : Int) * 16117975374587261009281963778380272381388552290416414740209714223418529 = (11002001647571564710099496013643146151781878975234425837891390625 : Int) * 16117975374587261009281963778380272381388552290416414740209714223418529 := rfl
  have hBridge19 : (q11EdgeS003G013082E2LogP2 * (q11EdgeS003G013082E2LogY ^ 2)) = q11EdgeS003G013082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082E2LogY ^ 2) 2 q11EdgeS003G013082E2LogP2 q11EdgeS003G013082E2LogP3 q11EdgeS003G013082E2LogP2_exact hBridge19
theorem q11EdgeS003G013082E2LogP4_exact : (q11EdgeS003G013082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G013082E2LogP4 := by
  have hBridge1 : q11EdgeS003G013082E2LogP4 = N3.frac (24469716675396966287034372227315548815576273659205587082259916050808353894086562890625) (4071433232785547806322423902068329104306038296948005013190527868232022061625298224989516940161) := rfl
  have hBridge2 : q11EdgeS003G013082E2LogP3 = N3.frac (11002001647571564710099496013643146151781878975234425837891390625) (16117975374587261009281963778380272381388552290416414740209714223418529) := rfl
  have hBridge3 : q11EdgeS003G013082E2LogY = N3.frac (-47160523535) (502595290353) := rfl
  have hInt4 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-47160523535 : Int) * (-47160523535 : Int) * (252602025885016374864609 : Int) = (2224114980095288896225 : Int) * 502595290353 * 502595290353 := rfl
  have hBridge8 : (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogY) = N3.frac (2224114980095288896225) (252602025885016374864609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082E2LogY ^ 2) = (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogY) := pow_two q11EdgeS003G013082E2LogY
  have hBridge10 : (q11EdgeS003G013082E2LogY ^ 2) = N3.frac (2224114980095288896225) (252602025885016374864609) := hBridge9.trans hBridge8
  have hInt11 : (16117975374587261009281963778380272381388552290416414740209714223418529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4071433232785547806322423902068329104306038296948005013190527868232022061625298224989516940161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11002001647571564710099496013643146151781878975234425837891390625 : Int) * (2224114980095288896225 : Int) * (4071433232785547806322423902068329104306038296948005013190527868232022061625298224989516940161 : Int) = (24469716675396966287034372227315548815576273659205587082259916050808353894086562890625 : Int) * 16117975374587261009281963778380272381388552290416414740209714223418529 * 252602025885016374864609 := rfl
  have hBridge15 : (q11EdgeS003G013082E2LogP3 * (q11EdgeS003G013082E2LogY ^ 2)) = N3.frac (24469716675396966287034372227315548815576273659205587082259916050808353894086562890625) (4071433232785547806322423902068329104306038296948005013190527868232022061625298224989516940161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4071433232785547806322423902068329104306038296948005013190527868232022061625298224989516940161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4071433232785547806322423902068329104306038296948005013190527868232022061625298224989516940161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24469716675396966287034372227315548815576273659205587082259916050808353894086562890625 : Int) * 4071433232785547806322423902068329104306038296948005013190527868232022061625298224989516940161 = (24469716675396966287034372227315548815576273659205587082259916050808353894086562890625 : Int) * 4071433232785547806322423902068329104306038296948005013190527868232022061625298224989516940161 := rfl
  have hBridge19 : (q11EdgeS003G013082E2LogP3 * (q11EdgeS003G013082E2LogY ^ 2)) = q11EdgeS003G013082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082E2LogY ^ 2) 3 q11EdgeS003G013082E2LogP3 q11EdgeS003G013082E2LogP4 q11EdgeS003G013082E2LogP3_exact hBridge19
theorem q11EdgeS003G013082E2LogP5_exact : (q11EdgeS003G013082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G013082E2LogP5 := by
  have hBridge1 : q11EdgeS003G013082E2LogP5 = N3.frac (54423463416437882458485180576873519165821141019434930333633013745566966684021947003327853194951701650390625) (1028452282857210846794513335691467200090209825211611144457077179527962754149528188153103927285118369427824448329662049) := rfl
  have hBridge2 : q11EdgeS003G013082E2LogP4 = N3.frac (24469716675396966287034372227315548815576273659205587082259916050808353894086562890625) (4071433232785547806322423902068329104306038296948005013190527868232022061625298224989516940161) := rfl
  have hBridge3 : q11EdgeS003G013082E2LogY = N3.frac (-47160523535) (502595290353) := rfl
  have hInt4 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-47160523535 : Int) * (-47160523535 : Int) * (252602025885016374864609 : Int) = (2224114980095288896225 : Int) * 502595290353 * 502595290353 := rfl
  have hBridge8 : (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogY) = N3.frac (2224114980095288896225) (252602025885016374864609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082E2LogY ^ 2) = (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogY) := pow_two q11EdgeS003G013082E2LogY
  have hBridge10 : (q11EdgeS003G013082E2LogY ^ 2) = N3.frac (2224114980095288896225) (252602025885016374864609) := hBridge9.trans hBridge8
  have hInt11 : (4071433232785547806322423902068329104306038296948005013190527868232022061625298224989516940161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1028452282857210846794513335691467200090209825211611144457077179527962754149528188153103927285118369427824448329662049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24469716675396966287034372227315548815576273659205587082259916050808353894086562890625 : Int) * (2224114980095288896225 : Int) * (1028452282857210846794513335691467200090209825211611144457077179527962754149528188153103927285118369427824448329662049 : Int) = (54423463416437882458485180576873519165821141019434930333633013745566966684021947003327853194951701650390625 : Int) * 4071433232785547806322423902068329104306038296948005013190527868232022061625298224989516940161 * 252602025885016374864609 := rfl
  have hBridge15 : (q11EdgeS003G013082E2LogP4 * (q11EdgeS003G013082E2LogY ^ 2)) = N3.frac (54423463416437882458485180576873519165821141019434930333633013745566966684021947003327853194951701650390625) (1028452282857210846794513335691467200090209825211611144457077179527962754149528188153103927285118369427824448329662049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1028452282857210846794513335691467200090209825211611144457077179527962754149528188153103927285118369427824448329662049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1028452282857210846794513335691467200090209825211611144457077179527962754149528188153103927285118369427824448329662049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54423463416437882458485180576873519165821141019434930333633013745566966684021947003327853194951701650390625 : Int) * 1028452282857210846794513335691467200090209825211611144457077179527962754149528188153103927285118369427824448329662049 = (54423463416437882458485180576873519165821141019434930333633013745566966684021947003327853194951701650390625 : Int) * 1028452282857210846794513335691467200090209825211611144457077179527962754149528188153103927285118369427824448329662049 := rfl
  have hBridge19 : (q11EdgeS003G013082E2LogP4 * (q11EdgeS003G013082E2LogY ^ 2)) = q11EdgeS003G013082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082E2LogY ^ 2) 4 q11EdgeS003G013082E2LogP4 q11EdgeS003G013082E2LogP5 q11EdgeS003G013082E2LogP4_exact hBridge19
theorem q11EdgeS003G013082E2LogP6_exact : (q11EdgeS003G013082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G013082E2LogP6 := by
  have hBridge1 : q11EdgeS003G013082E2LogP6 = N3.frac (121044040253167424373090151569774777784709990144760178963801609478763060069129468221009387815755497549870299306513733496337890625) (259789130175801356847779030697609318448331649345982765413175325661830479884621644521016301860192864284068703930445057384938956697251100523841) := rfl
  have hBridge2 : q11EdgeS003G013082E2LogP5 = N3.frac (54423463416437882458485180576873519165821141019434930333633013745566966684021947003327853194951701650390625) (1028452282857210846794513335691467200090209825211611144457077179527962754149528188153103927285118369427824448329662049) := rfl
  have hBridge3 : q11EdgeS003G013082E2LogY = N3.frac (-47160523535) (502595290353) := rfl
  have hInt4 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-47160523535 : Int) * (-47160523535 : Int) * (252602025885016374864609 : Int) = (2224114980095288896225 : Int) * 502595290353 * 502595290353 := rfl
  have hBridge8 : (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogY) = N3.frac (2224114980095288896225) (252602025885016374864609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082E2LogY ^ 2) = (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogY) := pow_two q11EdgeS003G013082E2LogY
  have hBridge10 : (q11EdgeS003G013082E2LogY ^ 2) = N3.frac (2224114980095288896225) (252602025885016374864609) := hBridge9.trans hBridge8
  have hInt11 : (1028452282857210846794513335691467200090209825211611144457077179527962754149528188153103927285118369427824448329662049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (259789130175801356847779030697609318448331649345982765413175325661830479884621644521016301860192864284068703930445057384938956697251100523841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54423463416437882458485180576873519165821141019434930333633013745566966684021947003327853194951701650390625 : Int) * (2224114980095288896225 : Int) * (259789130175801356847779030697609318448331649345982765413175325661830479884621644521016301860192864284068703930445057384938956697251100523841 : Int) = (121044040253167424373090151569774777784709990144760178963801609478763060069129468221009387815755497549870299306513733496337890625 : Int) * 1028452282857210846794513335691467200090209825211611144457077179527962754149528188153103927285118369427824448329662049 * 252602025885016374864609 := rfl
  have hBridge15 : (q11EdgeS003G013082E2LogP5 * (q11EdgeS003G013082E2LogY ^ 2)) = N3.frac (121044040253167424373090151569774777784709990144760178963801609478763060069129468221009387815755497549870299306513733496337890625) (259789130175801356847779030697609318448331649345982765413175325661830479884621644521016301860192864284068703930445057384938956697251100523841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (259789130175801356847779030697609318448331649345982765413175325661830479884621644521016301860192864284068703930445057384938956697251100523841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (259789130175801356847779030697609318448331649345982765413175325661830479884621644521016301860192864284068703930445057384938956697251100523841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121044040253167424373090151569774777784709990144760178963801609478763060069129468221009387815755497549870299306513733496337890625 : Int) * 259789130175801356847779030697609318448331649345982765413175325661830479884621644521016301860192864284068703930445057384938956697251100523841 = (121044040253167424373090151569774777784709990144760178963801609478763060069129468221009387815755497549870299306513733496337890625 : Int) * 259789130175801356847779030697609318448331649345982765413175325661830479884621644521016301860192864284068703930445057384938956697251100523841 := rfl
  have hBridge19 : (q11EdgeS003G013082E2LogP5 * (q11EdgeS003G013082E2LogY ^ 2)) = q11EdgeS003G013082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082E2LogY ^ 2) 5 q11EdgeS003G013082E2LogP5 q11EdgeS003G013082E2LogP6 q11EdgeS003G013082E2LogP5_exact hBridge19
def q11EdgeS003G013082E2LogPositive : QI := ⟨((-1731198729089 : Rat) / 1099511627776), ((-1731198729087 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G013082E2LogPositive_exact : logPos q11EdgeS003G013082E2LogArgument q11EdgeS003G013082E2LogK = q11EdgeS003G013082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G013082E2LogArgument q11EdgeS003G013082E2LogK q11EdgeS003G013082E2LogDown q11EdgeS003G013082E2LogUp q11EdgeS003G013082E2LogY q11EdgeS003G013082E2LogH0 q11EdgeS003G013082E2LogP6 q11EdgeS003G013082E2LogPositive
    q11EdgeS003G013082E2LogDown_exact q11EdgeS003G013082E2LogUp_exact q11EdgeS003G013082E2LogY_exact q11EdgeS003G013082E2LogH0_exact q11EdgeS003G013082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082E2LogDown = N3.frac (227717383409) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G013082E2LogUp = N3.frac (910869533637) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G013082E2LogY = N3.frac (-47160523535) (502595290353) := rfl
  have hBridge7 : q11EdgeS003G013082E2LogH0 = N3.frac (26474827229320976359193321256948807577169597957268107921314204042316800330895030149893724051873602447317274150518062516) (26396941926668411734392508949414324802315385513764686041064980941217710689837890162596334133651371481980827507127992591) := rfl
  have hBridge8 : q11EdgeS003G013082E2LogP6 = N3.frac (121044040253167424373090151569774777784709990144760178963801609478763060069129468221009387815755497549870299306513733496337890625) (259789130175801356847779030697609318448331649345982765413175325661830479884621644521016301860192864284068703930445057384938956697251100523841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (227717383409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227717383408 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G013082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (502595290353 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 502595290352 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-47160523535 : Int) * 1 < (0 : Int) * 502595290353 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47160523534 rfl
  have hBridge16 : q11EdgeS003G013082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G013082E2LogY) = N3.frac (47160523535) (502595290353) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-47160523535) (502595290353))
  have hInt18 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26396941926668411734392508949414324802315385513764686041064980941217710689837890162596334133651371481980827507127992591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13266978692065189629600355351499043563317150508969692458926940177491726529545026332771026934235915758062817908524202613407677774623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-47160523535 : Int) * (26474827229320976359193321256948807577169597957268107921314204042316800330895030149893724051873602447317274150518062516 : Int) * (13266978692065189629600355351499043563317150508969692458926940177491726529545026332771026934235915758062817908524202613407677774623 : Int) = (-1248566712633450747656915240753150022033293153150230527928058447867473597931070856998597550897180589061939905187554219728419314060 : Int) * 502595290353 * 26396941926668411734392508949414324802315385513764686041064980941217710689837890162596334133651371481980827507127992591 := rfl
  have hBridge22 : (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogH0) = N3.frac (-1248566712633450747656915240753150022033293153150230527928058447867473597931070856998597550897180589061939905187554219728419314060) (13266978692065189629600355351499043563317150508969692458926940177491726529545026332771026934235915758062817908524202613407677774623) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (13266978692065189629600355351499043563317150508969692458926940177491726529545026332771026934235915758062817908524202613407677774623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13266978692065189629600355351499043563317150508969692458926940177491726529545026332771026934235915758062817908524202613407677774623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1248566712633450747656915240753150022033293153150230527928058447867473597931070856998597550897180589061939905187554219728419314060 : Int) * (13266978692065189629600355351499043563317150508969692458926940177491726529545026332771026934235915758062817908524202613407677774623 : Int) = (-2497133425266901495313830481506300044066586306300461055856116895734947195862141713997195101794361178123879810375108439456838628120 : Int) * 1 * 13266978692065189629600355351499043563317150508969692458926940177491726529545026332771026934235915758062817908524202613407677774623 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogH0)) = N3.frac (-2497133425266901495313830481506300044066586306300461055856116895734947195862141713997195101794361178123879810375108439456838628120) (13266978692065189629600355351499043563317150508969692458926940177491726529545026332771026934235915758062817908524202613407677774623) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (259789130175801356847779030697609318448331649345982765413175325661830479884621644521016301860192864284068703930445057384938956697251100523841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130568793311260196879360866756649855548497684731483590536968738812703021927076741367588539844069926637430233724122425932897141830435810784728657793805873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47160523535 : Int) * (121044040253167424373090151569774777784709990144760178963801609478763060069129468221009387815755497549870299306513733496337890625 : Int) * (130568793311260196879360866756649855548497684731483590536968738812703021927076741367588539844069926637430233724122425932897141830435810784728657793805873 : Int) = (5708500309130989675442450713783080602365210653371580476953177716894084377078799012998947815540879386006293086642335107354760927132568359375 : Int) * 502595290353 * 259789130175801356847779030697609318448331649345982765413175325661830479884621644521016301860192864284068703930445057384938956697251100523841 := rfl
  have hBridge32 : ((-q11EdgeS003G013082E2LogY) * q11EdgeS003G013082E2LogP6) = N3.frac (5708500309130989675442450713783080602365210653371580476953177716894084377078799012998947815540879386006293086642335107354760927132568359375) (130568793311260196879360866756649855548497684731483590536968738812703021927076741367588539844069926637430233724122425932897141830435810784728657793805873) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (502595290353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-47160523535 : Int) * (-47160523535 : Int) * (252602025885016374864609 : Int) = (2224114980095288896225 : Int) * 502595290353 * 502595290353 := rfl
  have hBridge37 : (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogY) = N3.frac (2224114980095288896225) (252602025885016374864609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G013082E2LogY ^ 2) = (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogY) := pow_two q11EdgeS003G013082E2LogY
  have hBridge39 : (q11EdgeS003G013082E2LogY ^ 2) = N3.frac (2224114980095288896225) (252602025885016374864609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 252602025885016374864609 - (2224114980095288896225 : Int) * 1) * (252602025885016374864609 : Int) = (250377910904921085968384 : Int) * 1 * 252602025885016374864609 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G013082E2LogY ^ 2)) = N3.frac (250377910904921085968384) (252602025885016374864609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (130568793311260196879360866756649855548497684731483590536968738812703021927076741367588539844069926637430233724122425932897141830435810784728657793805873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (252602025885016374864609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (129419158789846150471015063334462500118855150886098948996624413046571383144822677814551641091143723294816649756549743902205521079606643661860178963202048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (250377910904921085968384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5708500309130989675442450713783080602365210653371580476953177716894084377078799012998947815540879386006293086642335107354760927132568359375 : Int) * 252602025885016374864609 * (129419158789846150471015063334462500118855150886098948996624413046571383144822677814551641091143723294816649756549743902205521079606643661860178963202048 : Int) = (5708500309130989675442450713783080602365210653371580476953177716894084377078799012998947815540879386006293086642335107354760927132568359375 : Int) * 130568793311260196879360866756649855548497684731483590536968738812703021927076741367588539844069926637430233724122425932897141830435810784728657793805873 * (250377910904921085968384 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G013082E2LogY) * q11EdgeS003G013082E2LogP6) / ((1 : Rat) - (q11EdgeS003G013082E2LogY ^ 2))) = N3.frac (5708500309130989675442450713783080602365210653371580476953177716894084377078799012998947815540879386006293086642335107354760927132568359375) (129419158789846150471015063334462500118855150886098948996624413046571383144822677814551641091143723294816649756549743902205521079606643661860178963202048) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (129419158789846150471015063334462500118855150886098948996624413046571383144822677814551641091143723294816649756549743902205521079606643661860178963202048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (64709579394923075235507531667231250059427575443049474498312206523285691572411338907275820545571861647408324878274871951102760539803321830930089481601024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5708500309130989675442450713783080602365210653371580476953177716894084377078799012998947815540879386006293086642335107354760927132568359375 : Int) * (64709579394923075235507531667231250059427575443049474498312206523285691572411338907275820545571861647408324878274871951102760539803321830930089481601024 : Int) = (5708500309130989675442450713783080602365210653371580476953177716894084377078799012998947815540879386006293086642335107354760927132568359375 : Int) * 1 * 129419158789846150471015063334462500118855150886098948996624413046571383144822677814551641091143723294816649756549743902205521079606643661860178963202048 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G013082E2LogY) * q11EdgeS003G013082E2LogP6) / ((1 : Rat) - (q11EdgeS003G013082E2LogY ^ 2)))) = N3.frac (5708500309130989675442450713783080602365210653371580476953177716894084377078799012998947815540879386006293086642335107354760927132568359375) (64709579394923075235507531667231250059427575443049474498312206523285691572411338907275820545571861647408324878274871951102760539803321830930089481601024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS003G013082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G013082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS003G013082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS003G013082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((910869533637 : Int) * 274877906944 - (227717383409 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G013082E2LogUp - q11EdgeS003G013082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (910869533636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (227717383409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (910869533636 : Int) = (1 : Int) * 1099511627776 * (227717383409 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G013082E2LogUp - q11EdgeS003G013082E2LogDown) / q11EdgeS003G013082E2LogDown) = N3.frac (1) (910869533636) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (13266978692065189629600355351499043563317150508969692458926940177491726529545026332771026934235915758062817908524202613407677774623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (64709579394923075235507531667231250059427575443049474498312206523285691572411338907275820545571861647408324878274871951102760539803321830930089481601024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4982637613409076793134079938376806254575923309114809536370039902292998251075673095860238182009033346850441015627165140234912561564855780981616890083278848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2497133425266901495313830481506300044066586306300461055856116895734947195862141713997195101794361178123879810375108439456838628120 : Int) * 64709579394923075235507531667231250059427575443049474498312206523285691572411338907275820545571861647408324878274871951102760539803321830930089481601024 - (5708500309130989675442450713783080602365210653371580476953177716894084377078799012998947815540879386006293086642335107354760927132568359375 : Int) * 13266978692065189629600355351499043563317150508969692458926940177491726529545026332771026934235915758062817908524202613407677774623) * (4982637613409076793134079938376806254575923309114809536370039902292998251075673095860238182009033346850441015627165140234912561564855780981616890083278848 : Int) = (-937840575404204573883343047217536202707523798338495959648180327760474260408891669493690094056063601387336588200751791505347564651537909986238900143708995 : Int) * 13266978692065189629600355351499043563317150508969692458926940177491726529545026332771026934235915758062817908524202613407677774623 * 64709579394923075235507531667231250059427575443049474498312206523285691572411338907275820545571861647408324878274871951102760539803321830930089481601024 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082E2LogY) * q11EdgeS003G013082E2LogP6) / ((1 : Rat) - (q11EdgeS003G013082E2LogY ^ 2))))) = N3.frac (-937840575404204573883343047217536202707523798338495959648180327760474260408891669493690094056063601387336588200751791505347564651537909986238900143708995) (4982637613409076793134079938376806254575923309114809536370039902292998251075673095860238182009033346850441015627165140234912561564855780981616890083278848) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G013082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4982637613409076793134079938376806254575923309114809536370039902292998251075673095860238182009033346850441015627165140234912561564855780981616890083278848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2375906759933985134665527314365771415031396536404995697197933150431155324495159671716803637508885072159977443517286844365555077345302477351005978624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-937840575404204573883343047217536202707523798338495959648180327760474260408891669493690094056063601387336588200751791505347564651537909986238900143708995 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 4982637613409076793134079938376806254575923309114809536370039902292998251075673095860238182009033346850441015627165140234912561564855780981616890083278848) * (2375906759933985134665527314365771415031396536404995697197933150431155324495159671716803637508885072159977443517286844365555077345302477351005978624000000000000000000000 : Int) = (-3740903378666437733329880681543741896795818698569869577304288143321002501789989472520579757699965518281211227523738531461638564773604013613541578130480485374894247371039 : Int) * 4982637613409076793134079938376806254575923309114809536370039902292998251075673095860238182009033346850441015627165140234912561564855780981616890083278848 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082E2LogY) * q11EdgeS003G013082E2LogP6) / ((1 : Rat) - (q11EdgeS003G013082E2LogY ^ 2))))) + ((q11EdgeS003G013082E2LogK : Rat) * L2.hi)) = N3.frac (-3740903378666437733329880681543741896795818698569869577304288143321002501789989472520579757699965518281211227523738531461638564773604013613541578130480485374894247371039) (2375906759933985134665527314365771415031396536404995697197933150431155324495159671716803637508885072159977443517286844365555077345302477351005978624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (13266978692065189629600355351499043563317150508969692458926940177491726529545026332771026934235915758062817908524202613407677774623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (64709579394923075235507531667231250059427575443049474498312206523285691572411338907275820545571861647408324878274871951102760539803321830930089481601024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4982637613409076793134079938376806254575923309114809536370039902292998251075673095860238182009033346850441015627165140234912561564855780981616890083278848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2497133425266901495313830481506300044066586306300461055856116895734947195862141713997195101794361178123879810375108439456838628120 : Int) * 64709579394923075235507531667231250059427575443049474498312206523285691572411338907275820545571861647408324878274871951102760539803321830930089481601024 + (5708500309130989675442450713783080602365210653371580476953177716894084377078799012998947815540879386006293086642335107354760927132568359375 : Int) * 13266978692065189629600355351499043563317150508969692458926940177491726529545026332771026934235915758062817908524202613407677774623) * (4982637613409076793134079938376806254575923309114809536370039902292998251075673095860238182009033346850441015627165140234912561564855780981616890083278848 : Int) = (-937840575403325464835736874807518065297601203925731717207561104367023471040489980499619959008061763423743292775306822370004645045005276803460484616365245 : Int) * 13266978692065189629600355351499043563317150508969692458926940177491726529545026332771026934235915758062817908524202613407677774623 * 64709579394923075235507531667231250059427575443049474498312206523285691572411338907275820545571861647408324878274871951102760539803321830930089481601024 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082E2LogY) * q11EdgeS003G013082E2LogP6) / ((1 : Rat) - (q11EdgeS003G013082E2LogY ^ 2))))) = N3.frac (-937840575403325464835736874807518065297601203925731717207561104367023471040489980499619959008061763423743292775306822370004645045005276803460484616365245) (4982637613409076793134079938376806254575923309114809536370039902292998251075673095860238182009033346850441015627165140234912561564855780981616890083278848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4982637613409076793134079938376806254575923309114809536370039902292998251075673095860238182009033346850441015627165140234912561564855780981616890083278848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (910869533636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4982637613409076793134079938376806254575923309114809536370039902292998251075673095860238182009033346850441015627165140234912561564855780981616890083278848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-937840575403325464835736874807518065297601203925731717207561104367023471040489980499619959008061763423743292775306822370004645045005276803460484616365245 : Int) * 910869533636 + (1 : Int) * 4982637613409076793134079938376806254575923309114809536370039902292998251075673095860238182009033346850441015627165140234912561564855780981616890083278848) * (4982637613409076793134079938376806254575923309114809536370039902292998251075673095860238182009033346850441015627165140234912561564855780981616890083278848 : Int) = (-937840575397855265834218585768237564838273174164477976403215384325461644034185142027142698285625567544810966286075700651856046339495160916358547618342077 : Int) * 4982637613409076793134079938376806254575923309114809536370039902292998251075673095860238182009033346850441015627165140234912561564855780981616890083278848 * 910869533636 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082E2LogY) * q11EdgeS003G013082E2LogP6) / ((1 : Rat) - (q11EdgeS003G013082E2LogY ^ 2))))) + ((q11EdgeS003G013082E2LogUp - q11EdgeS003G013082E2LogDown) / q11EdgeS003G013082E2LogDown)) = N3.frac (-937840575397855265834218585768237564838273174164477976403215384325461644034185142027142698285625567544810966286075700651856046339495160916358547618342077) (4982637613409076793134079938376806254575923309114809536370039902292998251075673095860238182009033346850441015627165140234912561564855780981616890083278848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G013082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4982637613409076793134079938376806254575923309114809536370039902292998251075673095860238182009033346850441015627165140234912561564855780981616890083278848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2375906759933985134665527314365771415031396536404995697197933150431155324495159671716803637508885072159977443517286844365555077345302477351005978624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-937840575397855265834218585768237564838273174164477976403215384325461644034185142027142698285625567544810966286075700651856046339495160916358547618342077 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 4982637613409076793134079938376806254575923309114809536370039902292998251075673095860238182009033346850441015627165140234912561564855780981616890083278848) * (2375906759933985134665527314365771415031396536404995697197933150431155324495159671716803637508885072159977443517286844365555077345302477351005978624000000000000000000000 : Int) = (-3740903378663410147318428132240631396719754214903081668867457245964376832574097344877407783387855866699329657528481078712771338962934553626687893872736349727138036195041 : Int) * 4982637613409076793134079938376806254575923309114809536370039902292998251075673095860238182009033346850441015627165140234912561564855780981616890083278848 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082E2LogY) * q11EdgeS003G013082E2LogP6) / ((1 : Rat) - (q11EdgeS003G013082E2LogY ^ 2))))) + ((q11EdgeS003G013082E2LogUp - q11EdgeS003G013082E2LogDown) / q11EdgeS003G013082E2LogDown)) + ((q11EdgeS003G013082E2LogK : Rat) * L2.lo)) = N3.frac (-3740903378663410147318428132240631396719754214903081668867457245964376832574097344877407783387855866699329657528481078712771338962934553626687893872736349727138036195041) (2375906759933985134665527314365771415031396536404995697197933150431155324495159671716803637508885072159977443517286844365555077345302477351005978624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2375906759933985134665527314365771415031396536404995697197933150431155324495159671716803637508885072159977443517286844365555077345302477351005978624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1731198729089 : Int) * 2375906759933985134665527314365771415031396536404995697197933150431155324495159671716803637508885072159977443517286844365555077345302477351005978624000000000000000000000 ≤ (-3740903378666437733329880681543741896795818698569869577304288143321002501789989472520579757699965518281211227523738531461638564773604013613541578130480485374894247371039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1405826359094486786022912293458418881989889769716425976185706924696135575250644932829330044270963816521420558710283573816982868072793183009019597983464469210500469620736 rfl
  have hInt115 : (-3740903378666437733329880681543741896795818698569869577304288143321002501789989472520579757699965518281211227523738531461638564773604013613541578130480485374894247371039 : Int) * 1099511627776 < ((-1731198729089 : Int)+1) * 2375906759933985134665527314365771415031396536404995697197933150431155324495159671716803637508885072159977443517286844365555077345302477351005978624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 970080400839498348642615020907352533041506766688569721012226225735019749244514738887473593237921255638556884807003270548572209272509294341986380640535530789499530379263 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082E2LogY) * q11EdgeS003G013082E2LogP6) / ((1 : Rat) - (q11EdgeS003G013082E2LogY ^ 2))))) + ((q11EdgeS003G013082E2LogK : Rat) * L2.hi))) = N3.frac (-1731198729089) 1099511627776 := root129_rdn_cert (-1731198729089 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2375906759933985134665527314365771415031396536404995697197933150431155324495159671716803637508885072159977443517286844365555077345302477351005978624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1731198729087 : Int)-1) * 2375906759933985134665527314365771415031396536404995697197933150431155324495159671716803637508885072159977443517286844365555077345302477351005978624000000000000000000000 < (-3740903378663410147318428132240631396719754214903081668867457245964376832574097344877407783387855866699329657528481078712771338962934553626687893872736349727138036195041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2358785622844541513805305337723679719369431628045813902422038912535867083723469228923867286156897118701445587295405920637966929163884644633014539142044381346464670941183 rfl
  have hInt119 : (-3740903378663410147318428132240631396719754214903081668867457245964376832574097344877407783387855866699329657528481078712771338962934553626687893872736349727138036195041 : Int) * 1099511627776 ≤ (-1731198729087 : Int) * 2375906759933985134665527314365771415031396536404995697197933150431155324495159671716803637508885072159977443517286844365555077345302477351005978624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17121137089443620860221976642091695661964908359181794775894237895288240771690442792936351351987953458531856221880923727588148181417832717991439481955618653535329058816 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082E2LogY) * q11EdgeS003G013082E2LogP6) / ((1 : Rat) - (q11EdgeS003G013082E2LogY ^ 2))))) + ((q11EdgeS003G013082E2LogUp - q11EdgeS003G013082E2LogDown) / q11EdgeS003G013082E2LogDown)) + ((q11EdgeS003G013082E2LogK : Rat) * L2.lo))) = N3.frac (-1731198729087) 1099511627776 := root129_rup_cert (-1731198729087 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G013082E2LogPositive.lo = N3.frac (-1731198729089) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G013082E2LogPositive.hi = N3.frac (-1731198729087) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1731198729089 : Int) * 1099511627776 = (-1731198729089 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082E2LogY) * q11EdgeS003G013082E2LogP6) / ((1 : Rat) - (q11EdgeS003G013082E2LogY ^ 2))))) + ((q11EdgeS003G013082E2LogK : Rat) * L2.hi))) = q11EdgeS003G013082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1731198729087 : Int) * 1099511627776 = (-1731198729087 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G013082E2LogY * q11EdgeS003G013082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082E2LogY) * q11EdgeS003G013082E2LogP6) / ((1 : Rat) - (q11EdgeS003G013082E2LogY ^ 2))))) + ((q11EdgeS003G013082E2LogUp - q11EdgeS003G013082E2LogDown) / q11EdgeS003G013082E2LogDown)) + ((q11EdgeS003G013082E2LogK : Rat) * L2.lo))) = q11EdgeS003G013082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G013082E2LogValue : QI := ⟨((-1731198729089 : Rat) / 1099511627776), ((-1731198729087 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G013082E2LogValue_exact : logI q11EdgeS003G013082E2LogArgument = q11EdgeS003G013082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G013082E2LogArgument q11EdgeS003G013082E2LogK q11EdgeS003G013082E2LogPositive q11EdgeS003G013082E2LogValue q11EdgeS003G013082E2LogK_exact q11EdgeS003G013082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082E2LogArgument = N3.frac (332306341041591012806902311290945046769121) (1604509416404629581060776268527628025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1604509416404629581060776268527628025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1604509416404629581060776268527628024999999 rfl
  have hInt7 : (0 : Int) * 1604509416404629581060776268527628025000000 < (332306341041591012806902311290945046769121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 332306341041591012806902311290945046769120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G013082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082E2LogPositive.lo = N3.frac (-1731198729089) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G013082E2LogPositive.hi = N3.frac (-1731198729087) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G013082E2LogValue.lo = N3.frac (-1731198729089) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G013082E2LogValue.hi = N3.frac (-1731198729087) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1731198729089 : Int) * 1099511627776 = (-1731198729089 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G013082E2LogPositive.lo = q11EdgeS003G013082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1731198729087 : Int) * 1099511627776 = (-1731198729087 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G013082E2LogPositive.hi = q11EdgeS003G013082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G013082E2AtanMagnitude : Rat := ((472108188085502885489 : Rat) / 330787242475000000000)
def q11EdgeS003G013082E2AtanReduced : Rat := ((330787242475000000000 : Rat) / 472108188085502885489)
def q11EdgeS003G013082E2AtanRatio : Rat := ((-93175594356508656467 : Rat) / 2880794479767011541956)
def q11EdgeS003G013082E2AtanDown : Rat := ((-8890572561 : Rat) / 274877906944)
def q11EdgeS003G013082E2AtanUp : Rat := ((-35562290243 : Rat) / 1099511627776)
def q11EdgeS003G013082E2AtanIndex : Nat := 3
theorem q11EdgeS003G013082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G013082E2AtanArgument = q11EdgeS003G013082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G013082E2AtanArgument = N3.frac (472108188085502885489) (330787242475000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt5 : (0 : Int) * 330787242475000000000 ≤ (472108188085502885489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 472108188085502885489 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G013082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G013082E2AtanMagnitude = N3.frac (472108188085502885489) (330787242475000000000) := rfl
  have hInt8 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (472108188085502885489 : Int) * 330787242475000000000 = (472108188085502885489 : Int) * 330787242475000000000 := rfl
  have hBridge11 : q11EdgeS003G013082E2AtanArgument = q11EdgeS003G013082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G013082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G013082E2AtanMagnitude = q11EdgeS003G013082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G013082E2AtanMagnitude = N3.frac (472108188085502885489) (330787242475000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt5 : (1 : Int) * 330787242475000000000 < (472108188085502885489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141320945610502885488 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G013082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (472108188085502885489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (472108188085502885489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 330787242475000000000 * (472108188085502885489 : Int) = (330787242475000000000 : Int) * 1 * (472108188085502885489 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G013082E2AtanMagnitude) = N3.frac (330787242475000000000) (472108188085502885489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G013082E2AtanReduced = N3.frac (330787242475000000000) (472108188085502885489) := rfl
  have hInt14 : (472108188085502885489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (472108188085502885489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (330787242475000000000 : Int) * 472108188085502885489 = (330787242475000000000 : Int) * 472108188085502885489 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G013082E2AtanMagnitude) = q11EdgeS003G013082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G013082E2AtanIndex_exact : atIdx q11EdgeS003G013082E2AtanReduced = q11EdgeS003G013082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G013082E2AtanReduced = N3.frac (330787242475000000000) (472108188085502885489) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (472108188085502885489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 472108188085502885488 rfl
  have hInt12 : (1 : Int) * 472108188085502885489 ≤ (330787242475000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2174189751714497114511 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G013082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (472108188085502885489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 472108188085502885488 rfl
  have hInt24 : (3 : Int) * 472108188085502885489 ≤ (330787242475000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1229973375543491343533 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G013082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (472108188085502885489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 472108188085502885488 rfl
  have hInt36 : (5 : Int) * 472108188085502885489 ≤ (330787242475000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 285756999372485572555 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS003G013082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS003G013082E2AtanIndex]
theorem q11EdgeS003G013082E2AtanRatio_exact : (q11EdgeS003G013082E2AtanReduced - (q11EdgeS003G013082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G013082E2AtanReduced * ((q11EdgeS003G013082E2AtanIndex : Rat) / 4)) = q11EdgeS003G013082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G013082E2AtanReduced = N3.frac (330787242475000000000) (472108188085502885489) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS003G013082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS003G013082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G013082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G013082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (472108188085502885489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1888432752342011541956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((330787242475000000000 : Int) * 4 - (3 : Int) * 472108188085502885489) * (1888432752342011541956 : Int) = (-93175594356508656467 : Int) * 472108188085502885489 * 4 := rfl
  have hBridge16 : (q11EdgeS003G013082E2AtanReduced - ((q11EdgeS003G013082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-93175594356508656467) (1888432752342011541956) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (472108188085502885489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (472108188085502885489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (330787242475000000000 : Int) * (3 : Int) * (472108188085502885489 : Int) = (248090431856250000000 : Int) * 472108188085502885489 * 4 := rfl
  have hBridge22 : (q11EdgeS003G013082E2AtanReduced * ((q11EdgeS003G013082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (248090431856250000000) (472108188085502885489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (472108188085502885489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (472108188085502885489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 472108188085502885489 + (248090431856250000000 : Int) * 1) * (472108188085502885489 : Int) = (720198619941752885489 : Int) * 1 * 472108188085502885489 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G013082E2AtanReduced * ((q11EdgeS003G013082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (720198619941752885489) (472108188085502885489) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1888432752342011541956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (472108188085502885489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2880794479767011541956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (720198619941752885489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-93175594356508656467 : Int) * 472108188085502885489 * (2880794479767011541956 : Int) = (-93175594356508656467 : Int) * 1888432752342011541956 * (720198619941752885489 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G013082E2AtanReduced - ((q11EdgeS003G013082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082E2AtanReduced * ((q11EdgeS003G013082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-93175594356508656467) (2880794479767011541956) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G013082E2AtanRatio = N3.frac (-93175594356508656467) (2880794479767011541956) := rfl
  have hInt35 : (2880794479767011541956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2880794479767011541956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-93175594356508656467 : Int) * 2880794479767011541956 = (-93175594356508656467 : Int) * 2880794479767011541956 := rfl
  have hBridge38 : ((q11EdgeS003G013082E2AtanReduced - ((q11EdgeS003G013082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082E2AtanReduced * ((q11EdgeS003G013082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G013082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G013082E2AtanDown_exact : rdn q11EdgeS003G013082E2AtanRatio = q11EdgeS003G013082E2AtanDown := by
  have hBridge1 : q11EdgeS003G013082E2AtanRatio = N3.frac (-93175594356508656467) (2880794479767011541956) := rfl
  have hInt2 : 0 < (2880794479767011541956 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-35562290244 : Int) * 2880794479767011541956 ≤ (-93175594356508656467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2866337819271296249872 rfl
  have hInt4 : (-93175594356508656467 : Int) * 1099511627776 < ((-35562290244 : Int)+1) * 2880794479767011541956 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14456660495715292083 rfl
  have hBridge5 : (rdn q11EdgeS003G013082E2AtanRatio) = N3.frac (-35562290244) 1099511627776 := root129_rdn_cert (-35562290244 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082E2AtanDown = N3.frac (-8890572561) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-35562290244 : Int) * 274877906944 = (-8890572561 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G013082E2AtanRatio) = q11EdgeS003G013082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G013082E2AtanUp_exact : rup q11EdgeS003G013082E2AtanRatio = q11EdgeS003G013082E2AtanUp := by
  have hBridge1 : q11EdgeS003G013082E2AtanRatio = N3.frac (-93175594356508656467) (2880794479767011541956) := rfl
  have hInt2 : 0 < (2880794479767011541956 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-35562290243 : Int)-1) * 2880794479767011541956 < (-93175594356508656467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2866337819271296249871 rfl
  have hInt4 : (-93175594356508656467 : Int) * 1099511627776 ≤ (-35562290243 : Int) * 2880794479767011541956 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14456660495715292084 rfl
  have hBridge5 : (rup q11EdgeS003G013082E2AtanRatio) = N3.frac (-35562290243) 1099511627776 := root129_rup_cert (-35562290243 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082E2AtanUp = N3.frac (-35562290243) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-35562290243 : Int) * 1099511627776 = (-35562290243 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G013082E2AtanRatio) = q11EdgeS003G013082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G013082E2AtanH0 : Rat := ((947780370217491364603238281392940075043161753852729449082727163625610210983067034505441198492589762798490341539528957 : Rat) / (385 * 2 ^ 380))
def q11EdgeS003G013082E2AtanH1 : Rat := ((12540271408588876076579287590486246236295102203568727667063165663149307294485830552546933303529 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS003G013082E2AtanH2 : Rat := ((33189855629656431376009151258545373346889122738452531369901457057634237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS003G013082E2AtanH3 : Rat := ((62747846160515403375166547665678790726370987975 : Rat) / (77 * 2 ^ 152))
def q11EdgeS003G013082E2AtanH4 : Rat := ((830425120460895902722007 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G013082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082E2AtanP1 : Rat := ((79042280462406098721 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G013082E2AtanP2 : Rat := ((6247682100697664871445247894375197835841 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G013082E2AtanP3 : Rat := ((493831040843299328347568374256299884188713468573798998059361 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G013082E2AtanP4 : Rat := ((39033531631377986658741289072349942676667942027128528211645899353727769984177281 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G013082E2AtanP5 : Rat := ((3085299354645578688284738898605769879420983045538068107225113513958936757319609521103340406051357601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G013082E2AtanP6 : Rat := ((243869096900376369409516100651655533731168015884420082464300605155283640580475947003043120874907858521822568644079728321 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G013082E2AtanH6_exact : hsum (-q11EdgeS003G013082E2AtanDown ^ 2) 6 0 = q11EdgeS003G013082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G013082E2AtanDown = N3.frac (-8890572561) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8890572561 : Int) * (-8890572561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (79042280462406098721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanDown) = N3.frac (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082E2AtanDown ^ 2) = (q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanDown) := pow_two q11EdgeS003G013082E2AtanDown
  have hBridge8 : (q11EdgeS003G013082E2AtanDown ^ 2) = N3.frac (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082E2AtanDown ^ 2)) = N3.frac (-79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G013082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G013082E2AtanH5_exact : hsum (-q11EdgeS003G013082E2AtanDown ^ 2) 5 1 = q11EdgeS003G013082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G013082E2AtanDown = N3.frac (-8890572561) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8890572561 : Int) * (-8890572561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (79042280462406098721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanDown) = N3.frac (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082E2AtanDown ^ 2) = (q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanDown) := pow_two q11EdgeS003G013082E2AtanDown
  have hBridge8 : (q11EdgeS003G013082E2AtanDown ^ 2) = N3.frac (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082E2AtanDown ^ 2)) = N3.frac (-79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-79042280462406098721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082E2AtanDown ^ 2)) * q11EdgeS003G013082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082E2AtanDown ^ 2)) * q11EdgeS003G013082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082E2AtanDown ^ 2)) * q11EdgeS003G013082E2AtanH6)) = q11EdgeS003G013082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082E2AtanDown ^ 2) 5 0 q11EdgeS003G013082E2AtanH6 q11EdgeS003G013082E2AtanH5 q11EdgeS003G013082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_97392750f87df0fd : q11EdgeS003G013082E2AtanH4 = N3.frac (830425120460895902722007) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G013082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082E2AtanH4_exact : hsum (-q11EdgeS003G013082E2AtanDown ^ 2) 4 2 = q11EdgeS003G013082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G013082E2AtanDown = N3.frac (-8890572561) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8890572561 : Int) * (-8890572561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (79042280462406098721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanDown) = N3.frac (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082E2AtanDown ^ 2) = (q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanDown) := pow_two q11EdgeS003G013082E2AtanDown
  have hBridge8 : (q11EdgeS003G013082E2AtanDown ^ 2) = N3.frac (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082E2AtanDown ^ 2)) = N3.frac (-79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082E2AtanH4 = N3.frac (830425120460895902722007) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_97392750f87df0fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-79042280462406098721 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-79042280462406098721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082E2AtanDown ^ 2)) * q11EdgeS003G013082E2AtanH5) = N3.frac (-79042280462406098721) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-79042280462406098721 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830425120460895902722007 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082E2AtanDown ^ 2)) * q11EdgeS003G013082E2AtanH5)) = N3.frac (830425120460895902722007) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830425120460895902722007 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830425120460895902722007 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082E2AtanDown ^ 2)) * q11EdgeS003G013082E2AtanH5)) = q11EdgeS003G013082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082E2AtanDown ^ 2) 4 1 q11EdgeS003G013082E2AtanH5 q11EdgeS003G013082E2AtanH4 q11EdgeS003G013082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_40a7b4cde0c519e2 : q11EdgeS003G013082E2AtanH3 = N3.frac (62747846160515403375166547665678790726370987975) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G013082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082E2AtanH3_exact : hsum (-q11EdgeS003G013082E2AtanDown ^ 2) 3 3 = q11EdgeS003G013082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G013082E2AtanDown = N3.frac (-8890572561) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8890572561 : Int) * (-8890572561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (79042280462406098721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanDown) = N3.frac (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082E2AtanDown ^ 2) = (q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanDown) := pow_two q11EdgeS003G013082E2AtanDown
  have hBridge8 : (q11EdgeS003G013082E2AtanDown ^ 2) = N3.frac (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082E2AtanDown ^ 2)) = N3.frac (-79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082E2AtanH3 = N3.frac (62747846160515403375166547665678790726370987975) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_40a7b4cde0c519e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082E2AtanH4 = N3.frac (830425120460895902722007) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_97392750f87df0fd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-79042280462406098721 : Int) * (830425120460895902722007 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-7293188363833055914004998585570753495694783 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082E2AtanDown ^ 2)) * q11EdgeS003G013082E2AtanH4) = N3.frac (-7293188363833055914004998585570753495694783) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-7293188363833055914004998585570753495694783 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62747846160515403375166547665678790726370987975 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082E2AtanDown ^ 2)) * q11EdgeS003G013082E2AtanH4)) = N3.frac (62747846160515403375166547665678790726370987975) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62747846160515403375166547665678790726370987975 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62747846160515403375166547665678790726370987975 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082E2AtanDown ^ 2)) * q11EdgeS003G013082E2AtanH4)) = q11EdgeS003G013082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082E2AtanDown ^ 2) 3 2 q11EdgeS003G013082E2AtanH4 q11EdgeS003G013082E2AtanH3 q11EdgeS003G013082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c7463e29846c60a4 : q11EdgeS003G013082E2AtanH2 = N3.frac (33189855629656431376009151258545373346889122738452531369901457057634237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G013082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082E2AtanH2_exact : hsum (-q11EdgeS003G013082E2AtanDown ^ 2) 2 4 = q11EdgeS003G013082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G013082E2AtanDown = N3.frac (-8890572561) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8890572561 : Int) * (-8890572561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (79042280462406098721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanDown) = N3.frac (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082E2AtanDown ^ 2) = (q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanDown) := pow_two q11EdgeS003G013082E2AtanDown
  have hBridge8 : (q11EdgeS003G013082E2AtanDown ^ 2) = N3.frac (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082E2AtanDown ^ 2)) = N3.frac (-79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082E2AtanH2 = N3.frac (33189855629656431376009151258545373346889122738452531369901457057634237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c7463e29846c60a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082E2AtanH3 = N3.frac (62747846160515403375166547665678790726370987975) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_40a7b4cde0c519e2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-79042280462406098721 : Int) * (62747846160515403375166547665678790726370987975 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-4959732854631370204122265732562328606367838023490785363638153879975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082E2AtanDown ^ 2)) * q11EdgeS003G013082E2AtanH3) = N3.frac (-4959732854631370204122265732562328606367838023490785363638153879975) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-4959732854631370204122265732562328606367838023490785363638153879975 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33189855629656431376009151258545373346889122738452531369901457057634237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082E2AtanDown ^ 2)) * q11EdgeS003G013082E2AtanH3)) = N3.frac (33189855629656431376009151258545373346889122738452531369901457057634237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33189855629656431376009151258545373346889122738452531369901457057634237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33189855629656431376009151258545373346889122738452531369901457057634237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082E2AtanDown ^ 2)) * q11EdgeS003G013082E2AtanH3)) = q11EdgeS003G013082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082E2AtanDown ^ 2) 2 3 q11EdgeS003G013082E2AtanH3 q11EdgeS003G013082E2AtanH2 q11EdgeS003G013082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b35ab32b67e610f0 : q11EdgeS003G013082E2AtanH1 = N3.frac (12540271408588876076579287590486246236295102203568727667063165663149307294485830552546933303529) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G013082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082E2AtanH1_exact : hsum (-q11EdgeS003G013082E2AtanDown ^ 2) 1 5 = q11EdgeS003G013082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G013082E2AtanDown = N3.frac (-8890572561) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8890572561 : Int) * (-8890572561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (79042280462406098721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanDown) = N3.frac (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082E2AtanDown ^ 2) = (q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanDown) := pow_two q11EdgeS003G013082E2AtanDown
  have hBridge8 : (q11EdgeS003G013082E2AtanDown ^ 2) = N3.frac (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082E2AtanDown ^ 2)) = N3.frac (-79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082E2AtanH1 = N3.frac (12540271408588876076579287590486246236295102203568727667063165663149307294485830552546933303529) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b35ab32b67e610f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082E2AtanH2 = N3.frac (33189855629656431376009151258545373346889122738452531369901457057634237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c7463e29846c60a4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-79042280462406098721 : Int) * (33189855629656431376009151258545373346889122738452531369901457057634237 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-2623401877186071611445950038507745260647700471146545618486501624560504018774519180931510877 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082E2AtanDown ^ 2)) * q11EdgeS003G013082E2AtanH2) = N3.frac (-2623401877186071611445950038507745260647700471146545618486501624560504018774519180931510877) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-2623401877186071611445950038507745260647700471146545618486501624560504018774519180931510877 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12540271408588876076579287590486246236295102203568727667063165663149307294485830552546933303529 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082E2AtanDown ^ 2)) * q11EdgeS003G013082E2AtanH2)) = N3.frac (12540271408588876076579287590486246236295102203568727667063165663149307294485830552546933303529) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12540271408588876076579287590486246236295102203568727667063165663149307294485830552546933303529 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12540271408588876076579287590486246236295102203568727667063165663149307294485830552546933303529 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082E2AtanDown ^ 2)) * q11EdgeS003G013082E2AtanH2)) = q11EdgeS003G013082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082E2AtanDown ^ 2) 1 4 q11EdgeS003G013082E2AtanH2 q11EdgeS003G013082E2AtanH1 q11EdgeS003G013082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b373cefa19f55056 : q11EdgeS003G013082E2AtanH0 = N3.frac (947780370217491364603238281392940075043161753852729449082727163625610210983067034505441198492589762798490341539528957) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G013082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082E2AtanH0_exact : hsum (-q11EdgeS003G013082E2AtanDown ^ 2) 0 6 = q11EdgeS003G013082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G013082E2AtanDown = N3.frac (-8890572561) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8890572561 : Int) * (-8890572561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (79042280462406098721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanDown) = N3.frac (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082E2AtanDown ^ 2) = (q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanDown) := pow_two q11EdgeS003G013082E2AtanDown
  have hBridge8 : (q11EdgeS003G013082E2AtanDown ^ 2) = N3.frac (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082E2AtanDown ^ 2)) = N3.frac (-79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082E2AtanH0 = N3.frac (947780370217491364603238281392940075043161753852729449082727163625610210983067034505441198492589762798490341539528957) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b373cefa19f55056
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082E2AtanH1 = N3.frac (12540271408588876076579287590486246236295102203568727667063165663149307294485830552546933303529) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b35ab32b67e610f0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-79042280462406098721 : Int) * (12540271408588876076579287590486246236295102203568727667063165663149307294485830552546933303529 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-330403883250791442226121016765632141569472342845361364778646414052469143584595831714583265578519808419144477228803 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082E2AtanDown ^ 2)) * q11EdgeS003G013082E2AtanH1) = N3.frac (-330403883250791442226121016765632141569472342845361364778646414052469143584595831714583265578519808419144477228803) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-330403883250791442226121016765632141569472342845361364778646414052469143584595831714583265578519808419144477228803 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947780370217491364603238281392940075043161753852729449082727163625610210983067034505441198492589762798490341539528957 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082E2AtanDown ^ 2)) * q11EdgeS003G013082E2AtanH1)) = N3.frac (947780370217491364603238281392940075043161753852729449082727163625610210983067034505441198492589762798490341539528957) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947780370217491364603238281392940075043161753852729449082727163625610210983067034505441198492589762798490341539528957 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947780370217491364603238281392940075043161753852729449082727163625610210983067034505441198492589762798490341539528957 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082E2AtanDown ^ 2)) * q11EdgeS003G013082E2AtanH1)) = q11EdgeS003G013082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082E2AtanDown ^ 2) 0 5 q11EdgeS003G013082E2AtanH1 q11EdgeS003G013082E2AtanH0 q11EdgeS003G013082E2AtanH1_exact hBridge33
theorem q11EdgeS003G013082E2AtanP0_exact : (q11EdgeS003G013082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G013082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G013082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_813a1ef441baa3e6 : q11EdgeS003G013082E2AtanP1 = N3.frac (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G013082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082E2AtanP1_exact : (q11EdgeS003G013082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G013082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G013082E2AtanP1 = N3.frac (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_813a1ef441baa3e6
  have hBridge2 : q11EdgeS003G013082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082E2AtanDown = N3.frac (-8890572561) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8890572561 : Int) * (-8890572561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (79042280462406098721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanDown) = N3.frac (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082E2AtanDown ^ 2) = (q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanDown) := pow_two q11EdgeS003G013082E2AtanDown
  have hBridge10 : (q11EdgeS003G013082E2AtanDown ^ 2) = N3.frac (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (79042280462406098721 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (79042280462406098721 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082E2AtanP0 * (q11EdgeS003G013082E2AtanDown ^ 2)) = N3.frac (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79042280462406098721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (79042280462406098721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082E2AtanP0 * (q11EdgeS003G013082E2AtanDown ^ 2)) = q11EdgeS003G013082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082E2AtanDown ^ 2) 0 q11EdgeS003G013082E2AtanP0 q11EdgeS003G013082E2AtanP1 q11EdgeS003G013082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8a5c9ca2cdf11c36 : q11EdgeS003G013082E2AtanP2 = N3.frac (6247682100697664871445247894375197835841) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G013082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082E2AtanP2_exact : (q11EdgeS003G013082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G013082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G013082E2AtanP2 = N3.frac (6247682100697664871445247894375197835841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8a5c9ca2cdf11c36
  have hBridge2 : q11EdgeS003G013082E2AtanP1 = N3.frac (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_813a1ef441baa3e6
  have hBridge3 : q11EdgeS003G013082E2AtanDown = N3.frac (-8890572561) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8890572561 : Int) * (-8890572561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (79042280462406098721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanDown) = N3.frac (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082E2AtanDown ^ 2) = (q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanDown) := pow_two q11EdgeS003G013082E2AtanDown
  have hBridge10 : (q11EdgeS003G013082E2AtanDown ^ 2) = N3.frac (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79042280462406098721 : Int) * (79042280462406098721 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (6247682100697664871445247894375197835841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082E2AtanP1 * (q11EdgeS003G013082E2AtanDown ^ 2)) = N3.frac (6247682100697664871445247894375197835841) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6247682100697664871445247894375197835841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (6247682100697664871445247894375197835841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082E2AtanP1 * (q11EdgeS003G013082E2AtanDown ^ 2)) = q11EdgeS003G013082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082E2AtanDown ^ 2) 1 q11EdgeS003G013082E2AtanP1 q11EdgeS003G013082E2AtanP2 q11EdgeS003G013082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_89ef77a9df927ec3 : q11EdgeS003G013082E2AtanP3 = N3.frac (493831040843299328347568374256299884188713468573798998059361) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G013082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082E2AtanP3_exact : (q11EdgeS003G013082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G013082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G013082E2AtanP3 = N3.frac (493831040843299328347568374256299884188713468573798998059361) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_89ef77a9df927ec3
  have hBridge2 : q11EdgeS003G013082E2AtanP2 = N3.frac (6247682100697664871445247894375197835841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8a5c9ca2cdf11c36
  have hBridge3 : q11EdgeS003G013082E2AtanDown = N3.frac (-8890572561) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8890572561 : Int) * (-8890572561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (79042280462406098721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanDown) = N3.frac (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082E2AtanDown ^ 2) = (q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanDown) := pow_two q11EdgeS003G013082E2AtanDown
  have hBridge10 : (q11EdgeS003G013082E2AtanDown ^ 2) = N3.frac (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6247682100697664871445247894375197835841 : Int) * (79042280462406098721 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (493831040843299328347568374256299884188713468573798998059361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082E2AtanP2 * (q11EdgeS003G013082E2AtanDown ^ 2)) = N3.frac (493831040843299328347568374256299884188713468573798998059361) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (493831040843299328347568374256299884188713468573798998059361 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (493831040843299328347568374256299884188713468573798998059361 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082E2AtanP2 * (q11EdgeS003G013082E2AtanDown ^ 2)) = q11EdgeS003G013082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082E2AtanDown ^ 2) 2 q11EdgeS003G013082E2AtanP2 q11EdgeS003G013082E2AtanP3 q11EdgeS003G013082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f7bb6ed8cd6ef40e : q11EdgeS003G013082E2AtanP4 = N3.frac (39033531631377986658741289072349942676667942027128528211645899353727769984177281) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G013082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082E2AtanP4_exact : (q11EdgeS003G013082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G013082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G013082E2AtanP4 = N3.frac (39033531631377986658741289072349942676667942027128528211645899353727769984177281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f7bb6ed8cd6ef40e
  have hBridge2 : q11EdgeS003G013082E2AtanP3 = N3.frac (493831040843299328347568374256299884188713468573798998059361) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_89ef77a9df927ec3
  have hBridge3 : q11EdgeS003G013082E2AtanDown = N3.frac (-8890572561) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8890572561 : Int) * (-8890572561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (79042280462406098721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanDown) = N3.frac (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082E2AtanDown ^ 2) = (q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanDown) := pow_two q11EdgeS003G013082E2AtanDown
  have hBridge10 : (q11EdgeS003G013082E2AtanDown ^ 2) = N3.frac (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (493831040843299328347568374256299884188713468573798998059361 : Int) * (79042280462406098721 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (39033531631377986658741289072349942676667942027128528211645899353727769984177281 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082E2AtanP3 * (q11EdgeS003G013082E2AtanDown ^ 2)) = N3.frac (39033531631377986658741289072349942676667942027128528211645899353727769984177281) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39033531631377986658741289072349942676667942027128528211645899353727769984177281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (39033531631377986658741289072349942676667942027128528211645899353727769984177281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082E2AtanP3 * (q11EdgeS003G013082E2AtanDown ^ 2)) = q11EdgeS003G013082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082E2AtanDown ^ 2) 3 q11EdgeS003G013082E2AtanP3 q11EdgeS003G013082E2AtanP4 q11EdgeS003G013082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ba9da86d9a0bb393 : q11EdgeS003G013082E2AtanP5 = N3.frac (3085299354645578688284738898605769879420983045538068107225113513958936757319609521103340406051357601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G013082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082E2AtanP5_exact : (q11EdgeS003G013082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G013082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G013082E2AtanP5 = N3.frac (3085299354645578688284738898605769879420983045538068107225113513958936757319609521103340406051357601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ba9da86d9a0bb393
  have hBridge2 : q11EdgeS003G013082E2AtanP4 = N3.frac (39033531631377986658741289072349942676667942027128528211645899353727769984177281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f7bb6ed8cd6ef40e
  have hBridge3 : q11EdgeS003G013082E2AtanDown = N3.frac (-8890572561) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8890572561 : Int) * (-8890572561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (79042280462406098721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanDown) = N3.frac (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082E2AtanDown ^ 2) = (q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanDown) := pow_two q11EdgeS003G013082E2AtanDown
  have hBridge10 : (q11EdgeS003G013082E2AtanDown ^ 2) = N3.frac (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39033531631377986658741289072349942676667942027128528211645899353727769984177281 : Int) * (79042280462406098721 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (3085299354645578688284738898605769879420983045538068107225113513958936757319609521103340406051357601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082E2AtanP4 * (q11EdgeS003G013082E2AtanDown ^ 2)) = N3.frac (3085299354645578688284738898605769879420983045538068107225113513958936757319609521103340406051357601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3085299354645578688284738898605769879420983045538068107225113513958936757319609521103340406051357601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (3085299354645578688284738898605769879420983045538068107225113513958936757319609521103340406051357601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082E2AtanP4 * (q11EdgeS003G013082E2AtanDown ^ 2)) = q11EdgeS003G013082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082E2AtanDown ^ 2) 4 q11EdgeS003G013082E2AtanP4 q11EdgeS003G013082E2AtanP5 q11EdgeS003G013082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1891939b26290124 : q11EdgeS003G013082E2AtanP6 = N3.frac (243869096900376369409516100651655533731168015884420082464300605155283640580475947003043120874907858521822568644079728321) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G013082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082E2AtanP6_exact : (q11EdgeS003G013082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G013082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G013082E2AtanP6 = N3.frac (243869096900376369409516100651655533731168015884420082464300605155283640580475947003043120874907858521822568644079728321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_1891939b26290124
  have hBridge2 : q11EdgeS003G013082E2AtanP5 = N3.frac (3085299354645578688284738898605769879420983045538068107225113513958936757319609521103340406051357601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ba9da86d9a0bb393
  have hBridge3 : q11EdgeS003G013082E2AtanDown = N3.frac (-8890572561) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8890572561 : Int) * (-8890572561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (79042280462406098721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanDown) = N3.frac (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082E2AtanDown ^ 2) = (q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanDown) := pow_two q11EdgeS003G013082E2AtanDown
  have hBridge10 : (q11EdgeS003G013082E2AtanDown ^ 2) = N3.frac (79042280462406098721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3085299354645578688284738898605769879420983045538068107225113513958936757319609521103340406051357601 : Int) * (79042280462406098721 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (243869096900376369409516100651655533731168015884420082464300605155283640580475947003043120874907858521822568644079728321 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082E2AtanP5 * (q11EdgeS003G013082E2AtanDown ^ 2)) = N3.frac (243869096900376369409516100651655533731168015884420082464300605155283640580475947003043120874907858521822568644079728321) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (243869096900376369409516100651655533731168015884420082464300605155283640580475947003043120874907858521822568644079728321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (243869096900376369409516100651655533731168015884420082464300605155283640580475947003043120874907858521822568644079728321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082E2AtanP5 * (q11EdgeS003G013082E2AtanDown ^ 2)) = q11EdgeS003G013082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082E2AtanDown ^ 2) 5 q11EdgeS003G013082E2AtanP5 q11EdgeS003G013082E2AtanP6 q11EdgeS003G013082E2AtanP5_exact hBridge19
def q11EdgeS003G013082E2AtanSeries : QI := ⟨((-636673994276089013160121249018993430936229065900321510521944369011218517504844482902191385991218818324121390939765501962131599434687857839831194866517 : Rat) / (385 * 2 ^ 494)), ((-636673994258179706865057138000372019129662204566861738263156399649945310838038105371390329858918125727286262642678941684323429553240369876132649430187 : Rat) / (385 * 2 ^ 494))⟩
def q11EdgeS003G013082E2AtanShifted : QI := ⟨((1147730054495910029079237401375502444083414874609367082958347287262923388821893604338748900159380727989556934238329484381841667840750685315409386499374141039138848443 : Rat) / (36716461181640625 * 2 ^ 494)), ((1147730054497617993624940869831222071486995059126601722928062520748097665010843361167724993547108233002646571989549670374384790379379486805798577935687659736647319877 : Rat) / (36716461181640625 * 2 ^ 494))⟩
def q11EdgeS003G013082E2AtanPositive : QI := ⟨((1802110562791845803812512072539305561866363704524849587343800510673952053292804155539422033597452131508462848641862726506195683720638174840987292128663499564865568443 : Rat) / (36716461181640625 * 2 ^ 494)), ((1802110562793553768367605175306522509653396349459821485342525199510110813021447470411021315418348462800820594593703571943242973200530582189304198179324877558021865797 : Rat) / (36716461181640625 * 2 ^ 494))⟩
def q11EdgeS003G013082E2AtanValue : QI := ⟨((1055121771835 : Rat) / 1099511627776), ((1055121771837 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_51e88ec459da9feb : q11EdgeS003G013082E2AtanSeries.lo = N3.frac (-636673994276089013160121249018993430936229065900321510521944369011218517504844482902191385991218818324121390939765501962131599434687857839831194866517) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G013082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d93964a1a1fd2512 : q11EdgeS003G013082E2AtanSeries.hi = N3.frac (-636673994258179706865057138000372019129662204566861738263156399649945310838038105371390329858918125727286262642678941684323429553240369876132649430187) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G013082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082E2AtanSeries_exact : atser q11EdgeS003G013082E2AtanRatio = q11EdgeS003G013082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G013082E2AtanRatio q11EdgeS003G013082E2AtanDown q11EdgeS003G013082E2AtanUp q11EdgeS003G013082E2AtanH0 q11EdgeS003G013082E2AtanP6 q11EdgeS003G013082E2AtanSeries
    q11EdgeS003G013082E2AtanDown_exact q11EdgeS003G013082E2AtanUp_exact q11EdgeS003G013082E2AtanH0_exact q11EdgeS003G013082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082E2AtanDown = N3.frac (-8890572561) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G013082E2AtanUp = N3.frac (-35562290243) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G013082E2AtanH0 = N3.frac (947780370217491364603238281392940075043161753852729449082727163625610210983067034505441198492589762798490341539528957) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b373cefa19f55056
  have hBridge7 : q11EdgeS003G013082E2AtanP6 = N3.frac (243869096900376369409516100651655533731168015884420082464300605155283640580475947003043120874907858521822568644079728321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_1891939b26290124
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-8890572561 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8890572560 rfl
  have hBridge11 : q11EdgeS003G013082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-8890572561 : Int) * (947780370217491364603238281392940075043161753852729449082727163625610210983067034505441198492589762798490341539528957 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-8426310153310050328395996916296869890296014779487712474971540739979207418647476612597715724517173106965756802714854641969148877 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanH0) = N3.frac (-8426310153310050328395996916296869890296014779487712474971540739979207418647476612597715724517173106965756802714854641969148877) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G013082E2AtanDown) = N3.frac (8890572561) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-8890572561) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (8890572561 : Int) * (243869096900376369409516100651655533731168015884420082464300605155283640580475947003043120874907858521822568644079728321 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2168135901378336300445043616741322907414132312502837332554468222249259879116965566745745353950262120377385748497594207707017200081 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G013082E2AtanDown) * q11EdgeS003G013082E2AtanP6) = N3.frac (2168135901378336300445043616741322907414132312502837332554468222249259879116965566745745353950262120377385748497594207707017200081) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2168135901378336300445043616741322907414132312502837332554468222249259879116965566745745353950262120377385748497594207707017200081 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (166779684721410484649618739749332531339548639423295179427266786326866144547458889749672719534635547721337365269045708285155169237 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G013082E2AtanDown) * q11EdgeS003G013082E2AtanP6) / (13 : Rat)) = N3.frac (166779684721410484649618739749332531339548639423295179427266786326866144547458889749672719534635547721337365269045708285155169237) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt33 : ((-8426310153310050328395996916296869890296014779487712474971540739979207418647476612597715724517173106965756802714854641969148877 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (166779684721410484649618739749332531339548639423295179427266786326866144547458889749672719534635547721337365269045708285155169237 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (-636673994276089013160121249018993430936229065900321510521944369011218517504844482902191385991218818324121390939765501962131599434687857839831194866517 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanH0) - (((-q11EdgeS003G013082E2AtanDown) * q11EdgeS003G013082E2AtanP6) / (13 : Rat))) = N3.frac (-636673994276089013160121249018993430936229065900321510521944369011218517504844482902191385991218818324121390939765501962131599434687857839831194866517) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt38 : ((-8426310153310050328395996916296869890296014779487712474971540739979207418647476612597715724517173106965756802714854641969148877 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (166779684721410484649618739749332531339548639423295179427266786326866144547458889749672719534635547721337365269045708285155169237 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (-636673994276089013031700891783507357756022636293335461390491916655281229345849057430504454689675473216873396898096130216701828177522662460261714554027 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanH0) + (((-q11EdgeS003G013082E2AtanDown) * q11EdgeS003G013082E2AtanP6) / (13 : Rat))) = N3.frac (-636673994276089013031700891783507357756022636293335461390491916655281229345849057430504454689675473216873396898096130216701828177522662460261714554027) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-35562290243 : Int) * 274877906944 - (-8890572561 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G013082E2AtanUp - q11EdgeS003G013082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt48 : ((-636673994276089013031700891783507357756022636293335461390491916655281229345849057430504454689675473216873396898096130216701828177522662460261714554027 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 494 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (-636673994258179706865057138000372019129662204566861738263156399649945310838038105371390329858918125727286262642678941684323429553240369876132649430187 : Int) * ((385 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanH0) + (((-q11EdgeS003G013082E2AtanDown) * q11EdgeS003G013082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G013082E2AtanUp - q11EdgeS003G013082E2AtanDown)) = N3.frac (-636673994258179706865057138000372019129662204566861738263156399649945310838038105371390329858918125727286262642678941684323429553240369876132649430187) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G013082E2AtanSeries.lo = N3.frac (-636673994276089013160121249018993430936229065900321510521944369011218517504844482902191385991218818324121390939765501962131599434687857839831194866517) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_51e88ec459da9feb
  have hBridge53 : q11EdgeS003G013082E2AtanSeries.hi = N3.frac (-636673994258179706865057138000372019129662204566861738263156399649945310838038105371390329858918125727286262642678941684323429553240369876132649430187) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d93964a1a1fd2512
  have hInt54 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt56 : (-636673994276089013160121249018993430936229065900321510521944369011218517504844482902191385991218818324121390939765501962131599434687857839831194866517 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (-636673994276089013160121249018993430936229065900321510521944369011218517504844482902191385991218818324121390939765501962131599434687857839831194866517 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanH0) - (((-q11EdgeS003G013082E2AtanDown) * q11EdgeS003G013082E2AtanP6) / (13 : Rat))) = q11EdgeS003G013082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt60 : (-636673994258179706865057138000372019129662204566861738263156399649945310838038105371390329858918125727286262642678941684323429553240369876132649430187 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (-636673994258179706865057138000372019129662204566861738263156399649945310838038105371390329858918125727286262642678941684323429553240369876132649430187 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G013082E2AtanDown * q11EdgeS003G013082E2AtanH0) + (((-q11EdgeS003G013082E2AtanDown) * q11EdgeS003G013082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G013082E2AtanUp - q11EdgeS003G013082E2AtanDown)) = q11EdgeS003G013082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5c3f35972674c8c8 : q11EdgeS003G013082E2AtanShifted.lo = N3.frac (1147730054495910029079237401375502444083414874609367082958347287262923388821893604338748900159380727989556934238329484381841667840750685315409386499374141039138848443) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G013082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a47d01a101921289 : q11EdgeS003G013082E2AtanShifted.hi = N3.frac (1147730054497617993624940869831222071486995059126601722928062520748097665010843361167724993547108233002646571989549670374384790379379486805798577935687659736647319877) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G013082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082E2AtanShifted_exact : atanS q11EdgeS003G013082E2AtanReduced = q11EdgeS003G013082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G013082E2AtanReduced q11EdgeS003G013082E2AtanRatio q11EdgeS003G013082E2AtanIndex q11EdgeS003G013082E2AtanSeries q11EdgeS003G013082E2AtanShifted
    q11EdgeS003G013082E2AtanIndex_exact q11EdgeS003G013082E2AtanRatio_exact q11EdgeS003G013082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G013082E2AtanSeries.lo = N3.frac (-636673994276089013160121249018993430936229065900321510521944369011218517504844482902191385991218818324121390939765501962131599434687857839831194866517) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_51e88ec459da9feb
  have hBridge9 : q11EdgeS003G013082E2AtanSeries.hi = N3.frac (-636673994258179706865057138000372019129662204566861738263156399649945310838038105371390329858918125727286262642678941684323429553240369876132649430187) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d93964a1a1fd2512
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((643501108793284386802 : Int) * ((385 * 2 ^ 494 : Nat) : Int) + (-636673994276089013160121249018993430936229065900321510521944369011218517504844482902191385991218818324121390939765501962131599434687857839831194866517 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) = (1147730054495910029079237401375502444083414874609367082958347287262923388821893604338748900159380727989556934238329484381841667840750685315409386499374141039138848443 : Int) * 1000000000000000000000 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS003G013082E2AtanSeries.lo) = N3.frac (1147730054495910029079237401375502444083414874609367082958347287262923388821893604338748900159380727989556934238329484381841667840750685315409386499374141039138848443) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((643501108793284386803 : Int) * ((385 * 2 ^ 494 : Nat) : Int) + (-636673994258179706865057138000372019129662204566861738263156399649945310838038105371390329858918125727286262642678941684323429553240369876132649430187 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) = (1147730054497617993624940869831222071486995059126601722928062520748097665010843361167724993547108233002646571989549670374384790379379486805798577935687659736647319877 : Int) * 1000000000000000000000 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS003G013082E2AtanSeries.hi) = N3.frac (1147730054497617993624940869831222071486995059126601722928062520748097665010843361167724993547108233002646571989549670374384790379379486805798577935687659736647319877) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G013082E2AtanShifted.lo = N3.frac (1147730054495910029079237401375502444083414874609367082958347287262923388821893604338748900159380727989556934238329484381841667840750685315409386499374141039138848443) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5c3f35972674c8c8
  have hBridge21 : q11EdgeS003G013082E2AtanShifted.hi = N3.frac (1147730054497617993624940869831222071486995059126601722928062520748097665010843361167724993547108233002646571989549670374384790379379486805798577935687659736647319877) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a47d01a101921289
  have hInt22 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (1147730054495910029079237401375502444083414874609367082958347287262923388821893604338748900159380727989556934238329484381841667840750685315409386499374141039138848443 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) = (1147730054495910029079237401375502444083414874609367082958347287262923388821893604338748900159380727989556934238329484381841667840750685315409386499374141039138848443 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS003G013082E2AtanSeries.lo) = q11EdgeS003G013082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (1147730054497617993624940869831222071486995059126601722928062520748097665010843361167724993547108233002646571989549670374384790379379486805798577935687659736647319877 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) = (1147730054497617993624940869831222071486995059126601722928062520748097665010843361167724993547108233002646571989549670374384790379379486805798577935687659736647319877 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS003G013082E2AtanSeries.hi) = q11EdgeS003G013082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G013082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8f94131fc2bdf5ea : q11EdgeS003G013082E2AtanPositive.lo = N3.frac (1802110562791845803812512072539305561866363704524849587343800510673952053292804155539422033597452131508462848641862726506195683720638174840987292128663499564865568443) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G013082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3621cc0f625975f2 : q11EdgeS003G013082E2AtanPositive.hi = N3.frac (1802110562793553768367605175306522509653396349459821485342525199510110813021447470411021315418348462800820594593703571943242973200530582189304198179324877558021865797) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G013082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082E2AtanPositive_exact : atanP q11EdgeS003G013082E2AtanMagnitude = q11EdgeS003G013082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G013082E2AtanMagnitude q11EdgeS003G013082E2AtanReduced q11EdgeS003G013082E2AtanShifted q11EdgeS003G013082E2AtanPositive
    q11EdgeS003G013082E2AtanReduced_exact q11EdgeS003G013082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082E2AtanMagnitude = N3.frac (472108188085502885489) (330787242475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt7 : (1 : Int) * 330787242475000000000 < (472108188085502885489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141320945610502885488 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G013082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G013082E2AtanShifted.lo = N3.frac (1147730054495910029079237401375502444083414874609367082958347287262923388821893604338748900159380727989556934238329484381841667840750685315409386499374141039138848443) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5c3f35972674c8c8
  have hBridge24 : q11EdgeS003G013082E2AtanShifted.hi = N3.frac (1147730054497617993624940869831222071486995059126601722928062520748097665010843361167724993547108233002646571989549670374384790379379486805798577935687659736647319877) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a47d01a101921289
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt32 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt33 : ((157079632679489661923 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) - (1147730054497617993624940869831222071486995059126601722928062520748097665010843361167724993547108233002646571989549670374384790379379486805798577935687659736647319877 : Int) * 100000000000000000000) * (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) = (1802110562791845803812512072539305561866363704524849587343800510673952053292804155539422033597452131508462848641862726506195683720638174840987292128663499564865568443 : Int) * 100000000000000000000 * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082E2AtanShifted.hi) = N3.frac (1802110562791845803812512072539305561866363704524849587343800510673952053292804155539422033597452131508462848641862726506195683720638174840987292128663499564865568443) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) - (1147730054495910029079237401375502444083414874609367082958347287262923388821893604338748900159380727989556934238329484381841667840750685315409386499374141039138848443 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) = (1802110562793553768367605175306522509653396349459821485342525199510110813021447470411021315418348462800820594593703571943242973200530582189304198179324877558021865797 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082E2AtanShifted.lo) = N3.frac (1802110562793553768367605175306522509653396349459821485342525199510110813021447470411021315418348462800820594593703571943242973200530582189304198179324877558021865797) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G013082E2AtanPositive.lo = N3.frac (1802110562791845803812512072539305561866363704524849587343800510673952053292804155539422033597452131508462848641862726506195683720638174840987292128663499564865568443) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8f94131fc2bdf5ea
  have hBridge46 : q11EdgeS003G013082E2AtanPositive.hi = N3.frac (1802110562793553768367605175306522509653396349459821485342525199510110813021447470411021315418348462800820594593703571943242973200530582189304198179324877558021865797) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3621cc0f625975f2
  have hInt47 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt48 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt49 : (1802110562791845803812512072539305561866363704524849587343800510673952053292804155539422033597452131508462848641862726506195683720638174840987292128663499564865568443 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) = (1802110562791845803812512072539305561866363704524849587343800510673952053292804155539422033597452131508462848641862726506195683720638174840987292128663499564865568443 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082E2AtanShifted.hi) = q11EdgeS003G013082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (1802110562793553768367605175306522509653396349459821485342525199510110813021447470411021315418348462800820594593703571943242973200530582189304198179324877558021865797 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) = (1802110562793553768367605175306522509653396349459821485342525199510110813021447470411021315418348462800820594593703571943242973200530582189304198179324877558021865797 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082E2AtanShifted.lo) = q11EdgeS003G013082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G013082E2AtanValue_exact : atanI q11EdgeS003G013082E2AtanArgument = q11EdgeS003G013082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G013082E2AtanArgument q11EdgeS003G013082E2AtanMagnitude q11EdgeS003G013082E2AtanPositive q11EdgeS003G013082E2AtanValue
    q11EdgeS003G013082E2AtanMagnitude_exact q11EdgeS003G013082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082E2AtanArgument = N3.frac (472108188085502885489) (330787242475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt7 : (0 : Int) * 330787242475000000000 ≤ (472108188085502885489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 472108188085502885489 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G013082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082E2AtanPositive.lo = N3.frac (1802110562791845803812512072539305561866363704524849587343800510673952053292804155539422033597452131508462848641862726506195683720638174840987292128663499564865568443) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8f94131fc2bdf5ea
  have hBridge10 : q11EdgeS003G013082E2AtanPositive.hi = N3.frac (1802110562793553768367605175306522509653396349459821485342525199510110813021447470411021315418348462800820594593703571943242973200530582189304198179324877558021865797) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3621cc0f625975f2
  have hInt11 : 0 < ((36716461181640625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt12 : (1055121771835 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) ≤ (1802110562791845803812512072539305561866363704524849587343800510673952053292804155539422033597452131508462848641862726506195683720638174840987292128663499564865568443 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1633239840885965502715257455728557364348849623172084659738478746514704310991637169501986282838109808498759954013612508276741052297789756109443793922008857378467872768 rfl
  have hInt13 : (1802110562791845803812512072539305561866363704524849587343800510673952053292804155539422033597452131508462848641862726506195683720638174840987292128663499564865568443 : Int) * 1099511627776 < ((1055121771835 : Int)+1) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 244687021413498573975234627818894241453041447024812048200232862009933375642128086351635357286022080402073434239108663308801870571782103020121390077991142621532127231 rfl
  have hBridge14 : (rdn q11EdgeS003G013082E2AtanPositive.lo) = N3.frac (1055121771835) 1099511627776 := root129_rdn_cert (1055121771835 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1055121771837 : Int)-1) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) < (1802110562793553768367605175306522509653396349459821485342525199510110813021447470411021315418348462800820594593703571943242973200530582189304198179324877558021865797 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1633239866740630480837921642835770175848551790369207346123780014391953810930506700934655153320808920028729035932778727816379354319403082642633848552513549060089577471 rfl
  have hInt17 : (1802110562793553768367605175306522509653396349459821485342525199510110813021447470411021315418348462800820594593703571943242973200530582189304198179324877558021865797 : Int) * 1099511627776 ≤ (1055121771837 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 244686995558833595852570440711681429953339279827689361814931594132683875703258554918966486803322968872104352319942443769163568550168776486931335447486450939910422528 rfl
  have hBridge18 : (rup q11EdgeS003G013082E2AtanPositive.hi) = N3.frac (1055121771837) 1099511627776 := root129_rup_cert (1055121771837 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G013082E2AtanValue.lo = N3.frac (1055121771835) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G013082E2AtanValue.hi = N3.frac (1055121771837) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1055121771835 : Int) * 1099511627776 = (1055121771835 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G013082E2AtanPositive.lo) = q11EdgeS003G013082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1055121771837 : Int) * 1099511627776 = (1055121771837 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G013082E2AtanPositive.hi) = q11EdgeS003G013082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G013082E2 : EV := ⟨⟨((-456878250973 : Rat) / 1099511627776), ((-456878250971 : Rat) / 1099511627776)⟩, ⟨((-1731198729089 : Rat) / 2199023255552), ((-1731198729087 : Rat) / 2199023255552)⟩, ⟨((1055121771835 : Rat) / 1099511627776), ((1055121771837 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G013082E2AtU_exact : edge q11EdgeS003G013082E2U q11EdgeS003G013082Y = q11EdgeS003G013082E2 := by
  refine q11Edge082_exact q11EdgeS003G013082E2U q11EdgeS003G013082Y q11EdgeS003G013082E2LogArgument q11EdgeS003G013082E2AtanArgument q11EdgeS003G013082E2LogValue q11EdgeS003G013082E2AtanValue q11EdgeS003G013082E2
    q11EdgeS003G013082E2LogArgument_exact q11EdgeS003G013082E2AtanArgument_exact q11EdgeS003G013082E2LogValue_exact q11EdgeS003G013082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082E2U = N3.frac (472108188085502885489) (1266692313233418805000) := rfl
  have hBridge5 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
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
  have hInt17 : 0 < (1266692313233418805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1266692313233418804999 rfl
  have hInt18 : (0 : Int) * 1266692313233418805000 ≤ (472108188085502885489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 472108188085502885489 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G013082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (253338462646683761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 253338462646683760 rfl
  have hInt22 : (0 : Int) * 253338462646683761 ≤ (66157448495000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66157448495000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G013082E2LogValue.lo = N3.frac (-1731198729089) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G013082E2LogValue.hi = N3.frac (-1731198729087) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1731198729089 : Int) * (2199023255552 : Int) = (-1731198729089 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082E2LogValue.lo) = N3.frac (-1731198729089) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1731198729087 : Int) * (2199023255552 : Int) = (-1731198729087 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082E2LogValue.hi) = N3.frac (-1731198729087) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G013082E2AtanValue.lo = N3.frac (1055121771835) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G013082E2AtanValue.hi = N3.frac (1055121771837) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1731198729089 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3930221984641 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082E2LogValue.lo) - (1 : Rat)) = N3.frac (-3930221984641) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (472108188085502885489 : Int) * (-3930221984641 : Int) * (2785485854429246352254157455360000 : Int) = (-1855489979942671660807109739774449 : Int) * 1266692313233418805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082E2LogValue.lo) - (1 : Rat))) = N3.frac (-1855489979942671660807109739774449) (2785485854429246352254157455360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4352321647545697425397121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (66157448495000000 : Int) * (1055121771835 : Int) * (4352321647545697425397121024 : Int) = (1090690066814486783411328125 : Int) * 253338462646683761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G013082Y * q11EdgeS003G013082E2AtanValue.lo) = N3.frac (1090690066814486783411328125) (4352321647545697425397121024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4352321647545697425397121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1855489979942671660807109739774449 : Int) * 4352321647545697425397121024 + (1090690066814486783411328125 : Int) * 2785485854429246352254157455360000) * (2785485854429246352254157455360000 : Int) = (-1157448337181400119423859739774449 : Int) * 2785485854429246352254157455360000 * 4352321647545697425397121024 := rfl
  have hBridge57 : ((q11EdgeS003G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082E2AtanValue.lo)) = N3.frac (-1157448337181400119423859739774449) (2785485854429246352254157455360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1731198729087 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3930221984639 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082E2LogValue.hi) - (1 : Rat)) = N3.frac (-3930221984639) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (472108188085502885489 : Int) * (-3930221984639 : Int) * (2785485854429246352254157455360000 : Int) = (-1855489979941727444430938734003471 : Int) * 1266692313233418805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082E2LogValue.hi) - (1 : Rat))) = N3.frac (-1855489979941727444430938734003471) (2785485854429246352254157455360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4352321647545697425397121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (66157448495000000 : Int) * (1055121771837 : Int) * (4352321647545697425397121024 : Int) = (1090690066816554203676796875 : Int) * 253338462646683761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G013082Y * q11EdgeS003G013082E2AtanValue.hi) = N3.frac (1090690066816554203676796875) (4352321647545697425397121024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4352321647545697425397121024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1855489979941727444430938734003471 : Int) * 4352321647545697425397121024 + (1090690066816554203676796875 : Int) * 2785485854429246352254157455360000) * (2785485854429246352254157455360000 : Int) = (-1157448337179132754077788734003471 : Int) * 2785485854429246352254157455360000 * 4352321647545697425397121024 := rfl
  have hBridge77 : ((q11EdgeS003G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082E2AtanValue.hi)) = N3.frac (-1157448337179132754077788734003471) (2785485854429246352254157455360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2785485854429246352254157455360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-456878250973 : Int) * 2785485854429246352254157455360000 ≤ (-1157448337181400119423859739774449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 720809497930896400508932981784576 rfl
  have hInt80 : (-1157448337181400119423859739774449 : Int) * 1099511627776 < ((-456878250973 : Int)+1) * 2785485854429246352254157455360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2064676356498349951745224473575423 rfl
  have hBridge81 : (rdn ((q11EdgeS003G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082E2AtanValue.lo))) = N3.frac (-456878250973) 1099511627776 := root129_rdn_cert (-456878250973 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2785485854429246352254157455360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-456878250971 : Int)-1) * 2785485854429246352254157455360000 < (-1157448337179132754077788734003471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428318205923075169580286165909503 rfl
  have hInt84 : (-1157448337179132754077788734003471 : Int) * 1099511627776 ≤ (-456878250971 : Int) * 2785485854429246352254157455360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2357167648506171182673871289450496 rfl
  have hBridge85 : (rup ((q11EdgeS003G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082E2AtanValue.hi))) = N3.frac (-456878250971) 1099511627776 := root129_rup_cert (-456878250971 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G013082E2.g.lo = N3.frac (-456878250973) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-456878250973 : Int) * 1099511627776 = (-456878250973 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082E2AtanValue.lo))) = q11EdgeS003G013082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G013082E2.g.hi = N3.frac (-456878250971) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-456878250971 : Int) * 1099511627776 = (-456878250971 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082E2AtanValue.hi))) = q11EdgeS003G013082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G013082E2.l.lo = N3.frac (-1731198729089) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1731198729089 : Int) * 2199023255552 = (-1731198729089 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082E2LogValue.lo) = q11EdgeS003G013082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G013082E2.l.hi = N3.frac (-1731198729087) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1731198729087 : Int) * 2199023255552 = (-1731198729087 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082E2LogValue.hi) = q11EdgeS003G013082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G013082E2.a.lo = N3.frac (1055121771835) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1055121771835 : Int) * 1099511627776 = (1055121771835 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G013082E2AtanValue.lo = q11EdgeS003G013082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G013082E2.a.hi = N3.frac (1055121771837) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1055121771837 : Int) * 1099511627776 = (1055121771837 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G013082E2AtanValue.hi = q11EdgeS003G013082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G013082E2_exact : edge (q11EdgeS003G013082X - 2) q11EdgeS003G013082Y = q11EdgeS003G013082E2 := by
  rw [q11EdgeS003G013082E2U_exact]
  exact q11EdgeS003G013082E2AtU_exact

end Li2Lean.P0.Q11Data
end
