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
def q11EdgeS003G013082P06U : Rat := ((1738800501318921690489 : Rat) / 1266692313233418805000)
def q11EdgeS003G013082P06LogArgument : Rat := ((3132847383171147835631416314642361513059121 : Rat) / 1604509416404629581060776268527628025000000)
def q11EdgeS003G013082P06AtanArgument : Rat := ((1738800501318921690489 : Rat) / 330787242475000000000)
theorem q11EdgeS003G013082P06U_exact : q11EdgeS003G013082X - pinnedEdge 6 = q11EdgeS003G013082P06U := by
  have hBridge1 : q11EdgeS003G013082X = N3.frac (3005492814552340495489) (1266692313233418805000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3005492814552340495489 : Int) * 32 - (32 : Int) * 1266692313233418805000) * (1266692313233418805000 : Int) = (1738800501318921690489 : Int) * 1266692313233418805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G013082X - pinnedEdge 6) = N3.frac (1738800501318921690489) (1266692313233418805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G013082P06U = N3.frac (1738800501318921690489) (1266692313233418805000) := rfl
  have hInt9 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1738800501318921690489 : Int) * 1266692313233418805000 = (1738800501318921690489 : Int) * 1266692313233418805000 := rfl
  have hBridge12 : (q11EdgeS003G013082X - pinnedEdge 6) = q11EdgeS003G013082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G013082P06LogArgument_exact : q11EdgeS003G013082P06U ^ 2 + q11EdgeS003G013082Y ^ 2 = q11EdgeS003G013082P06LogArgument := by
  have hBridge1 : q11EdgeS003G013082P06U = N3.frac (1738800501318921690489) (1266692313233418805000) := rfl
  have hInt2 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1738800501318921690489 : Int) * (1738800501318921690489 : Int) * (1604509416404629581060776268527628025000000 : Int) = (3023427183386933391505791314642361513059121 : Int) * 1266692313233418805000 * 1266692313233418805000 := rfl
  have hBridge6 : (q11EdgeS003G013082P06U * q11EdgeS003G013082P06U) = N3.frac (3023427183386933391505791314642361513059121) (1604509416404629581060776268527628025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P06U ^ 2) = (q11EdgeS003G013082P06U * q11EdgeS003G013082P06U) := pow_two q11EdgeS003G013082P06U
  have hBridge8 : (q11EdgeS003G013082P06U ^ 2) = N3.frac (3023427183386933391505791314642361513059121) (1604509416404629581060776268527628025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3023427183386933391505791314642361513059121 : Int) * 64180376656185183242431050741105121 + (4376807991368577765025000000000000 : Int) * 1604509416404629581060776268527628025000000) * (1604509416404629581060776268527628025000000 : Int) = (3132847383171147835631416314642361513059121 : Int) * 1604509416404629581060776268527628025000000 * 64180376656185183242431050741105121 := rfl
  have hBridge21 : ((q11EdgeS003G013082P06U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = N3.frac (3132847383171147835631416314642361513059121) (1604509416404629581060776268527628025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G013082P06LogArgument = N3.frac (3132847383171147835631416314642361513059121) (1604509416404629581060776268527628025000000) := rfl
  have hInt23 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3132847383171147835631416314642361513059121 : Int) * 1604509416404629581060776268527628025000000 = (3132847383171147835631416314642361513059121 : Int) * 1604509416404629581060776268527628025000000 := rfl
  have hBridge26 : ((q11EdgeS003G013082P06U ^ 2) + (q11EdgeS003G013082Y ^ 2)) = q11EdgeS003G013082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G013082P06AtanArgument_exact : q11EdgeS003G013082P06U / q11EdgeS003G013082Y = q11EdgeS003G013082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G013082P06U = N3.frac (1738800501318921690489) (1266692313233418805000) := rfl
  have hBridge2 : q11EdgeS003G013082Y = N3.frac (66157448495000000) (253338462646683761) := rfl
  have hInt3 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (66157448495000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1738800501318921690489 : Int) * 253338462646683761 * (330787242475000000000 : Int) = (1738800501318921690489 : Int) * 1266692313233418805000 * (66157448495000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G013082P06U / q11EdgeS003G013082Y) = N3.frac (1738800501318921690489) (330787242475000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G013082P06AtanArgument = N3.frac (1738800501318921690489) (330787242475000000000) := rfl
  have hInt10 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1738800501318921690489 : Int) * 330787242475000000000 = (1738800501318921690489 : Int) * 330787242475000000000 := rfl
  have hBridge13 : (q11EdgeS003G013082P06U / q11EdgeS003G013082Y) = q11EdgeS003G013082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G013082P06LogK : Int := 1
def q11EdgeS003G013082P06LogDown : Rat := ((1073412873313 : Rat) / 1099511627776)
def q11EdgeS003G013082P06LogUp : Rat := ((536706436657 : Rat) / 549755813888)
def q11EdgeS003G013082P06LogY : Rat := ((-26098754463 : Rat) / 2172924501089)
theorem q11EdgeS003G013082P06LogK_exact : logRed q11EdgeS003G013082P06LogArgument = q11EdgeS003G013082P06LogK := by
  have hBridge1 : q11EdgeS003G013082P06LogArgument = N3.frac (3132847383171147835631416314642361513059121) (1604509416404629581060776268527628025000000) := rfl
  have hInt2 : (1604509416404629581060776268527628025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-58323801637036528216496544613720397252719 : Int) * 3132847383171147835631416314642361513059121 + (113878776569986968564604636360217405635433 : Int) * 1604509416404629581060776268527628025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G013082P06LogArgument.num = (3132847383171147835631416314642361513059121 : Int) ∧ q11EdgeS003G013082P06LogArgument.den = (1604509416404629581060776268527628025000000 : Nat) := N3.canonical hInt2 (-58323801637036528216496544613720397252719) (113878776569986968564604636360217405635433) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3132847383171147835631416314642361513059121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3132847383171147835631416314642361513059121 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3132847383171147835631416314642361513059121 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1604509416404629581060776268527628025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1604509416404629581060776268527628025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1604509416404629581060776268527628025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3209018832809259162121552537055256050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3132847383171147835631416314642361513059121 : Int) * 1 * (3209018832809259162121552537055256050000000 : Int) = (3132847383171147835631416314642361513059121 : Int) * 1604509416404629581060776268527628025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G013082P06LogArgument / pow2z (1 : Int)) = N3.frac (3132847383171147835631416314642361513059121) (3209018832809259162121552537055256050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3209018832809259162121552537055256050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3209018832809259162121552537055256049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3132847383171147835631416314642361513059121 : Int) * 3 ≤ (4 : Int) * 3209018832809259162121552537055256050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3437533181723593141591961204293939660822637 rfl
  have hBridge42 : (q11EdgeS003G013082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3209018832809259162121552537055256050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3209018832809259162121552537055256049999999 rfl
  have hInt45 : (2 : Int) * 3209018832809259162121552537055256050000000 ≤ (3132847383171147835631416314642361513059121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2980504483894925182651143869816572439177363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G013082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G013082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G013082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3132847383171147835631416314642361513059121 : Int) - (Nat.log2 1604509416404629581060776268527628025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G013082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G013082P06LogDown_exact : rdn (q11EdgeS003G013082P06LogArgument / pow2z q11EdgeS003G013082P06LogK) = q11EdgeS003G013082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G013082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G013082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G013082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P06LogArgument = N3.frac (3132847383171147835631416314642361513059121) (1604509416404629581060776268527628025000000) := rfl
  have hInt10 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3209018832809259162121552537055256050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3132847383171147835631416314642361513059121 : Int) * 1 * (3209018832809259162121552537055256050000000 : Int) = (3132847383171147835631416314642361513059121 : Int) * 1604509416404629581060776268527628025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P06LogArgument / pow2z q11EdgeS003G013082P06LogK) = N3.frac (3132847383171147835631416314642361513059121) (3209018832809259162121552537055256050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3209018832809259162121552537055256050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1073412873313 : Int) * 3209018832809259162121552537055256050000000 ≤ (3132847383171147835631416314642361513059121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2974312669671243111778590028861618383744896 rfl
  have hInt18 : (3132847383171147835631416314642361513059121 : Int) * 1099511627776 < ((1073412873313 : Int)+1) * 3209018832809259162121552537055256050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234706163138016050342962508193637666255103 rfl
  have hBridge19 : (rdn (q11EdgeS003G013082P06LogArgument / pow2z q11EdgeS003G013082P06LogK)) = N3.frac (1073412873313) 1099511627776 := root129_rdn_cert (1073412873313 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G013082P06LogDown = N3.frac (1073412873313) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1073412873313 : Int) * 1099511627776 = (1073412873313 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G013082P06LogArgument / pow2z q11EdgeS003G013082P06LogK)) = q11EdgeS003G013082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G013082P06LogUp_exact : rup (q11EdgeS003G013082P06LogArgument / pow2z q11EdgeS003G013082P06LogK) = q11EdgeS003G013082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G013082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G013082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G013082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P06LogArgument = N3.frac (3132847383171147835631416314642361513059121) (1604509416404629581060776268527628025000000) := rfl
  have hInt10 : (1604509416404629581060776268527628025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3209018832809259162121552537055256050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3132847383171147835631416314642361513059121 : Int) * 1 * (3209018832809259162121552537055256050000000 : Int) = (3132847383171147835631416314642361513059121 : Int) * 1604509416404629581060776268527628025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P06LogArgument / pow2z q11EdgeS003G013082P06LogK) = N3.frac (3132847383171147835631416314642361513059121) (3209018832809259162121552537055256050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3209018832809259162121552537055256050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1073412873314 : Int)-1) * 3209018832809259162121552537055256050000000 < (3132847383171147835631416314642361513059121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2974312669671243111778590028861618383744895 rfl
  have hInt18 : (3132847383171147835631416314642361513059121 : Int) * 1099511627776 ≤ (1073412873314 : Int) * 3209018832809259162121552537055256050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 234706163138016050342962508193637666255104 rfl
  have hBridge19 : (rup (q11EdgeS003G013082P06LogArgument / pow2z q11EdgeS003G013082P06LogK)) = N3.frac (1073412873314) 1099511627776 := root129_rup_cert (1073412873314 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G013082P06LogUp = N3.frac (536706436657) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1073412873314 : Int) * 549755813888 = (536706436657 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G013082P06LogArgument / pow2z q11EdgeS003G013082P06LogK)) = q11EdgeS003G013082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G013082P06LogY_exact : logCoordinate q11EdgeS003G013082P06LogDown = q11EdgeS003G013082P06LogY := by
  have hBridge1 : q11EdgeS003G013082P06LogDown = N3.frac (1073412873313) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1073412873313 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-26098754463 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G013082P06LogDown - (1 : Rat)) = N3.frac (-26098754463) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1073412873313 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2172924501089 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G013082P06LogDown + (1 : Rat)) = N3.frac (2172924501089) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-26098754463 : Int) * 1099511627776 * (2172924501089 : Int) = (-26098754463 : Int) * 1099511627776 * (2172924501089 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G013082P06LogDown - (1 : Rat)) / (q11EdgeS003G013082P06LogDown + (1 : Rat))) = N3.frac (-26098754463) (2172924501089) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G013082P06LogDown = ((q11EdgeS003G013082P06LogDown - (1 : Rat)) / (q11EdgeS003G013082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G013082P06LogDown = N3.frac (-26098754463) (2172924501089) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G013082P06LogY = N3.frac (-26098754463) (2172924501089) := rfl
  have hInt23 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-26098754463 : Int) * 2172924501089 = (-26098754463 : Int) * 2172924501089 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G013082P06LogDown = q11EdgeS003G013082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G013082P06LogH0 : Rat := ((903499639702835913700624247815659863022173711680818464758432314656252252888650706389552312899212947764080719939614353462955532 : Rat) / 903456191308998418427875690853806664823421033052422529039752487130876198588757596881946905076435391341130751515045707285336385)
def q11EdgeS003G013082P06LogH1 : Rat := ((191361875187771822216649125178424267563473967246869880522860043855260190960792622855924873831865475489 : Rat) / 574035933689561514950025318641528715094631855250566183830868956358672008270976663252367628903033863555)
def q11EdgeS003G013082P06LogH2 : Rat := ((8105938429372402125457478934804699605509497816591463956576942183716746443872 : Rat) / 40525515771386538794548194253173207275390411847603140543502076494649054209985)
def q11EdgeS003G013082P06LogH3 : Rat := ((245256183067405971678326616640334911358195241128375 : Rat) / 1716600650395935598043735925969423905751838337604557)
def q11EdgeS003G013082P06LogH4 : Rat := ((51943740066622354845810452 : Rat) / 467438487855855076656406179)
def q11EdgeS003G013082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082P06LogP1 : Rat := ((681144984519962418369 : Rat) / 4721600887432879562185921)
def q11EdgeS003G013082P06LogP2 : Rat := ((463958489936699842551468538708138988620161 : Rat) / 22293514940206955818749817220382128646127770618241)
def q11EdgeS003G013082P06LogP3 : Rat := ((316022998445838553717838356834781824812558182008740683910137409 : Rat) / 105261079925679321544281024034216122793221848954813352061044354531555984961)
def q11EdgeS003G013082P06LogP4 : Rat := ((215257480384342809070841090936078304780283083687437403440902475193220510258735665921 : Rat) / 497000808389230748874480795360630922159854420130360332321098663514001738762750357794257687361934081)
def q11EdgeS003G013082P06LogP5 : Rat := ((146621553144199296607733576359406965416334565900060056550295827808484154342003308091613261024596817702849 : Rat) / 2346639457945450437475001794425471856684210475460837737765590875664613502827941810082978974224507509976962990948170668273601)
def q11EdgeS003G013082P06LogP6 : Rat := ((99870535546698476938562663193856924019876333689184220638993374994107412483207596085692877206300240409677810985370797261233281 : Rat) / 11079894947120250244360140072813462827419607167416749152396971560502340079436597832070064887470265687535341442078388628722298260107685535858858171521)
theorem q11EdgeS003G013082P06LogH6_exact : hsum (q11EdgeS003G013082P06LogY ^ 2) 6 0 = q11EdgeS003G013082P06LogH6 := by
  have hBridge1 : q11EdgeS003G013082P06LogY = N3.frac (-26098754463) (2172924501089) := rfl
  have hInt2 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26098754463 : Int) * (-26098754463 : Int) * (4721600887432879562185921 : Int) = (681144984519962418369 : Int) * 2172924501089 * 2172924501089 := rfl
  have hBridge6 : (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogY) = N3.frac (681144984519962418369) (4721600887432879562185921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P06LogY ^ 2) = (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogY) := pow_two q11EdgeS003G013082P06LogY
  have hBridge8 : (q11EdgeS003G013082P06LogY ^ 2) = N3.frac (681144984519962418369) (4721600887432879562185921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G013082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G013082P06LogH5_exact : hsum (q11EdgeS003G013082P06LogY ^ 2) 5 1 = q11EdgeS003G013082P06LogH5 := by
  have hBridge1 : q11EdgeS003G013082P06LogY = N3.frac (-26098754463) (2172924501089) := rfl
  have hInt2 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26098754463 : Int) * (-26098754463 : Int) * (4721600887432879562185921 : Int) = (681144984519962418369 : Int) * 2172924501089 * 2172924501089 := rfl
  have hBridge6 : (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogY) = N3.frac (681144984519962418369) (4721600887432879562185921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P06LogY ^ 2) = (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogY) := pow_two q11EdgeS003G013082P06LogY
  have hBridge8 : (q11EdgeS003G013082P06LogY ^ 2) = N3.frac (681144984519962418369) (4721600887432879562185921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (681144984519962418369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4721600887432879562185921 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G013082P06LogY ^ 2) * q11EdgeS003G013082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082P06LogY ^ 2) * q11EdgeS003G013082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G013082P06LogY ^ 2) * q11EdgeS003G013082P06LogH6)) = q11EdgeS003G013082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P06LogY ^ 2) 5 0 q11EdgeS003G013082P06LogH6 q11EdgeS003G013082P06LogH5 q11EdgeS003G013082P06LogH6_exact hBridge32
theorem q11EdgeS003G013082P06LogH4_exact : hsum (q11EdgeS003G013082P06LogY ^ 2) 4 2 = q11EdgeS003G013082P06LogH4 := by
  have hBridge1 : q11EdgeS003G013082P06LogY = N3.frac (-26098754463) (2172924501089) := rfl
  have hInt2 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26098754463 : Int) * (-26098754463 : Int) * (4721600887432879562185921 : Int) = (681144984519962418369 : Int) * 2172924501089 * 2172924501089 := rfl
  have hBridge6 : (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogY) = N3.frac (681144984519962418369) (4721600887432879562185921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P06LogY ^ 2) = (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogY) := pow_two q11EdgeS003G013082P06LogY
  have hBridge8 : (q11EdgeS003G013082P06LogY ^ 2) = N3.frac (681144984519962418369) (4721600887432879562185921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P06LogH4 = N3.frac (51943740066622354845810452) (467438487855855076656406179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51937609761761675184045131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (681144984519962418369 : Int) * (1 : Int) * (51937609761761675184045131 : Int) = (681144984519962418369 : Int) * 4721600887432879562185921 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G013082P06LogY ^ 2) * q11EdgeS003G013082P06LogH5) = N3.frac (681144984519962418369) (51937609761761675184045131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51937609761761675184045131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (467438487855855076656406179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51937609761761675184045131 + (681144984519962418369 : Int) * 9) * (467438487855855076656406179 : Int) = (51943740066622354845810452 : Int) * 9 * 51937609761761675184045131 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082P06LogY ^ 2) * q11EdgeS003G013082P06LogH5)) = N3.frac (51943740066622354845810452) (467438487855855076656406179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (467438487855855076656406179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (467438487855855076656406179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51943740066622354845810452 : Int) * 467438487855855076656406179 = (51943740066622354845810452 : Int) * 467438487855855076656406179 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G013082P06LogY ^ 2) * q11EdgeS003G013082P06LogH5)) = q11EdgeS003G013082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P06LogY ^ 2) 4 1 q11EdgeS003G013082P06LogH5 q11EdgeS003G013082P06LogH4 q11EdgeS003G013082P06LogH5_exact hBridge32
theorem q11EdgeS003G013082P06LogH3_exact : hsum (q11EdgeS003G013082P06LogY ^ 2) 3 3 = q11EdgeS003G013082P06LogH3 := by
  have hBridge1 : q11EdgeS003G013082P06LogY = N3.frac (-26098754463) (2172924501089) := rfl
  have hInt2 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26098754463 : Int) * (-26098754463 : Int) * (4721600887432879562185921 : Int) = (681144984519962418369 : Int) * 2172924501089 * 2172924501089 := rfl
  have hBridge6 : (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogY) = N3.frac (681144984519962418369) (4721600887432879562185921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P06LogY ^ 2) = (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogY) := pow_two q11EdgeS003G013082P06LogY
  have hBridge8 : (q11EdgeS003G013082P06LogY ^ 2) = N3.frac (681144984519962418369) (4721600887432879562185921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P06LogH3 = N3.frac (245256183067405971678326616640334911358195241128375) (1716600650395935598043735925969423905751838337604557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P06LogH4 = N3.frac (51943740066622354845810452) (467438487855855076656406179) := rfl
  have hInt19 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (467438487855855076656406179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (245228664342276514006247989424203415107405476800651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (681144984519962418369 : Int) * (51943740066622354845810452 : Int) * (245228664342276514006247989424203415107405476800651 : Int) = (3931246447065381725518173733070892969966332532 : Int) * 4721600887432879562185921 * 467438487855855076656406179 := rfl
  have hBridge23 : ((q11EdgeS003G013082P06LogY ^ 2) * q11EdgeS003G013082P06LogH4) = N3.frac (3931246447065381725518173733070892969966332532) (245228664342276514006247989424203415107405476800651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (245228664342276514006247989424203415107405476800651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1716600650395935598043735925969423905751838337604557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 245228664342276514006247989424203415107405476800651 + (3931246447065381725518173733070892969966332532 : Int) * 7) * (1716600650395935598043735925969423905751838337604557 : Int) = (245256183067405971678326616640334911358195241128375 : Int) * 7 * 245228664342276514006247989424203415107405476800651 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082P06LogY ^ 2) * q11EdgeS003G013082P06LogH4)) = N3.frac (245256183067405971678326616640334911358195241128375) (1716600650395935598043735925969423905751838337604557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1716600650395935598043735925969423905751838337604557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1716600650395935598043735925969423905751838337604557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (245256183067405971678326616640334911358195241128375 : Int) * 1716600650395935598043735925969423905751838337604557 = (245256183067405971678326616640334911358195241128375 : Int) * 1716600650395935598043735925969423905751838337604557 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G013082P06LogY ^ 2) * q11EdgeS003G013082P06LogH4)) = q11EdgeS003G013082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P06LogY ^ 2) 3 2 q11EdgeS003G013082P06LogH4 q11EdgeS003G013082P06LogH3 q11EdgeS003G013082P06LogH4_exact hBridge32
theorem q11EdgeS003G013082P06LogH2_exact : hsum (q11EdgeS003G013082P06LogY ^ 2) 2 4 = q11EdgeS003G013082P06LogH2 := by
  have hBridge1 : q11EdgeS003G013082P06LogY = N3.frac (-26098754463) (2172924501089) := rfl
  have hInt2 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26098754463 : Int) * (-26098754463 : Int) * (4721600887432879562185921 : Int) = (681144984519962418369 : Int) * 2172924501089 * 2172924501089 := rfl
  have hBridge6 : (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogY) = N3.frac (681144984519962418369) (4721600887432879562185921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P06LogY ^ 2) = (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogY) := pow_two q11EdgeS003G013082P06LogY
  have hBridge8 : (q11EdgeS003G013082P06LogY ^ 2) = N3.frac (681144984519962418369) (4721600887432879562185921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P06LogH2 = N3.frac (8105938429372402125457478934804699605509497816591463956576942183716746443872) (40525515771386538794548194253173207275390411847603140543502076494649054209985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P06LogH3 = N3.frac (245256183067405971678326616640334911358195241128375) (1716600650395935598043735925969423905751838337604557) := rfl
  have hInt19 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1716600650395935598043735925969423905751838337604557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8105103154277307758909638850634641455078082369520628108700415298929810841997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (681144984519962418369 : Int) * (245256183067405971678326616640334911358195241128375 : Int) * (8105103154277307758909638850634641455078082369520628108700415298929810841997 : Int) = (167055019018873309568016834011630086283089414167169575305376957387120375 : Int) * 4721600887432879562185921 * 1716600650395935598043735925969423905751838337604557 := rfl
  have hBridge23 : ((q11EdgeS003G013082P06LogY ^ 2) * q11EdgeS003G013082P06LogH3) = N3.frac (167055019018873309568016834011630086283089414167169575305376957387120375) (8105103154277307758909638850634641455078082369520628108700415298929810841997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8105103154277307758909638850634641455078082369520628108700415298929810841997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40525515771386538794548194253173207275390411847603140543502076494649054209985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8105103154277307758909638850634641455078082369520628108700415298929810841997 + (167055019018873309568016834011630086283089414167169575305376957387120375 : Int) * 5) * (40525515771386538794548194253173207275390411847603140543502076494649054209985 : Int) = (8105938429372402125457478934804699605509497816591463956576942183716746443872 : Int) * 5 * 8105103154277307758909638850634641455078082369520628108700415298929810841997 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082P06LogY ^ 2) * q11EdgeS003G013082P06LogH3)) = N3.frac (8105938429372402125457478934804699605509497816591463956576942183716746443872) (40525515771386538794548194253173207275390411847603140543502076494649054209985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40525515771386538794548194253173207275390411847603140543502076494649054209985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40525515771386538794548194253173207275390411847603140543502076494649054209985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8105938429372402125457478934804699605509497816591463956576942183716746443872 : Int) * 40525515771386538794548194253173207275390411847603140543502076494649054209985 = (8105938429372402125457478934804699605509497816591463956576942183716746443872 : Int) * 40525515771386538794548194253173207275390411847603140543502076494649054209985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G013082P06LogY ^ 2) * q11EdgeS003G013082P06LogH3)) = q11EdgeS003G013082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P06LogY ^ 2) 2 3 q11EdgeS003G013082P06LogH3 q11EdgeS003G013082P06LogH2 q11EdgeS003G013082P06LogH3_exact hBridge32
theorem q11EdgeS003G013082P06LogH1_exact : hsum (q11EdgeS003G013082P06LogY ^ 2) 1 5 = q11EdgeS003G013082P06LogH1 := by
  have hBridge1 : q11EdgeS003G013082P06LogY = N3.frac (-26098754463) (2172924501089) := rfl
  have hInt2 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26098754463 : Int) * (-26098754463 : Int) * (4721600887432879562185921 : Int) = (681144984519962418369 : Int) * 2172924501089 * 2172924501089 := rfl
  have hBridge6 : (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogY) = N3.frac (681144984519962418369) (4721600887432879562185921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P06LogY ^ 2) = (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogY) := pow_two q11EdgeS003G013082P06LogY
  have hBridge8 : (q11EdgeS003G013082P06LogY ^ 2) = N3.frac (681144984519962418369) (4721600887432879562185921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P06LogH1 = N3.frac (191361875187771822216649125178424267563473967246869880522860043855260190960792622855924873831865475489) (574035933689561514950025318641528715094631855250566183830868956358672008270976663252367628903033863555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P06LogH2 = N3.frac (8105938429372402125457478934804699605509497816591463956576942183716746443872) (40525515771386538794548194253173207275390411847603140543502076494649054209985) := rfl
  have hInt19 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40525515771386538794548194253173207275390411847603140543502076494649054209985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (191345311229853838316675106213842905031543951750188727943622985452890669423658887750789209634344621185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (681144984519962418369 : Int) * (8105938429372402125457478934804699605509497816591463956576942183716746443872 : Int) * (191345311229853838316675106213842905031543951750188727943622985452890669423658887750789209634344621185 : Int) = (5521319305994633324672988193787510643338498893717526412352800789840512377911701711888065840284768 : Int) * 4721600887432879562185921 * 40525515771386538794548194253173207275390411847603140543502076494649054209985 := rfl
  have hBridge23 : ((q11EdgeS003G013082P06LogY ^ 2) * q11EdgeS003G013082P06LogH2) = N3.frac (5521319305994633324672988193787510643338498893717526412352800789840512377911701711888065840284768) (191345311229853838316675106213842905031543951750188727943622985452890669423658887750789209634344621185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (191345311229853838316675106213842905031543951750188727943622985452890669423658887750789209634344621185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (574035933689561514950025318641528715094631855250566183830868956358672008270976663252367628903033863555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 191345311229853838316675106213842905031543951750188727943622985452890669423658887750789209634344621185 + (5521319305994633324672988193787510643338498893717526412352800789840512377911701711888065840284768 : Int) * 3) * (574035933689561514950025318641528715094631855250566183830868956358672008270976663252367628903033863555 : Int) = (191361875187771822216649125178424267563473967246869880522860043855260190960792622855924873831865475489 : Int) * 3 * 191345311229853838316675106213842905031543951750188727943622985452890669423658887750789209634344621185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082P06LogY ^ 2) * q11EdgeS003G013082P06LogH2)) = N3.frac (191361875187771822216649125178424267563473967246869880522860043855260190960792622855924873831865475489) (574035933689561514950025318641528715094631855250566183830868956358672008270976663252367628903033863555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (574035933689561514950025318641528715094631855250566183830868956358672008270976663252367628903033863555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (574035933689561514950025318641528715094631855250566183830868956358672008270976663252367628903033863555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (191361875187771822216649125178424267563473967246869880522860043855260190960792622855924873831865475489 : Int) * 574035933689561514950025318641528715094631855250566183830868956358672008270976663252367628903033863555 = (191361875187771822216649125178424267563473967246869880522860043855260190960792622855924873831865475489 : Int) * 574035933689561514950025318641528715094631855250566183830868956358672008270976663252367628903033863555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G013082P06LogY ^ 2) * q11EdgeS003G013082P06LogH2)) = q11EdgeS003G013082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P06LogY ^ 2) 1 4 q11EdgeS003G013082P06LogH2 q11EdgeS003G013082P06LogH1 q11EdgeS003G013082P06LogH2_exact hBridge32
theorem q11EdgeS003G013082P06LogH0_exact : hsum (q11EdgeS003G013082P06LogY ^ 2) 0 6 = q11EdgeS003G013082P06LogH0 := by
  have hBridge1 : q11EdgeS003G013082P06LogY = N3.frac (-26098754463) (2172924501089) := rfl
  have hInt2 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26098754463 : Int) * (-26098754463 : Int) * (4721600887432879562185921 : Int) = (681144984519962418369 : Int) * 2172924501089 * 2172924501089 := rfl
  have hBridge6 : (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogY) = N3.frac (681144984519962418369) (4721600887432879562185921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P06LogY ^ 2) = (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogY) := pow_two q11EdgeS003G013082P06LogY
  have hBridge8 : (q11EdgeS003G013082P06LogY ^ 2) = N3.frac (681144984519962418369) (4721600887432879562185921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G013082P06LogH0 = N3.frac (903499639702835913700624247815659863022173711680818464758432314656252252888650706389552312899212947764080719939614353462955532) (903456191308998418427875690853806664823421033052422529039752487130876198588757596881946905076435391341130751515045707285336385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G013082P06LogH1 = N3.frac (191361875187771822216649125178424267563473967246869880522860043855260190960792622855924873831865475489) (574035933689561514950025318641528715094631855250566183830868956358672008270976663252367628903033863555) := rfl
  have hInt19 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (574035933689561514950025318641528715094631855250566183830868956358672008270976663252367628903033863555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (903456191308998418427875690853806664823421033052422529039752487130876198588757596881946905076435391341130751515045707285336385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (681144984519962418369 : Int) * (191361875187771822216649125178424267563473967246869880522860043855260190960792622855924873831865475489 : Int) * (903456191308998418427875690853806664823421033052422529039752487130876198588757596881946905076435391341130751515045707285336385 : Int) = (43448393837495272748556961853198198752678628395935718679827525376054299893109507605407822777556422949968424568646177619147 : Int) * 4721600887432879562185921 * 574035933689561514950025318641528715094631855250566183830868956358672008270976663252367628903033863555 := rfl
  have hBridge23 : ((q11EdgeS003G013082P06LogY ^ 2) * q11EdgeS003G013082P06LogH1) = N3.frac (43448393837495272748556961853198198752678628395935718679827525376054299893109507605407822777556422949968424568646177619147) (903456191308998418427875690853806664823421033052422529039752487130876198588757596881946905076435391341130751515045707285336385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (903456191308998418427875690853806664823421033052422529039752487130876198588757596881946905076435391341130751515045707285336385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (903456191308998418427875690853806664823421033052422529039752487130876198588757596881946905076435391341130751515045707285336385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 903456191308998418427875690853806664823421033052422529039752487130876198588757596881946905076435391341130751515045707285336385 + (43448393837495272748556961853198198752678628395935718679827525376054299893109507605407822777556422949968424568646177619147 : Int) * 1) * (903456191308998418427875690853806664823421033052422529039752487130876198588757596881946905076435391341130751515045707285336385 : Int) = (903499639702835913700624247815659863022173711680818464758432314656252252888650706389552312899212947764080719939614353462955532 : Int) * 1 * 903456191308998418427875690853806664823421033052422529039752487130876198588757596881946905076435391341130751515045707285336385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082P06LogY ^ 2) * q11EdgeS003G013082P06LogH1)) = N3.frac (903499639702835913700624247815659863022173711680818464758432314656252252888650706389552312899212947764080719939614353462955532) (903456191308998418427875690853806664823421033052422529039752487130876198588757596881946905076435391341130751515045707285336385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (903456191308998418427875690853806664823421033052422529039752487130876198588757596881946905076435391341130751515045707285336385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (903456191308998418427875690853806664823421033052422529039752487130876198588757596881946905076435391341130751515045707285336385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (903499639702835913700624247815659863022173711680818464758432314656252252888650706389552312899212947764080719939614353462955532 : Int) * 903456191308998418427875690853806664823421033052422529039752487130876198588757596881946905076435391341130751515045707285336385 = (903499639702835913700624247815659863022173711680818464758432314656252252888650706389552312899212947764080719939614353462955532 : Int) * 903456191308998418427875690853806664823421033052422529039752487130876198588757596881946905076435391341130751515045707285336385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G013082P06LogY ^ 2) * q11EdgeS003G013082P06LogH1)) = q11EdgeS003G013082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G013082P06LogY ^ 2) 0 5 q11EdgeS003G013082P06LogH1 q11EdgeS003G013082P06LogH0 q11EdgeS003G013082P06LogH1_exact hBridge32
theorem q11EdgeS003G013082P06LogP0_exact : (q11EdgeS003G013082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G013082P06LogP0 := by
  have hBridge1 : q11EdgeS003G013082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G013082P06LogP1_exact : (q11EdgeS003G013082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G013082P06LogP1 := by
  have hBridge1 : q11EdgeS003G013082P06LogP1 = N3.frac (681144984519962418369) (4721600887432879562185921) := rfl
  have hBridge2 : q11EdgeS003G013082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082P06LogY = N3.frac (-26098754463) (2172924501089) := rfl
  have hInt4 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26098754463 : Int) * (-26098754463 : Int) * (4721600887432879562185921 : Int) = (681144984519962418369 : Int) * 2172924501089 * 2172924501089 := rfl
  have hBridge8 : (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogY) = N3.frac (681144984519962418369) (4721600887432879562185921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P06LogY ^ 2) = (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogY) := pow_two q11EdgeS003G013082P06LogY
  have hBridge10 : (q11EdgeS003G013082P06LogY ^ 2) = N3.frac (681144984519962418369) (4721600887432879562185921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (681144984519962418369 : Int) * (4721600887432879562185921 : Int) = (681144984519962418369 : Int) * 1 * 4721600887432879562185921 := rfl
  have hBridge15 : (q11EdgeS003G013082P06LogP0 * (q11EdgeS003G013082P06LogY ^ 2)) = N3.frac (681144984519962418369) (4721600887432879562185921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (681144984519962418369 : Int) * 4721600887432879562185921 = (681144984519962418369 : Int) * 4721600887432879562185921 := rfl
  have hBridge19 : (q11EdgeS003G013082P06LogP0 * (q11EdgeS003G013082P06LogY ^ 2)) = q11EdgeS003G013082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P06LogY ^ 2) 0 q11EdgeS003G013082P06LogP0 q11EdgeS003G013082P06LogP1 q11EdgeS003G013082P06LogP0_exact hBridge19
theorem q11EdgeS003G013082P06LogP2_exact : (q11EdgeS003G013082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G013082P06LogP2 := by
  have hBridge1 : q11EdgeS003G013082P06LogP2 = N3.frac (463958489936699842551468538708138988620161) (22293514940206955818749817220382128646127770618241) := rfl
  have hBridge2 : q11EdgeS003G013082P06LogP1 = N3.frac (681144984519962418369) (4721600887432879562185921) := rfl
  have hBridge3 : q11EdgeS003G013082P06LogY = N3.frac (-26098754463) (2172924501089) := rfl
  have hInt4 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26098754463 : Int) * (-26098754463 : Int) * (4721600887432879562185921 : Int) = (681144984519962418369 : Int) * 2172924501089 * 2172924501089 := rfl
  have hBridge8 : (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogY) = N3.frac (681144984519962418369) (4721600887432879562185921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P06LogY ^ 2) = (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogY) := pow_two q11EdgeS003G013082P06LogY
  have hBridge10 : (q11EdgeS003G013082P06LogY ^ 2) = N3.frac (681144984519962418369) (4721600887432879562185921) := hBridge9.trans hBridge8
  have hInt11 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22293514940206955818749817220382128646127770618241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (681144984519962418369 : Int) * (681144984519962418369 : Int) * (22293514940206955818749817220382128646127770618241 : Int) = (463958489936699842551468538708138988620161 : Int) * 4721600887432879562185921 * 4721600887432879562185921 := rfl
  have hBridge15 : (q11EdgeS003G013082P06LogP1 * (q11EdgeS003G013082P06LogY ^ 2)) = N3.frac (463958489936699842551468538708138988620161) (22293514940206955818749817220382128646127770618241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22293514940206955818749817220382128646127770618241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22293514940206955818749817220382128646127770618241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (463958489936699842551468538708138988620161 : Int) * 22293514940206955818749817220382128646127770618241 = (463958489936699842551468538708138988620161 : Int) * 22293514940206955818749817220382128646127770618241 := rfl
  have hBridge19 : (q11EdgeS003G013082P06LogP1 * (q11EdgeS003G013082P06LogY ^ 2)) = q11EdgeS003G013082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P06LogY ^ 2) 1 q11EdgeS003G013082P06LogP1 q11EdgeS003G013082P06LogP2 q11EdgeS003G013082P06LogP1_exact hBridge19
theorem q11EdgeS003G013082P06LogP3_exact : (q11EdgeS003G013082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G013082P06LogP3 := by
  have hBridge1 : q11EdgeS003G013082P06LogP3 = N3.frac (316022998445838553717838356834781824812558182008740683910137409) (105261079925679321544281024034216122793221848954813352061044354531555984961) := rfl
  have hBridge2 : q11EdgeS003G013082P06LogP2 = N3.frac (463958489936699842551468538708138988620161) (22293514940206955818749817220382128646127770618241) := rfl
  have hBridge3 : q11EdgeS003G013082P06LogY = N3.frac (-26098754463) (2172924501089) := rfl
  have hInt4 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26098754463 : Int) * (-26098754463 : Int) * (4721600887432879562185921 : Int) = (681144984519962418369 : Int) * 2172924501089 * 2172924501089 := rfl
  have hBridge8 : (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogY) = N3.frac (681144984519962418369) (4721600887432879562185921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P06LogY ^ 2) = (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogY) := pow_two q11EdgeS003G013082P06LogY
  have hBridge10 : (q11EdgeS003G013082P06LogY ^ 2) = N3.frac (681144984519962418369) (4721600887432879562185921) := hBridge9.trans hBridge8
  have hInt11 : (22293514940206955818749817220382128646127770618241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (105261079925679321544281024034216122793221848954813352061044354531555984961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (463958489936699842551468538708138988620161 : Int) * (681144984519962418369 : Int) * (105261079925679321544281024034216122793221848954813352061044354531555984961 : Int) = (316022998445838553717838356834781824812558182008740683910137409 : Int) * 22293514940206955818749817220382128646127770618241 * 4721600887432879562185921 := rfl
  have hBridge15 : (q11EdgeS003G013082P06LogP2 * (q11EdgeS003G013082P06LogY ^ 2)) = N3.frac (316022998445838553717838356834781824812558182008740683910137409) (105261079925679321544281024034216122793221848954813352061044354531555984961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (105261079925679321544281024034216122793221848954813352061044354531555984961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (105261079925679321544281024034216122793221848954813352061044354531555984961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (316022998445838553717838356834781824812558182008740683910137409 : Int) * 105261079925679321544281024034216122793221848954813352061044354531555984961 = (316022998445838553717838356834781824812558182008740683910137409 : Int) * 105261079925679321544281024034216122793221848954813352061044354531555984961 := rfl
  have hBridge19 : (q11EdgeS003G013082P06LogP2 * (q11EdgeS003G013082P06LogY ^ 2)) = q11EdgeS003G013082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P06LogY ^ 2) 2 q11EdgeS003G013082P06LogP2 q11EdgeS003G013082P06LogP3 q11EdgeS003G013082P06LogP2_exact hBridge19
theorem q11EdgeS003G013082P06LogP4_exact : (q11EdgeS003G013082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G013082P06LogP4 := by
  have hBridge1 : q11EdgeS003G013082P06LogP4 = N3.frac (215257480384342809070841090936078304780283083687437403440902475193220510258735665921) (497000808389230748874480795360630922159854420130360332321098663514001738762750357794257687361934081) := rfl
  have hBridge2 : q11EdgeS003G013082P06LogP3 = N3.frac (316022998445838553717838356834781824812558182008740683910137409) (105261079925679321544281024034216122793221848954813352061044354531555984961) := rfl
  have hBridge3 : q11EdgeS003G013082P06LogY = N3.frac (-26098754463) (2172924501089) := rfl
  have hInt4 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26098754463 : Int) * (-26098754463 : Int) * (4721600887432879562185921 : Int) = (681144984519962418369 : Int) * 2172924501089 * 2172924501089 := rfl
  have hBridge8 : (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogY) = N3.frac (681144984519962418369) (4721600887432879562185921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P06LogY ^ 2) = (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogY) := pow_two q11EdgeS003G013082P06LogY
  have hBridge10 : (q11EdgeS003G013082P06LogY ^ 2) = N3.frac (681144984519962418369) (4721600887432879562185921) := hBridge9.trans hBridge8
  have hInt11 : (105261079925679321544281024034216122793221848954813352061044354531555984961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (497000808389230748874480795360630922159854420130360332321098663514001738762750357794257687361934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (316022998445838553717838356834781824812558182008740683910137409 : Int) * (681144984519962418369 : Int) * (497000808389230748874480795360630922159854420130360332321098663514001738762750357794257687361934081 : Int) = (215257480384342809070841090936078304780283083687437403440902475193220510258735665921 : Int) * 105261079925679321544281024034216122793221848954813352061044354531555984961 * 4721600887432879562185921 := rfl
  have hBridge15 : (q11EdgeS003G013082P06LogP3 * (q11EdgeS003G013082P06LogY ^ 2)) = N3.frac (215257480384342809070841090936078304780283083687437403440902475193220510258735665921) (497000808389230748874480795360630922159854420130360332321098663514001738762750357794257687361934081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (497000808389230748874480795360630922159854420130360332321098663514001738762750357794257687361934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (497000808389230748874480795360630922159854420130360332321098663514001738762750357794257687361934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (215257480384342809070841090936078304780283083687437403440902475193220510258735665921 : Int) * 497000808389230748874480795360630922159854420130360332321098663514001738762750357794257687361934081 = (215257480384342809070841090936078304780283083687437403440902475193220510258735665921 : Int) * 497000808389230748874480795360630922159854420130360332321098663514001738762750357794257687361934081 := rfl
  have hBridge19 : (q11EdgeS003G013082P06LogP3 * (q11EdgeS003G013082P06LogY ^ 2)) = q11EdgeS003G013082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P06LogY ^ 2) 3 q11EdgeS003G013082P06LogP3 q11EdgeS003G013082P06LogP4 q11EdgeS003G013082P06LogP3_exact hBridge19
theorem q11EdgeS003G013082P06LogP5_exact : (q11EdgeS003G013082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G013082P06LogP5 := by
  have hBridge1 : q11EdgeS003G013082P06LogP5 = N3.frac (146621553144199296607733576359406965416334565900060056550295827808484154342003308091613261024596817702849) (2346639457945450437475001794425471856684210475460837737765590875664613502827941810082978974224507509976962990948170668273601) := rfl
  have hBridge2 : q11EdgeS003G013082P06LogP4 = N3.frac (215257480384342809070841090936078304780283083687437403440902475193220510258735665921) (497000808389230748874480795360630922159854420130360332321098663514001738762750357794257687361934081) := rfl
  have hBridge3 : q11EdgeS003G013082P06LogY = N3.frac (-26098754463) (2172924501089) := rfl
  have hInt4 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26098754463 : Int) * (-26098754463 : Int) * (4721600887432879562185921 : Int) = (681144984519962418369 : Int) * 2172924501089 * 2172924501089 := rfl
  have hBridge8 : (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogY) = N3.frac (681144984519962418369) (4721600887432879562185921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P06LogY ^ 2) = (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogY) := pow_two q11EdgeS003G013082P06LogY
  have hBridge10 : (q11EdgeS003G013082P06LogY ^ 2) = N3.frac (681144984519962418369) (4721600887432879562185921) := hBridge9.trans hBridge8
  have hInt11 : (497000808389230748874480795360630922159854420130360332321098663514001738762750357794257687361934081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2346639457945450437475001794425471856684210475460837737765590875664613502827941810082978974224507509976962990948170668273601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (215257480384342809070841090936078304780283083687437403440902475193220510258735665921 : Int) * (681144984519962418369 : Int) * (2346639457945450437475001794425471856684210475460837737765590875664613502827941810082978974224507509976962990948170668273601 : Int) = (146621553144199296607733576359406965416334565900060056550295827808484154342003308091613261024596817702849 : Int) * 497000808389230748874480795360630922159854420130360332321098663514001738762750357794257687361934081 * 4721600887432879562185921 := rfl
  have hBridge15 : (q11EdgeS003G013082P06LogP4 * (q11EdgeS003G013082P06LogY ^ 2)) = N3.frac (146621553144199296607733576359406965416334565900060056550295827808484154342003308091613261024596817702849) (2346639457945450437475001794425471856684210475460837737765590875664613502827941810082978974224507509976962990948170668273601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2346639457945450437475001794425471856684210475460837737765590875664613502827941810082978974224507509976962990948170668273601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2346639457945450437475001794425471856684210475460837737765590875664613502827941810082978974224507509976962990948170668273601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (146621553144199296607733576359406965416334565900060056550295827808484154342003308091613261024596817702849 : Int) * 2346639457945450437475001794425471856684210475460837737765590875664613502827941810082978974224507509976962990948170668273601 = (146621553144199296607733576359406965416334565900060056550295827808484154342003308091613261024596817702849 : Int) * 2346639457945450437475001794425471856684210475460837737765590875664613502827941810082978974224507509976962990948170668273601 := rfl
  have hBridge19 : (q11EdgeS003G013082P06LogP4 * (q11EdgeS003G013082P06LogY ^ 2)) = q11EdgeS003G013082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P06LogY ^ 2) 4 q11EdgeS003G013082P06LogP4 q11EdgeS003G013082P06LogP5 q11EdgeS003G013082P06LogP4_exact hBridge19
theorem q11EdgeS003G013082P06LogP6_exact : (q11EdgeS003G013082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G013082P06LogP6 := by
  have hBridge1 : q11EdgeS003G013082P06LogP6 = N3.frac (99870535546698476938562663193856924019876333689184220638993374994107412483207596085692877206300240409677810985370797261233281) (11079894947120250244360140072813462827419607167416749152396971560502340079436597832070064887470265687535341442078388628722298260107685535858858171521) := rfl
  have hBridge2 : q11EdgeS003G013082P06LogP5 = N3.frac (146621553144199296607733576359406965416334565900060056550295827808484154342003308091613261024596817702849) (2346639457945450437475001794425471856684210475460837737765590875664613502827941810082978974224507509976962990948170668273601) := rfl
  have hBridge3 : q11EdgeS003G013082P06LogY = N3.frac (-26098754463) (2172924501089) := rfl
  have hInt4 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26098754463 : Int) * (-26098754463 : Int) * (4721600887432879562185921 : Int) = (681144984519962418369 : Int) * 2172924501089 * 2172924501089 := rfl
  have hBridge8 : (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogY) = N3.frac (681144984519962418369) (4721600887432879562185921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P06LogY ^ 2) = (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogY) := pow_two q11EdgeS003G013082P06LogY
  have hBridge10 : (q11EdgeS003G013082P06LogY ^ 2) = N3.frac (681144984519962418369) (4721600887432879562185921) := hBridge9.trans hBridge8
  have hInt11 : (2346639457945450437475001794425471856684210475460837737765590875664613502827941810082978974224507509976962990948170668273601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11079894947120250244360140072813462827419607167416749152396971560502340079436597832070064887470265687535341442078388628722298260107685535858858171521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (146621553144199296607733576359406965416334565900060056550295827808484154342003308091613261024596817702849 : Int) * (681144984519962418369 : Int) * (11079894947120250244360140072813462827419607167416749152396971560502340079436597832070064887470265687535341442078388628722298260107685535858858171521 : Int) = (99870535546698476938562663193856924019876333689184220638993374994107412483207596085692877206300240409677810985370797261233281 : Int) * 2346639457945450437475001794425471856684210475460837737765590875664613502827941810082978974224507509976962990948170668273601 * 4721600887432879562185921 := rfl
  have hBridge15 : (q11EdgeS003G013082P06LogP5 * (q11EdgeS003G013082P06LogY ^ 2)) = N3.frac (99870535546698476938562663193856924019876333689184220638993374994107412483207596085692877206300240409677810985370797261233281) (11079894947120250244360140072813462827419607167416749152396971560502340079436597832070064887470265687535341442078388628722298260107685535858858171521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11079894947120250244360140072813462827419607167416749152396971560502340079436597832070064887470265687535341442078388628722298260107685535858858171521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11079894947120250244360140072813462827419607167416749152396971560502340079436597832070064887470265687535341442078388628722298260107685535858858171521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99870535546698476938562663193856924019876333689184220638993374994107412483207596085692877206300240409677810985370797261233281 : Int) * 11079894947120250244360140072813462827419607167416749152396971560502340079436597832070064887470265687535341442078388628722298260107685535858858171521 = (99870535546698476938562663193856924019876333689184220638993374994107412483207596085692877206300240409677810985370797261233281 : Int) * 11079894947120250244360140072813462827419607167416749152396971560502340079436597832070064887470265687535341442078388628722298260107685535858858171521 := rfl
  have hBridge19 : (q11EdgeS003G013082P06LogP5 * (q11EdgeS003G013082P06LogY ^ 2)) = q11EdgeS003G013082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P06LogY ^ 2) 5 q11EdgeS003G013082P06LogP5 q11EdgeS003G013082P06LogP6 q11EdgeS003G013082P06LogP5_exact hBridge19
def q11EdgeS003G013082P06LogPositive : QI := ⟨((735709890887 : Rat) / 1099511627776), ((735709890889 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G013082P06LogPositive_exact : logPos q11EdgeS003G013082P06LogArgument q11EdgeS003G013082P06LogK = q11EdgeS003G013082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G013082P06LogArgument q11EdgeS003G013082P06LogK q11EdgeS003G013082P06LogDown q11EdgeS003G013082P06LogUp q11EdgeS003G013082P06LogY q11EdgeS003G013082P06LogH0 q11EdgeS003G013082P06LogP6 q11EdgeS003G013082P06LogPositive
    q11EdgeS003G013082P06LogDown_exact q11EdgeS003G013082P06LogUp_exact q11EdgeS003G013082P06LogY_exact q11EdgeS003G013082P06LogH0_exact q11EdgeS003G013082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P06LogDown = N3.frac (1073412873313) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G013082P06LogUp = N3.frac (536706436657) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G013082P06LogY = N3.frac (-26098754463) (2172924501089) := rfl
  have hBridge7 : q11EdgeS003G013082P06LogH0 = N3.frac (903499639702835913700624247815659863022173711680818464758432314656252252888650706389552312899212947764080719939614353462955532) (903456191308998418427875690853806664823421033052422529039752487130876198588757596881946905076435391341130751515045707285336385) := rfl
  have hBridge8 : q11EdgeS003G013082P06LogP6 = N3.frac (99870535546698476938562663193856924019876333689184220638993374994107412483207596085692877206300240409677810985370797261233281) (11079894947120250244360140072813462827419607167416749152396971560502340079436597832070064887470265687535341442078388628722298260107685535858858171521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1073412873313 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1073412873312 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G013082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2172924501089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2172924501088 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-26098754463 : Int) * 1 < (0 : Int) * 2172924501089 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26098754462 rfl
  have hBridge16 : q11EdgeS003G013082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G013082P06LogY) = N3.frac (26098754463) (2172924501089) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-26098754463) (2172924501089))
  have hInt18 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (903456191308998418427875690853806664823421033052422529039752487130876198588757596881946905076435391341130751515045707285336385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1963142093755873526198681849278619047597895194527624202696527787346906056865900987089063060744201014140469008840946324380020696941663823265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-26098754463 : Int) * (903499639702835913700624247815659863022173711680818464758432314656252252888650706389552312899212947764080719939614353462955532 : Int) * (1963142093755873526198681849278619047597895194527624202696527787346906056865900987089063060744201014140469008840946324380020696941663823265 : Int) = (-23580215254013280796450849933564970851339924825691036138606943589018283795931477265432431042850306389645187560616263197940170195955539316 : Int) * 2172924501089 * 903456191308998418427875690853806664823421033052422529039752487130876198588757596881946905076435391341130751515045707285336385 := rfl
  have hBridge22 : (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogH0) = N3.frac (-23580215254013280796450849933564970851339924825691036138606943589018283795931477265432431042850306389645187560616263197940170195955539316) (1963142093755873526198681849278619047597895194527624202696527787346906056865900987089063060744201014140469008840946324380020696941663823265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1963142093755873526198681849278619047597895194527624202696527787346906056865900987089063060744201014140469008840946324380020696941663823265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1963142093755873526198681849278619047597895194527624202696527787346906056865900987089063060744201014140469008840946324380020696941663823265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-23580215254013280796450849933564970851339924825691036138606943589018283795931477265432431042850306389645187560616263197940170195955539316 : Int) * (1963142093755873526198681849278619047597895194527624202696527787346906056865900987089063060744201014140469008840946324380020696941663823265 : Int) = (-47160430508026561592901699867129941702679849651382072277213887178036567591862954530864862085700612779290375121232526395880340391911078632 : Int) * 1 * 1963142093755873526198681849278619047597895194527624202696527787346906056865900987089063060744201014140469008840946324380020696941663823265 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogH0)) = N3.frac (-47160430508026561592901699867129941702679849651382072277213887178036567591862954530864862085700612779290375121232526395880340391911078632) (1963142093755873526198681849278619047597895194527624202696527787346906056865900987089063060744201014140469008840946324380020696941663823265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11079894947120250244360140072813462827419607167416749152396971560502340079436597832070064887470265687535341442078388628722298260107685535858858171521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24075775200089801799515087703756349846833197213515408148914453056579069095326777972458384749698183996410007369083448402295450802373945344420611011473479713286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26098754463 : Int) * (99870535546698476938562663193856924019876333689184220638993374994107412483207596085692877206300240409677810985370797261233281 : Int) * (24075775200089801799515087703756349846833197213515408148914453056579069095326777972458384749698183996410007369083448402295450802373945344420611011473479713286369 : Int) = (2606496585321597019915614882835839229947199364578673933231105057454893430247496160896978309435239371110051717846516522731480269382883103 : Int) * 2172924501089 * 11079894947120250244360140072813462827419607167416749152396971560502340079436597832070064887470265687535341442078388628722298260107685535858858171521 := rfl
  have hBridge32 : ((-q11EdgeS003G013082P06LogY) * q11EdgeS003G013082P06LogP6) = N3.frac (2606496585321597019915614882835839229947199364578673933231105057454893430247496160896978309435239371110051717846516522731480269382883103) (24075775200089801799515087703756349846833197213515408148914453056579069095326777972458384749698183996410007369083448402295450802373945344420611011473479713286369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2172924501089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-26098754463 : Int) * (-26098754463 : Int) * (4721600887432879562185921 : Int) = (681144984519962418369 : Int) * 2172924501089 * 2172924501089 := rfl
  have hBridge37 : (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogY) = N3.frac (681144984519962418369) (4721600887432879562185921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G013082P06LogY ^ 2) = (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogY) := pow_two q11EdgeS003G013082P06LogY
  have hBridge39 : (q11EdgeS003G013082P06LogY ^ 2) = N3.frac (681144984519962418369) (4721600887432879562185921) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4721600887432879562185921 - (681144984519962418369 : Int) * 1) * (4721600887432879562185921 : Int) = (4720919742448359599767552 : Int) * 1 * 4721600887432879562185921 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G013082P06LogY ^ 2)) = N3.frac (4720919742448359599767552) (4721600887432879562185921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (24075775200089801799515087703756349846833197213515408148914453056579069095326777972458384749698183996410007369083448402295450802373945344420611011473479713286369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4721600887432879562185921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (24072301993879251588908386636582250247673069682401683825328155585536009184241423341160529654168146247572281671823748135089285807828404680628405095586675900284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4720919742448359599767552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2606496585321597019915614882835839229947199364578673933231105057454893430247496160896978309435239371110051717846516522731480269382883103 : Int) * 4721600887432879562185921 * (24072301993879251588908386636582250247673069682401683825328155585536009184241423341160529654168146247572281671823748135089285807828404680628405095586675900284928 : Int) = (2606496585321597019915614882835839229947199364578673933231105057454893430247496160896978309435239371110051717846516522731480269382883103 : Int) * 24075775200089801799515087703756349846833197213515408148914453056579069095326777972458384749698183996410007369083448402295450802373945344420611011473479713286369 * (4720919742448359599767552 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G013082P06LogY) * q11EdgeS003G013082P06LogP6) / ((1 : Rat) - (q11EdgeS003G013082P06LogY ^ 2))) = N3.frac (2606496585321597019915614882835839229947199364578673933231105057454893430247496160896978309435239371110051717846516522731480269382883103) (24072301993879251588908386636582250247673069682401683825328155585536009184241423341160529654168146247572281671823748135089285807828404680628405095586675900284928) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24072301993879251588908386636582250247673069682401683825328155585536009184241423341160529654168146247572281671823748135089285807828404680628405095586675900284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12036150996939625794454193318291125123836534841200841912664077792768004592120711670580264827084073123786140835911874067544642903914202340314202547793337950142464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2606496585321597019915614882835839229947199364578673933231105057454893430247496160896978309435239371110051717846516522731480269382883103 : Int) * (12036150996939625794454193318291125123836534841200841912664077792768004592120711670580264827084073123786140835911874067544642903914202340314202547793337950142464 : Int) = (2606496585321597019915614882835839229947199364578673933231105057454893430247496160896978309435239371110051717846516522731480269382883103 : Int) * 1 * 24072301993879251588908386636582250247673069682401683825328155585536009184241423341160529654168146247572281671823748135089285807828404680628405095586675900284928 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G013082P06LogY) * q11EdgeS003G013082P06LogP6) / ((1 : Rat) - (q11EdgeS003G013082P06LogY ^ 2)))) = N3.frac (2606496585321597019915614882835839229947199364578673933231105057454893430247496160896978309435239371110051717846516522731480269382883103) (12036150996939625794454193318291125123836534841200841912664077792768004592120711670580264827084073123786140835911874067544642903914202340314202547793337950142464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G013082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G013082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G013082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G013082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((536706436657 : Int) * 1099511627776 - (1073412873313 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G013082P06LogUp - q11EdgeS003G013082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1073412873313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1073412873313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1073412873313 : Int) = (1 : Int) * 1099511627776 * (1073412873313 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G013082P06LogUp - q11EdgeS003G013082P06LogDown) / q11EdgeS003G013082P06LogDown) = N3.frac (1) (1073412873313) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1963142093755873526198681849278619047597895194527624202696527787346906056865900987089063060744201014140469008840946324380020696941663823265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12036150996939625794454193318291125123836534841200841912664077792768004592120711670580264827084073123786140835911874067544642903914202340314202547793337950142464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (421265284892886902805896766140189379334278719442029466943242722746880160724224908470309268947942559332514929256915592364062501636997081910997089172766828254986240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-47160430508026561592901699867129941702679849651382072277213887178036567591862954530864862085700612779290375121232526395880340391911078632 : Int) * 12036150996939625794454193318291125123836534841200841912664077792768004592120711670580264827084073123786140835911874067544642903914202340314202547793337950142464 - (2606496585321597019915614882835839229947199364578673933231105057454893430247496160896978309435239371110051717846516522731480269382883103 : Int) * 1963142093755873526198681849278619047597895194527624202696527787346906056865900987089063060744201014140469008840946324380020696941663823265) * (421265284892886902805896766140189379334278719442029466943242722746880160724224908470309268947942559332514929256915592364062501636997081910997089172766828254986240 : Int) = (-10120027611259387083261583962041010322536152319426520991973921625476476088825799960827404977596182113968305833504142145593119958697357400470779875972752073369917 : Int) * 1963142093755873526198681849278619047597895194527624202696527787346906056865900987089063060744201014140469008840946324380020696941663823265 * 12036150996939625794454193318291125123836534841200841912664077792768004592120711670580264827084073123786140835911874067544642903914202340314202547793337950142464 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082P06LogY) * q11EdgeS003G013082P06LogP6) / ((1 : Rat) - (q11EdgeS003G013082P06LogY ^ 2))))) = N3.frac (-10120027611259387083261583962041010322536152319426520991973921625476476088825799960827404977596182113968305833504142145593119958697357400470779875972752073369917) (421265284892886902805896766140189379334278719442029466943242722746880160724224908470309268947942559332514929256915592364062501636997081910997089172766828254986240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G013082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (421265284892886902805896766140189379334278719442029466943242722746880160724224908470309268947942559332514929256915592364062501636997081910997089172766828254986240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (40174988259590807228650738348025262769153472847178408331226608538330093452856531950980116743845230038882725644771155582815408862781246367549618642117197824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10120027611259387083261583962041010322536152319426520991973921625476476088825799960827404977596182113968305833504142145593119958697357400470779875972752073369917 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 421265284892886902805896766140189379334278719442029466943242722746880160724224908470309268947942559332514929256915592364062501636997081910997089172766828254986240) * (40174988259590807228650738348025262769153472847178408331226608538330093452856531950980116743845230038882725644771155582815408862781246367549618642117197824000000000000000000000 : Int) = (26882058799746255107075506148642102512120957394231535008346911922837350910277634506156004495853194947060190786343989300834827771003663404905439712306830070586145249560849030483 : Int) * 421265284892886902805896766140189379334278719442029466943242722746880160724224908470309268947942559332514929256915592364062501636997081910997089172766828254986240 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082P06LogY) * q11EdgeS003G013082P06LogP6) / ((1 : Rat) - (q11EdgeS003G013082P06LogY ^ 2))))) + ((q11EdgeS003G013082P06LogK : Rat) * L2.lo)) = N3.frac (26882058799746255107075506148642102512120957394231535008346911922837350910277634506156004495853194947060190786343989300834827771003663404905439712306830070586145249560849030483) (40174988259590807228650738348025262769153472847178408331226608538330093452856531950980116743845230038882725644771155582815408862781246367549618642117197824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1963142093755873526198681849278619047597895194527624202696527787346906056865900987089063060744201014140469008840946324380020696941663823265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12036150996939625794454193318291125123836534841200841912664077792768004592120711670580264827084073123786140835911874067544642903914202340314202547793337950142464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (421265284892886902805896766140189379334278719442029466943242722746880160724224908470309268947942559332514929256915592364062501636997081910997089172766828254986240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-47160430508026561592901699867129941702679849651382072277213887178036567591862954530864862085700612779290375121232526395880340391911078632 : Int) * 12036150996939625794454193318291125123836534841200841912664077792768004592120711670580264827084073123786140835911874067544642903914202340314202547793337950142464 + (2606496585321597019915614882835839229947199364578673933231105057454893430247496160896978309435239371110051717846516522731480269382883103 : Int) * 1963142093755873526198681849278619047597895194527624202696527787346906056865900987089063060744201014140469008840946324380020696941663823265) * (421265284892886902805896766140189379334278719442029466943242722746880160724224908470309268947942559332514929256915592364062501636997081910997089172766828254986240 : Int) = (-10120027611259387083261401507280037810744758226384722483227825321520955581650473783473383135056064789237043045022481678837142255077108144314188672353895271552707 : Int) * 1963142093755873526198681849278619047597895194527624202696527787346906056865900987089063060744201014140469008840946324380020696941663823265 * 12036150996939625794454193318291125123836534841200841912664077792768004592120711670580264827084073123786140835911874067544642903914202340314202547793337950142464 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082P06LogY) * q11EdgeS003G013082P06LogP6) / ((1 : Rat) - (q11EdgeS003G013082P06LogY ^ 2))))) = N3.frac (-10120027611259387083261401507280037810744758226384722483227825321520955581650473783473383135056064789237043045022481678837142255077108144314188672353895271552707) (421265284892886902805896766140189379334278719442029466943242722746880160724224908470309268947942559332514929256915592364062501636997081910997089172766828254986240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (421265284892886902805896766140189379334278719442029466943242722746880160724224908470309268947942559332514929256915592364062501636997081910997089172766828254986240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1073412873313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (421265284892886902805896766140189379334278719442029466943242722746880160724224908470309268947942559332514929256915592364062501636997081910997089172766828254986240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-10120027611259387083261401507280037810744758226384722483227825321520955581650473783473383135056064789237043045022481678837142255077108144314188672353895271552707 : Int) * 1073412873313 + (1 : Int) * 421265284892886902805896766140189379334278719442029466943242722746880160724224908470309268947942559332514929256915592364062501636997081910997089172766828254986240) * (421265284892886902805896766140189379334278719442029466943242722746880160724224908470309268947942559332514929256915592364062501636997081910997089172766828254986240 : Int) = (-10120027610866932981613927815216129144983689077225129652673913275247342229648835191658477605008220991817848640838820392759544031768140749676570713220827684460227 : Int) * 421265284892886902805896766140189379334278719442029466943242722746880160724224908470309268947942559332514929256915592364062501636997081910997089172766828254986240 * 1073412873313 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082P06LogY) * q11EdgeS003G013082P06LogP6) / ((1 : Rat) - (q11EdgeS003G013082P06LogY ^ 2))))) + ((q11EdgeS003G013082P06LogUp - q11EdgeS003G013082P06LogDown) / q11EdgeS003G013082P06LogDown)) = N3.frac (-10120027610866932981613927815216129144983689077225129652673913275247342229648835191658477605008220991817848640838820392759544031768140749676570713220827684460227) (421265284892886902805896766140189379334278719442029466943242722746880160724224908470309268947942559332514929256915592364062501636997081910997089172766828254986240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G013082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (421265284892886902805896766140189379334278719442029466943242722746880160724224908470309268947942559332514929256915592364062501636997081910997089172766828254986240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (40174988259590807228650738348025262769153472847178408331226608538330093452856531950980116743845230038882725644771155582815408862781246367549618642117197824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-10120027610866932981613927815216129144983689077225129652673913275247342229648835191658477605008220991817848640838820392759544031768140749676570713220827684460227 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 421265284892886902805896766140189379334278719442029466943242722746880160724224908470309268947942559332514929256915592364062501636997081910997089172766828254986240) * (40174988259590807228650738348025262769153472847178408331226608538330093452856531950980116743845230038882725644771155582815408862781246367549618642117197824000000000000000000000 : Int) = (26882058799783682446826646879663770763192730924079784512306022857063497925479222897642726253104189250822699794905434948281087351252127249505952375612963481118208456154626384557 : Int) * 421265284892886902805896766140189379334278719442029466943242722746880160724224908470309268947942559332514929256915592364062501636997081910997089172766828254986240 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082P06LogY) * q11EdgeS003G013082P06LogP6) / ((1 : Rat) - (q11EdgeS003G013082P06LogY ^ 2))))) + ((q11EdgeS003G013082P06LogUp - q11EdgeS003G013082P06LogDown) / q11EdgeS003G013082P06LogDown)) + ((q11EdgeS003G013082P06LogK : Rat) * L2.hi)) = N3.frac (26882058799783682446826646879663770763192730924079784512306022857063497925479222897642726253104189250822699794905434948281087351252127249505952375612963481118208456154626384557) (40174988259590807228650738348025262769153472847178408331226608538330093452856531950980116743845230038882725644771155582815408862781246367549618642117197824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (40174988259590807228650738348025262769153472847178408331226608538330093452856531950980116743845230038882725644771155582815408862781246367549618642117197824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (735709890887 : Int) * 40174988259590807228650738348025262769153472847178408331226608538330093452856531950980116743845230038882725644771155582815408862781246367549618642117197824000000000000000000000 ≤ (26882058799746255107075506148642102512120957394231535008346911922837350910277634506156004495853194947060190786343989300834827771003663404905439712306830070586145249560849030483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29090951081857370174922041335767656980314390469582952575902196461485043829563473511024697450583665838453512116404291509764203166987572685011157111563711889818866666954773495808 rfl
  have hInt115 : (26882058799746255107075506148642102512120957394231535008346911922837350910277634506156004495853194947060190786343989300834827771003663404905439712306830070586145249560849030483 : Int) * 1099511627776 < ((735709890887 : Int)+1) * 40174988259590807228650738348025262769153472847178408331226608538330093452856531950980116743845230038882725644771155582815408862781246367549618642117197824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11084037177733437053728697012257605788839082377595455755324412076845049623293058439955419293261564200429213528366864073051205695793673682538461530553485934181133333045226504191 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082P06LogY) * q11EdgeS003G013082P06LogP6) / ((1 : Rat) - (q11EdgeS003G013082P06LogY ^ 2))))) + ((q11EdgeS003G013082P06LogK : Rat) * L2.lo))) = N3.frac (735709890887) 1099511627776 := root129_rdn_cert (735709890887 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (40174988259590807228650738348025262769153472847178408331226608538330093452856531950980116743845230038882725644771155582815408862781246367549618642117197824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((735709890889 : Int)-1) * 40174988259590807228650738348025262769153472847178408331226608538330093452856531950980116743845230038882725644771155582815408862781246367549618642117197824000000000000000000000 < (26882058799783682446826646879663770763192730924079784512306022857063497925479222897642726253104189250822699794905434948281087351252127249505952375612963481118208456154626384557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30067758075368698864760341250727164621839051984671164081426563508137219481017921565080458631158517124829810411020224488571774604399113193289310488173792587461181637384818655231 rfl
  have hInt119 : (26882058799783682446826646879663770763192730924079784512306022857063497925479222897642726253104189250822699794905434948281087351252127249505952375612963481118208456154626384557 : Int) * 1099511627776 ≤ (735709890889 : Int) * 40174988259590807228650738348025262769153472847178408331226608538330093452856531950980116743845230038882725644771155582815408862781246367549618642117197824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10107230184222108363890397097298098147314420862507244249800045030192873971838610385899658112686712914052915233750931094243634258382133174260308153943405236538818362615181344768 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082P06LogY) * q11EdgeS003G013082P06LogP6) / ((1 : Rat) - (q11EdgeS003G013082P06LogY ^ 2))))) + ((q11EdgeS003G013082P06LogUp - q11EdgeS003G013082P06LogDown) / q11EdgeS003G013082P06LogDown)) + ((q11EdgeS003G013082P06LogK : Rat) * L2.hi))) = N3.frac (735709890889) 1099511627776 := root129_rup_cert (735709890889 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G013082P06LogPositive.lo = N3.frac (735709890887) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G013082P06LogPositive.hi = N3.frac (735709890889) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (735709890887 : Int) * 1099511627776 = (735709890887 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G013082P06LogY) * q11EdgeS003G013082P06LogP6) / ((1 : Rat) - (q11EdgeS003G013082P06LogY ^ 2))))) + ((q11EdgeS003G013082P06LogK : Rat) * L2.lo))) = q11EdgeS003G013082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (735709890889 : Int) * 1099511627776 = (735709890889 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G013082P06LogY * q11EdgeS003G013082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G013082P06LogY) * q11EdgeS003G013082P06LogP6) / ((1 : Rat) - (q11EdgeS003G013082P06LogY ^ 2))))) + ((q11EdgeS003G013082P06LogUp - q11EdgeS003G013082P06LogDown) / q11EdgeS003G013082P06LogDown)) + ((q11EdgeS003G013082P06LogK : Rat) * L2.hi))) = q11EdgeS003G013082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G013082P06LogValue : QI := ⟨((735709890887 : Rat) / 1099511627776), ((735709890889 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G013082P06LogValue_exact : logI q11EdgeS003G013082P06LogArgument = q11EdgeS003G013082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G013082P06LogArgument q11EdgeS003G013082P06LogK q11EdgeS003G013082P06LogPositive q11EdgeS003G013082P06LogValue q11EdgeS003G013082P06LogK_exact q11EdgeS003G013082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P06LogArgument = N3.frac (3132847383171147835631416314642361513059121) (1604509416404629581060776268527628025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1604509416404629581060776268527628025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1604509416404629581060776268527628024999999 rfl
  have hInt7 : (0 : Int) * 1604509416404629581060776268527628025000000 < (3132847383171147835631416314642361513059121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3132847383171147835631416314642361513059120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G013082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082P06LogPositive.lo = N3.frac (735709890887) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G013082P06LogPositive.hi = N3.frac (735709890889) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G013082P06LogValue.lo = N3.frac (735709890887) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G013082P06LogValue.hi = N3.frac (735709890889) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (735709890887 : Int) * 1099511627776 = (735709890887 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G013082P06LogPositive.lo = q11EdgeS003G013082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (735709890889 : Int) * 1099511627776 = (735709890889 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G013082P06LogPositive.hi = q11EdgeS003G013082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G013082P06AtanMagnitude : Rat := ((1738800501318921690489 : Rat) / 330787242475000000000)
def q11EdgeS003G013082P06AtanReduced : Rat := ((330787242475000000000 : Rat) / 1738800501318921690489)
def q11EdgeS003G013082P06AtanRatio : Rat := ((-415651531418921690489 : Rat) / 7285989247750686761956)
def q11EdgeS003G013082P06AtanDown : Rat := ((-31362501121 : Rat) / 549755813888)
def q11EdgeS003G013082P06AtanUp : Rat := ((-62725002241 : Rat) / 1099511627776)
def q11EdgeS003G013082P06AtanIndex : Nat := 1
theorem q11EdgeS003G013082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G013082P06AtanArgument = q11EdgeS003G013082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G013082P06AtanArgument = N3.frac (1738800501318921690489) (330787242475000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt5 : (0 : Int) * 330787242475000000000 ≤ (1738800501318921690489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1738800501318921690489 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G013082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G013082P06AtanMagnitude = N3.frac (1738800501318921690489) (330787242475000000000) := rfl
  have hInt8 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1738800501318921690489 : Int) * 330787242475000000000 = (1738800501318921690489 : Int) * 330787242475000000000 := rfl
  have hBridge11 : q11EdgeS003G013082P06AtanArgument = q11EdgeS003G013082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G013082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G013082P06AtanMagnitude = q11EdgeS003G013082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G013082P06AtanMagnitude = N3.frac (1738800501318921690489) (330787242475000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt5 : (1 : Int) * 330787242475000000000 < (1738800501318921690489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1408013258843921690488 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G013082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (330787242475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1738800501318921690489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1738800501318921690489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 330787242475000000000 * (1738800501318921690489 : Int) = (330787242475000000000 : Int) * 1 * (1738800501318921690489 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G013082P06AtanMagnitude) = N3.frac (330787242475000000000) (1738800501318921690489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G013082P06AtanReduced = N3.frac (330787242475000000000) (1738800501318921690489) := rfl
  have hInt14 : (1738800501318921690489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1738800501318921690489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (330787242475000000000 : Int) * 1738800501318921690489 = (330787242475000000000 : Int) * 1738800501318921690489 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G013082P06AtanMagnitude) = q11EdgeS003G013082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G013082P06AtanIndex_exact : atIdx q11EdgeS003G013082P06AtanReduced = q11EdgeS003G013082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G013082P06AtanReduced = N3.frac (330787242475000000000) (1738800501318921690489) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1738800501318921690489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1738800501318921690488 rfl
  have hInt12 : (1 : Int) * 1738800501318921690489 ≤ (330787242475000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 907497438481078309511 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G013082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1738800501318921690489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1738800501318921690488 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (330787242475000000000 : Int) * 8 < (3 : Int) * 1738800501318921690489 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2570103564156765071466 rfl
  have hBridge25 : q11EdgeS003G013082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G013082P06AtanIndex]
theorem q11EdgeS003G013082P06AtanRatio_exact : (q11EdgeS003G013082P06AtanReduced - (q11EdgeS003G013082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G013082P06AtanReduced * ((q11EdgeS003G013082P06AtanIndex : Rat) / 4)) = q11EdgeS003G013082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G013082P06AtanReduced = N3.frac (330787242475000000000) (1738800501318921690489) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G013082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G013082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G013082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G013082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1738800501318921690489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6955202005275686761956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((330787242475000000000 : Int) * 4 - (1 : Int) * 1738800501318921690489) * (6955202005275686761956 : Int) = (-415651531418921690489 : Int) * 1738800501318921690489 * 4 := rfl
  have hBridge16 : (q11EdgeS003G013082P06AtanReduced - ((q11EdgeS003G013082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-415651531418921690489) (6955202005275686761956) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1738800501318921690489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1738800501318921690489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (330787242475000000000 : Int) * (1 : Int) * (1738800501318921690489 : Int) = (82696810618750000000 : Int) * 1738800501318921690489 * 4 := rfl
  have hBridge22 : (q11EdgeS003G013082P06AtanReduced * ((q11EdgeS003G013082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (82696810618750000000) (1738800501318921690489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1738800501318921690489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1738800501318921690489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1738800501318921690489 + (82696810618750000000 : Int) * 1) * (1738800501318921690489 : Int) = (1821497311937671690489 : Int) * 1 * 1738800501318921690489 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G013082P06AtanReduced * ((q11EdgeS003G013082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1821497311937671690489) (1738800501318921690489) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6955202005275686761956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1738800501318921690489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7285989247750686761956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1821497311937671690489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-415651531418921690489 : Int) * 1738800501318921690489 * (7285989247750686761956 : Int) = (-415651531418921690489 : Int) * 6955202005275686761956 * (1821497311937671690489 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G013082P06AtanReduced - ((q11EdgeS003G013082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082P06AtanReduced * ((q11EdgeS003G013082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-415651531418921690489) (7285989247750686761956) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G013082P06AtanRatio = N3.frac (-415651531418921690489) (7285989247750686761956) := rfl
  have hInt35 : (7285989247750686761956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7285989247750686761956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-415651531418921690489 : Int) * 7285989247750686761956 = (-415651531418921690489 : Int) * 7285989247750686761956 := rfl
  have hBridge38 : ((q11EdgeS003G013082P06AtanReduced - ((q11EdgeS003G013082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G013082P06AtanReduced * ((q11EdgeS003G013082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G013082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G013082P06AtanDown_exact : rdn q11EdgeS003G013082P06AtanRatio = q11EdgeS003G013082P06AtanDown := by
  have hBridge1 : q11EdgeS003G013082P06AtanRatio = N3.frac (-415651531418921690489) (7285989247750686761956) := rfl
  have hInt2 : 0 < (7285989247750686761956 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-62725002242 : Int) * 7285989247750686761956 ≤ (-415651531418921690489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2343925724495772882888 rfl
  have hInt4 : (-415651531418921690489 : Int) * 1099511627776 < ((-62725002242 : Int)+1) * 7285989247750686761956 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4942063523254913879067 rfl
  have hBridge5 : (rdn q11EdgeS003G013082P06AtanRatio) = N3.frac (-62725002242) 1099511627776 := root129_rdn_cert (-62725002242 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082P06AtanDown = N3.frac (-31362501121) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-62725002242 : Int) * 549755813888 = (-31362501121 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G013082P06AtanRatio) = q11EdgeS003G013082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G013082P06AtanUp_exact : rup q11EdgeS003G013082P06AtanRatio = q11EdgeS003G013082P06AtanUp := by
  have hBridge1 : q11EdgeS003G013082P06AtanRatio = N3.frac (-415651531418921690489) (7285989247750686761956) := rfl
  have hInt2 : 0 < (7285989247750686761956 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-62725002241 : Int)-1) * 7285989247750686761956 < (-415651531418921690489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2343925724495772882887 rfl
  have hInt4 : (-415651531418921690489 : Int) * 1099511627776 ≤ (-62725002241 : Int) * 7285989247750686761956 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4942063523254913879068 rfl
  have hBridge5 : (rup q11EdgeS003G013082P06AtanRatio) = N3.frac (-62725002241) 1099511627776 := root129_rup_cert (-62725002241 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G013082P06AtanUp = N3.frac (-62725002241) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-62725002241 : Int) * 1099511627776 = (-62725002241 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G013082P06AtanRatio) = q11EdgeS003G013082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G013082P06AtanH0 : Rat := ((1246904053126403159951546772325249889543216080476450726816010130205370008491145311824348876436931633112756777968692816851 : Rat) / (495 * 2 ^ 390))
def q11EdgeS003G013082P06AtanH1 : Rat := ((1374028341185902899460637890521251090125993342390042262483221440368517086498254701861755063373869 : Rat) / (495 * 2 ^ 312))
def q11EdgeS003G013082P06AtanH2 : Rat := ((2726754168357374060997683577641707184588783659121246113040830599593522131 : Rat) / (495 * 2 ^ 234))
def q11EdgeS003G013082P06AtanH3 : Rat := ((9020212017464317498394403424337221871795952080959 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G013082P06AtanH4 : Rat := ((3315693545651147694132215 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G013082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G013082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G013082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G013082P06AtanP1 : Rat := ((983606476564726256641 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G013082P06AtanP2 : Rat := ((967481700740075382717566959171756596602881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G013082P06AtanP3 : Rat := ((951621266805794458396788310219214399318644736429299284365982721 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G013082P06AtanP4 : Rat := ((936020841266908779347196175151196535489273744134195515205622428094362793069617500161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G013082P06AtanP5 : Rat := ((920676161669695065693778261227507939108221684946107390739037356748541131570886383245685031211625744819201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G013082P06AtanP6 : Rat := ((905583035437065041919976753392592495315172902266317540448376458700227837549954811990518626904672216584358208297286880070563841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G013082P06AtanH6_exact : hsum (-q11EdgeS003G013082P06AtanDown ^ 2) 6 0 = q11EdgeS003G013082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G013082P06AtanDown = N3.frac (-31362501121) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31362501121 : Int) * (-31362501121 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (983606476564726256641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanDown) = N3.frac (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P06AtanDown ^ 2) = (q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanDown) := pow_two q11EdgeS003G013082P06AtanDown
  have hBridge8 : (q11EdgeS003G013082P06AtanDown ^ 2) = N3.frac (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P06AtanDown ^ 2)) = N3.frac (-983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G013082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G013082P06AtanH5_exact : hsum (-q11EdgeS003G013082P06AtanDown ^ 2) 5 1 = q11EdgeS003G013082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G013082P06AtanDown = N3.frac (-31362501121) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31362501121 : Int) * (-31362501121 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (983606476564726256641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanDown) = N3.frac (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P06AtanDown ^ 2) = (q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanDown) := pow_two q11EdgeS003G013082P06AtanDown
  have hBridge8 : (q11EdgeS003G013082P06AtanDown ^ 2) = N3.frac (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P06AtanDown ^ 2)) = N3.frac (-983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-983606476564726256641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P06AtanDown ^ 2)) * q11EdgeS003G013082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082P06AtanDown ^ 2)) * q11EdgeS003G013082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G013082P06AtanDown ^ 2)) * q11EdgeS003G013082P06AtanH6)) = q11EdgeS003G013082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P06AtanDown ^ 2) 5 0 q11EdgeS003G013082P06AtanH6 q11EdgeS003G013082P06AtanH5 q11EdgeS003G013082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0aeebdb57d1ca1cd : q11EdgeS003G013082P06AtanH4 = N3.frac (3315693545651147694132215) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G013082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P06AtanH4_exact : hsum (-q11EdgeS003G013082P06AtanDown ^ 2) 4 2 = q11EdgeS003G013082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G013082P06AtanDown = N3.frac (-31362501121) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31362501121 : Int) * (-31362501121 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (983606476564726256641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanDown) = N3.frac (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P06AtanDown ^ 2) = (q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanDown) := pow_two q11EdgeS003G013082P06AtanDown
  have hBridge8 : (q11EdgeS003G013082P06AtanDown ^ 2) = N3.frac (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P06AtanDown ^ 2)) = N3.frac (-983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P06AtanH4 = N3.frac (3315693545651147694132215) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0aeebdb57d1ca1cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-983606476564726256641 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-983606476564726256641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P06AtanDown ^ 2)) * q11EdgeS003G013082P06AtanH5) = N3.frac (-983606476564726256641) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-983606476564726256641 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3315693545651147694132215 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082P06AtanDown ^ 2)) * q11EdgeS003G013082P06AtanH5)) = N3.frac (3315693545651147694132215) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3315693545651147694132215 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3315693545651147694132215 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G013082P06AtanDown ^ 2)) * q11EdgeS003G013082P06AtanH5)) = q11EdgeS003G013082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P06AtanDown ^ 2) 4 1 q11EdgeS003G013082P06AtanH5 q11EdgeS003G013082P06AtanH4 q11EdgeS003G013082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a1b02a56abffb28d : q11EdgeS003G013082P06AtanH3 = N3.frac (9020212017464317498394403424337221871795952080959) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G013082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P06AtanH3_exact : hsum (-q11EdgeS003G013082P06AtanDown ^ 2) 3 3 = q11EdgeS003G013082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G013082P06AtanDown = N3.frac (-31362501121) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31362501121 : Int) * (-31362501121 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (983606476564726256641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanDown) = N3.frac (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P06AtanDown ^ 2) = (q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanDown) := pow_two q11EdgeS003G013082P06AtanDown
  have hBridge8 : (q11EdgeS003G013082P06AtanDown ^ 2) = N3.frac (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P06AtanDown ^ 2)) = N3.frac (-983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P06AtanH3 = N3.frac (9020212017464317498394403424337221871795952080959) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a1b02a56abffb28d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P06AtanH4 = N3.frac (3315693545651147694132215) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0aeebdb57d1ca1cd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-983606476564726256641 : Int) * (3315693545651147694132215 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3261337645806329712985211156397044617875789815 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P06AtanDown ^ 2)) * q11EdgeS003G013082P06AtanH4) = N3.frac (-3261337645806329712985211156397044617875789815) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3261337645806329712985211156397044617875789815 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9020212017464317498394403424337221871795952080959 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082P06AtanDown ^ 2)) * q11EdgeS003G013082P06AtanH4)) = N3.frac (9020212017464317498394403424337221871795952080959) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9020212017464317498394403424337221871795952080959 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9020212017464317498394403424337221871795952080959 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G013082P06AtanDown ^ 2)) * q11EdgeS003G013082P06AtanH4)) = q11EdgeS003G013082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P06AtanDown ^ 2) 3 2 q11EdgeS003G013082P06AtanH4 q11EdgeS003G013082P06AtanH3 q11EdgeS003G013082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8f651d5fba5c7928 : q11EdgeS003G013082P06AtanH2 = N3.frac (2726754168357374060997683577641707184588783659121246113040830599593522131) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G013082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P06AtanH2_exact : hsum (-q11EdgeS003G013082P06AtanDown ^ 2) 2 4 = q11EdgeS003G013082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G013082P06AtanDown = N3.frac (-31362501121) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31362501121 : Int) * (-31362501121 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (983606476564726256641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanDown) = N3.frac (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P06AtanDown ^ 2) = (q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanDown) := pow_two q11EdgeS003G013082P06AtanDown
  have hBridge8 : (q11EdgeS003G013082P06AtanDown ^ 2) = N3.frac (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P06AtanDown ^ 2)) = N3.frac (-983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P06AtanH2 = N3.frac (2726754168357374060997683577641707184588783659121246113040830599593522131) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8f651d5fba5c7928
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P06AtanH3 = N3.frac (9020212017464317498394403424337221871795952080959) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a1b02a56abffb28d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-983606476564726256641 : Int) * (9020212017464317498394403424337221871795952080959 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-1267476994337839765295948763998978916371098771645392560705798606199817 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P06AtanDown ^ 2)) * q11EdgeS003G013082P06AtanH3) = N3.frac (-1267476994337839765295948763998978916371098771645392560705798606199817) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-1267476994337839765295948763998978916371098771645392560705798606199817 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2726754168357374060997683577641707184588783659121246113040830599593522131 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082P06AtanDown ^ 2)) * q11EdgeS003G013082P06AtanH3)) = N3.frac (2726754168357374060997683577641707184588783659121246113040830599593522131) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2726754168357374060997683577641707184588783659121246113040830599593522131 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2726754168357374060997683577641707184588783659121246113040830599593522131 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G013082P06AtanDown ^ 2)) * q11EdgeS003G013082P06AtanH3)) = q11EdgeS003G013082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P06AtanDown ^ 2) 2 3 q11EdgeS003G013082P06AtanH3 q11EdgeS003G013082P06AtanH2 q11EdgeS003G013082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_76899c57a4d2ab97 : q11EdgeS003G013082P06AtanH1 = N3.frac (1374028341185902899460637890521251090125993342390042262483221440368517086498254701861755063373869) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G013082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P06AtanH1_exact : hsum (-q11EdgeS003G013082P06AtanDown ^ 2) 1 5 = q11EdgeS003G013082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G013082P06AtanDown = N3.frac (-31362501121) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31362501121 : Int) * (-31362501121 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (983606476564726256641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanDown) = N3.frac (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P06AtanDown ^ 2) = (q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanDown) := pow_two q11EdgeS003G013082P06AtanDown
  have hBridge8 : (q11EdgeS003G013082P06AtanDown ^ 2) = N3.frac (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P06AtanDown ^ 2)) = N3.frac (-983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P06AtanH1 = N3.frac (1374028341185902899460637890521251090125993342390042262483221440368517086498254701861755063373869) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_76899c57a4d2ab97
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P06AtanH2 = N3.frac (2726754168357374060997683577641707184588783659121246113040830599593522131) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8f651d5fba5c7928
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-983606476564726256641 : Int) * (2726754168357374060997683577641707184588783659121246113040830599593522131 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-2682053059996177083028443533343046239031056785144093146707720923147971133798777645232219221971 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P06AtanDown ^ 2)) * q11EdgeS003G013082P06AtanH2) = N3.frac (-2682053059996177083028443533343046239031056785144093146707720923147971133798777645232219221971) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-2682053059996177083028443533343046239031056785144093146707720923147971133798777645232219221971 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1374028341185902899460637890521251090125993342390042262483221440368517086498254701861755063373869 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082P06AtanDown ^ 2)) * q11EdgeS003G013082P06AtanH2)) = N3.frac (1374028341185902899460637890521251090125993342390042262483221440368517086498254701861755063373869) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1374028341185902899460637890521251090125993342390042262483221440368517086498254701861755063373869 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1374028341185902899460637890521251090125993342390042262483221440368517086498254701861755063373869 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G013082P06AtanDown ^ 2)) * q11EdgeS003G013082P06AtanH2)) = q11EdgeS003G013082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P06AtanDown ^ 2) 1 4 q11EdgeS003G013082P06AtanH2 q11EdgeS003G013082P06AtanH1 q11EdgeS003G013082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_aa667a2f3179fa14 : q11EdgeS003G013082P06AtanH0 = N3.frac (1246904053126403159951546772325249889543216080476450726816010130205370008491145311824348876436931633112756777968692816851) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G013082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P06AtanH0_exact : hsum (-q11EdgeS003G013082P06AtanDown ^ 2) 0 6 = q11EdgeS003G013082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G013082P06AtanDown = N3.frac (-31362501121) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31362501121 : Int) * (-31362501121 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (983606476564726256641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanDown) = N3.frac (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G013082P06AtanDown ^ 2) = (q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanDown) := pow_two q11EdgeS003G013082P06AtanDown
  have hBridge8 : (q11EdgeS003G013082P06AtanDown ^ 2) = N3.frac (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G013082P06AtanDown ^ 2)) = N3.frac (-983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G013082P06AtanH0 = N3.frac (1246904053126403159951546772325249889543216080476450726816010130205370008491145311824348876436931633112756777968692816851) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_aa667a2f3179fa14
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G013082P06AtanH1 = N3.frac (1374028341185902899460637890521251090125993342390042262483221440368517086498254701861755063373869) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_76899c57a4d2ab97
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-983606476564726256641 : Int) * (1374028341185902899460637890521251090125993342390042262483221440368517086498254701861755063373869 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-1351503175373941493453218047299795801710059611894623624591804841134457229886320345255078517822494387997196764227114029 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G013082P06AtanDown ^ 2)) * q11EdgeS003G013082P06AtanH1) = N3.frac (-1351503175373941493453218047299795801710059611894623624591804841134457229886320345255078517822494387997196764227114029) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-1351503175373941493453218047299795801710059611894623624591804841134457229886320345255078517822494387997196764227114029 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1246904053126403159951546772325249889543216080476450726816010130205370008491145311824348876436931633112756777968692816851 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082P06AtanDown ^ 2)) * q11EdgeS003G013082P06AtanH1)) = N3.frac (1246904053126403159951546772325249889543216080476450726816010130205370008491145311824348876436931633112756777968692816851) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1246904053126403159951546772325249889543216080476450726816010130205370008491145311824348876436931633112756777968692816851 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1246904053126403159951546772325249889543216080476450726816010130205370008491145311824348876436931633112756777968692816851 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G013082P06AtanDown ^ 2)) * q11EdgeS003G013082P06AtanH1)) = q11EdgeS003G013082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G013082P06AtanDown ^ 2) 0 5 q11EdgeS003G013082P06AtanH1 q11EdgeS003G013082P06AtanH0 q11EdgeS003G013082P06AtanH1_exact hBridge33
theorem q11EdgeS003G013082P06AtanP0_exact : (q11EdgeS003G013082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G013082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G013082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G013082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cfaa248c41cf02e0 : q11EdgeS003G013082P06AtanP1 = N3.frac (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G013082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P06AtanP1_exact : (q11EdgeS003G013082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G013082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G013082P06AtanP1 = N3.frac (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cfaa248c41cf02e0
  have hBridge2 : q11EdgeS003G013082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G013082P06AtanDown = N3.frac (-31362501121) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31362501121 : Int) * (-31362501121 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (983606476564726256641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanDown) = N3.frac (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P06AtanDown ^ 2) = (q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanDown) := pow_two q11EdgeS003G013082P06AtanDown
  have hBridge10 : (q11EdgeS003G013082P06AtanDown ^ 2) = N3.frac (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (983606476564726256641 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (983606476564726256641 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P06AtanP0 * (q11EdgeS003G013082P06AtanDown ^ 2)) = N3.frac (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (983606476564726256641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (983606476564726256641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P06AtanP0 * (q11EdgeS003G013082P06AtanDown ^ 2)) = q11EdgeS003G013082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P06AtanDown ^ 2) 0 q11EdgeS003G013082P06AtanP0 q11EdgeS003G013082P06AtanP1 q11EdgeS003G013082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f0ec8b36420804c0 : q11EdgeS003G013082P06AtanP2 = N3.frac (967481700740075382717566959171756596602881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G013082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P06AtanP2_exact : (q11EdgeS003G013082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G013082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G013082P06AtanP2 = N3.frac (967481700740075382717566959171756596602881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f0ec8b36420804c0
  have hBridge2 : q11EdgeS003G013082P06AtanP1 = N3.frac (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_cfaa248c41cf02e0
  have hBridge3 : q11EdgeS003G013082P06AtanDown = N3.frac (-31362501121) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31362501121 : Int) * (-31362501121 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (983606476564726256641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanDown) = N3.frac (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P06AtanDown ^ 2) = (q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanDown) := pow_two q11EdgeS003G013082P06AtanDown
  have hBridge10 : (q11EdgeS003G013082P06AtanDown ^ 2) = N3.frac (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (983606476564726256641 : Int) * (983606476564726256641 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (967481700740075382717566959171756596602881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P06AtanP1 * (q11EdgeS003G013082P06AtanDown ^ 2)) = N3.frac (967481700740075382717566959171756596602881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (967481700740075382717566959171756596602881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (967481700740075382717566959171756596602881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P06AtanP1 * (q11EdgeS003G013082P06AtanDown ^ 2)) = q11EdgeS003G013082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P06AtanDown ^ 2) 1 q11EdgeS003G013082P06AtanP1 q11EdgeS003G013082P06AtanP2 q11EdgeS003G013082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2abcc3262a2c2609 : q11EdgeS003G013082P06AtanP3 = N3.frac (951621266805794458396788310219214399318644736429299284365982721) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G013082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P06AtanP3_exact : (q11EdgeS003G013082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G013082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G013082P06AtanP3 = N3.frac (951621266805794458396788310219214399318644736429299284365982721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2abcc3262a2c2609
  have hBridge2 : q11EdgeS003G013082P06AtanP2 = N3.frac (967481700740075382717566959171756596602881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f0ec8b36420804c0
  have hBridge3 : q11EdgeS003G013082P06AtanDown = N3.frac (-31362501121) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31362501121 : Int) * (-31362501121 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (983606476564726256641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanDown) = N3.frac (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P06AtanDown ^ 2) = (q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanDown) := pow_two q11EdgeS003G013082P06AtanDown
  have hBridge10 : (q11EdgeS003G013082P06AtanDown ^ 2) = N3.frac (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (967481700740075382717566959171756596602881 : Int) * (983606476564726256641 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (951621266805794458396788310219214399318644736429299284365982721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P06AtanP2 * (q11EdgeS003G013082P06AtanDown ^ 2)) = N3.frac (951621266805794458396788310219214399318644736429299284365982721) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (951621266805794458396788310219214399318644736429299284365982721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (951621266805794458396788310219214399318644736429299284365982721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P06AtanP2 * (q11EdgeS003G013082P06AtanDown ^ 2)) = q11EdgeS003G013082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P06AtanDown ^ 2) 2 q11EdgeS003G013082P06AtanP2 q11EdgeS003G013082P06AtanP3 q11EdgeS003G013082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e93e93d6f46cb903 : q11EdgeS003G013082P06AtanP4 = N3.frac (936020841266908779347196175151196535489273744134195515205622428094362793069617500161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G013082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P06AtanP4_exact : (q11EdgeS003G013082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G013082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G013082P06AtanP4 = N3.frac (936020841266908779347196175151196535489273744134195515205622428094362793069617500161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e93e93d6f46cb903
  have hBridge2 : q11EdgeS003G013082P06AtanP3 = N3.frac (951621266805794458396788310219214399318644736429299284365982721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2abcc3262a2c2609
  have hBridge3 : q11EdgeS003G013082P06AtanDown = N3.frac (-31362501121) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31362501121 : Int) * (-31362501121 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (983606476564726256641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanDown) = N3.frac (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P06AtanDown ^ 2) = (q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanDown) := pow_two q11EdgeS003G013082P06AtanDown
  have hBridge10 : (q11EdgeS003G013082P06AtanDown ^ 2) = N3.frac (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (951621266805794458396788310219214399318644736429299284365982721 : Int) * (983606476564726256641 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (936020841266908779347196175151196535489273744134195515205622428094362793069617500161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P06AtanP3 * (q11EdgeS003G013082P06AtanDown ^ 2)) = N3.frac (936020841266908779347196175151196535489273744134195515205622428094362793069617500161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (936020841266908779347196175151196535489273744134195515205622428094362793069617500161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (936020841266908779347196175151196535489273744134195515205622428094362793069617500161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P06AtanP3 * (q11EdgeS003G013082P06AtanDown ^ 2)) = q11EdgeS003G013082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P06AtanDown ^ 2) 3 q11EdgeS003G013082P06AtanP3 q11EdgeS003G013082P06AtanP4 q11EdgeS003G013082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c547103947c6c2e7 : q11EdgeS003G013082P06AtanP5 = N3.frac (920676161669695065693778261227507939108221684946107390739037356748541131570886383245685031211625744819201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G013082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P06AtanP5_exact : (q11EdgeS003G013082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G013082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G013082P06AtanP5 = N3.frac (920676161669695065693778261227507939108221684946107390739037356748541131570886383245685031211625744819201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c547103947c6c2e7
  have hBridge2 : q11EdgeS003G013082P06AtanP4 = N3.frac (936020841266908779347196175151196535489273744134195515205622428094362793069617500161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e93e93d6f46cb903
  have hBridge3 : q11EdgeS003G013082P06AtanDown = N3.frac (-31362501121) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31362501121 : Int) * (-31362501121 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (983606476564726256641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanDown) = N3.frac (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P06AtanDown ^ 2) = (q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanDown) := pow_two q11EdgeS003G013082P06AtanDown
  have hBridge10 : (q11EdgeS003G013082P06AtanDown ^ 2) = N3.frac (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (936020841266908779347196175151196535489273744134195515205622428094362793069617500161 : Int) * (983606476564726256641 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (920676161669695065693778261227507939108221684946107390739037356748541131570886383245685031211625744819201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P06AtanP4 * (q11EdgeS003G013082P06AtanDown ^ 2)) = N3.frac (920676161669695065693778261227507939108221684946107390739037356748541131570886383245685031211625744819201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (920676161669695065693778261227507939108221684946107390739037356748541131570886383245685031211625744819201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (920676161669695065693778261227507939108221684946107390739037356748541131570886383245685031211625744819201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P06AtanP4 * (q11EdgeS003G013082P06AtanDown ^ 2)) = q11EdgeS003G013082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P06AtanDown ^ 2) 4 q11EdgeS003G013082P06AtanP4 q11EdgeS003G013082P06AtanP5 q11EdgeS003G013082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2b93f0f71196b49f : q11EdgeS003G013082P06AtanP6 = N3.frac (905583035437065041919976753392592495315172902266317540448376458700227837549954811990518626904672216584358208297286880070563841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G013082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P06AtanP6_exact : (q11EdgeS003G013082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G013082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G013082P06AtanP6 = N3.frac (905583035437065041919976753392592495315172902266317540448376458700227837549954811990518626904672216584358208297286880070563841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2b93f0f71196b49f
  have hBridge2 : q11EdgeS003G013082P06AtanP5 = N3.frac (920676161669695065693778261227507939108221684946107390739037356748541131570886383245685031211625744819201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c547103947c6c2e7
  have hBridge3 : q11EdgeS003G013082P06AtanDown = N3.frac (-31362501121) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31362501121 : Int) * (-31362501121 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (983606476564726256641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanDown) = N3.frac (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G013082P06AtanDown ^ 2) = (q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanDown) := pow_two q11EdgeS003G013082P06AtanDown
  have hBridge10 : (q11EdgeS003G013082P06AtanDown ^ 2) = N3.frac (983606476564726256641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (920676161669695065693778261227507939108221684946107390739037356748541131570886383245685031211625744819201 : Int) * (983606476564726256641 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (905583035437065041919976753392592495315172902266317540448376458700227837549954811990518626904672216584358208297286880070563841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G013082P06AtanP5 * (q11EdgeS003G013082P06AtanDown ^ 2)) = N3.frac (905583035437065041919976753392592495315172902266317540448376458700227837549954811990518626904672216584358208297286880070563841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (905583035437065041919976753392592495315172902266317540448376458700227837549954811990518626904672216584358208297286880070563841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (905583035437065041919976753392592495315172902266317540448376458700227837549954811990518626904672216584358208297286880070563841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G013082P06AtanP5 * (q11EdgeS003G013082P06AtanDown ^ 2)) = q11EdgeS003G013082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G013082P06AtanDown ^ 2) 5 q11EdgeS003G013082P06AtanP5 q11EdgeS003G013082P06AtanP6 q11EdgeS003G013082P06AtanP5_exact hBridge19
def q11EdgeS003G013082P06AtanSeries : QI := ⟨((-153647939523860966081369311394404946558504811089861469426594586465689158486857784961421218227588147119261301163598311845706274467353897590021865404027674607 : Rat) / (6435 * 2 ^ 507)), ((-153647939521408734360361545720548191243377159035818164516263234932843602118848449295333551901199240797902235550129050581790991029031289567465255981985259537 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS003G013082P06AtanShifted : QI := ⟨((48338889459078287474194979907636719709307461020916688642039920663012237293714688172315286008835852993104753408851928913265804006496231552176705434131660589808384857446721 : Rat) / (613689422607421875 * 2 ^ 507)), ((48338889459312150515729424566457877506750143309373530935753200289268708887534547727963566467022394645411459783283850179462948336166850122612644608954071634034109200099007 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS003G013082P06AtanPositive : QI := ⟨((355563401599220510790997846427288607861020378696972844585448360932003214141635054193922000422275306098985108750439871472501149310661625313476637128954252587218069227149633 : Rat) / (613689422607421875 * 2 ^ 507)), ((355563401599454373833817952009071903899035257988547704490521143217334827454224748951822393977377380024282161990357461272100756763645283987485837598080421718864336115885759 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS003G013082P06AtanValue : QI := ⟨((760204513273 : Rat) / 549755813888), ((380102256637 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_95d6a3ed06c8a600 : q11EdgeS003G013082P06AtanSeries.lo = N3.frac (-153647939523860966081369311394404946558504811089861469426594586465689158486857784961421218227588147119261301163598311845706274467353897590021865404027674607) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db3ae485d7d9813b : q11EdgeS003G013082P06AtanSeries.hi = N3.frac (-153647939521408734360361545720548191243377159035818164516263234932843602118848449295333551901199240797902235550129050581790991029031289567465255981985259537) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P06AtanSeries_exact : atser q11EdgeS003G013082P06AtanRatio = q11EdgeS003G013082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G013082P06AtanRatio q11EdgeS003G013082P06AtanDown q11EdgeS003G013082P06AtanUp q11EdgeS003G013082P06AtanH0 q11EdgeS003G013082P06AtanP6 q11EdgeS003G013082P06AtanSeries
    q11EdgeS003G013082P06AtanDown_exact q11EdgeS003G013082P06AtanUp_exact q11EdgeS003G013082P06AtanH0_exact q11EdgeS003G013082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P06AtanDown = N3.frac (-31362501121) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G013082P06AtanUp = N3.frac (-62725002241) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G013082P06AtanH0 = N3.frac (1246904053126403159951546772325249889543216080476450726816010130205370008491145311824348876436931633112756777968692816851) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_aa667a2f3179fa14
  have hBridge7 : q11EdgeS003G013082P06AtanP6 = N3.frac (905583035437065041919976753392592495315172902266317540448376458700227837549954811990518626904672216584358208297286880070563841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2b93f0f71196b49f
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-31362501121 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31362501120 rfl
  have hBridge11 : q11EdgeS003G013082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-31362501121 : Int) * (1246904053126403159951546772325249889543216080476450726816010130205370008491145311824348876436931633112756777968692816851 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (-39106029763956262658678327952734581437404240501887912133868382469313272851523324360665036192348358829299195168443476571394135189971 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanH0) = N3.frac (-39106029763956262658678327952734581437404240501887912133868382469313272851523324360665036192348358829299195168443476571394135189971) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G013082P06AtanDown) = N3.frac (31362501121) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-31362501121) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (31362501121 : Int) * (905583035437065041919976753392592495315172902266317540448376458700227837549954811990518626904672216584358208297286880070563841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (28401348964053535102165182920569122687418297395636207302854169528615905758115863684551984677669163152764489098789211277471651022464565761 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G013082P06AtanDown) * q11EdgeS003G013082P06AtanP6) = N3.frac (28401348964053535102165182920569122687418297395636207302854169528615905758115863684551984677669163152764489098789211277471651022464565761) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (28401348964053535102165182920569122687418297395636207302854169528615905758115863684551984677669163152764489098789211277471651022464565761 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (28401348964053535102165182920569122687418297395636207302854169528615905758115863684551984677669163152764489098789211277471651022464565761 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G013082P06AtanDown) * q11EdgeS003G013082P06AtanP6) / (13 : Rat)) = N3.frac (28401348964053535102165182920569122687418297395636207302854169528615905758115863684551984677669163152764489098789211277471651022464565761) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-39106029763956262658678327952734581437404240501887912133868382469313272851523324360665036192348358829299195168443476571394135189971 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (28401348964053535102165182920569122687418297395636207302854169528615905758115863684551984677669163152764489098789211277471651022464565761 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-153647939523860966081369311394404946558504811089861469426594586465689158486857784961421218227588147119261301163598311845706274467353897590021865404027674607 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanH0) - (((-q11EdgeS003G013082P06AtanDown) * q11EdgeS003G013082P06AtanP6) / (13 : Rat))) = N3.frac (-153647939523860966081369311394404946558504811089861469426594586465689158486857784961421218227588147119261301163598311845706274467353897590021865404027674607) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-39106029763956262658678327952734581437404240501887912133868382469313272851523324360665036192348358829299195168443476571394135189971 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (28401348964053535102165182920569122687418297395636207302854169528615905758115863684551984677669163152764489098789211277471651022464565761 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-153647939523860937964033836981405195414973719726430008882480164785843928661229951631674517692883099412796470271126790608862066666034732893087353164107571217 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanH0) + (((-q11EdgeS003G013082P06AtanDown) * q11EdgeS003G013082P06AtanP6) / (13 : Rat))) = N3.frac (-153647939523860937964033836981405195414973719726430008882480164785843928661229951631674517692883099412796470271126790608862066666034732893087353164107571217) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-62725002241 : Int) * 549755813888 - (-31362501121 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G013082P06AtanUp - q11EdgeS003G013082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-153647939523860937964033836981405195414973719726430008882480164785843928661229951631674517692883099412796470271126790608862066666034732893087353164107571217 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-153647939521408734360361545720548191243377159035818164516263234932843602118848449295333551901199240797902235550129050581790991029031289567465255981985259537 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanH0) + (((-q11EdgeS003G013082P06AtanDown) * q11EdgeS003G013082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G013082P06AtanUp - q11EdgeS003G013082P06AtanDown)) = N3.frac (-153647939521408734360361545720548191243377159035818164516263234932843602118848449295333551901199240797902235550129050581790991029031289567465255981985259537) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G013082P06AtanSeries.lo = N3.frac (-153647939523860966081369311394404946558504811089861469426594586465689158486857784961421218227588147119261301163598311845706274467353897590021865404027674607) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_95d6a3ed06c8a600
  have hBridge53 : q11EdgeS003G013082P06AtanSeries.hi = N3.frac (-153647939521408734360361545720548191243377159035818164516263234932843602118848449295333551901199240797902235550129050581790991029031289567465255981985259537) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db3ae485d7d9813b
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-153647939523860966081369311394404946558504811089861469426594586465689158486857784961421218227588147119261301163598311845706274467353897590021865404027674607 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-153647939523860966081369311394404946558504811089861469426594586465689158486857784961421218227588147119261301163598311845706274467353897590021865404027674607 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanH0) - (((-q11EdgeS003G013082P06AtanDown) * q11EdgeS003G013082P06AtanP6) / (13 : Rat))) = q11EdgeS003G013082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-153647939521408734360361545720548191243377159035818164516263234932843602118848449295333551901199240797902235550129050581790991029031289567465255981985259537 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-153647939521408734360361545720548191243377159035818164516263234932843602118848449295333551901199240797902235550129050581790991029031289567465255981985259537 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G013082P06AtanDown * q11EdgeS003G013082P06AtanH0) + (((-q11EdgeS003G013082P06AtanDown) * q11EdgeS003G013082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G013082P06AtanUp - q11EdgeS003G013082P06AtanDown)) = q11EdgeS003G013082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0c2fc8a9781fd96e : q11EdgeS003G013082P06AtanShifted.lo = N3.frac (48338889459078287474194979907636719709307461020916688642039920663012237293714688172315286008835852993104753408851928913265804006496231552176705434131660589808384857446721) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e48d97bed5aafdc : q11EdgeS003G013082P06AtanShifted.hi = N3.frac (48338889459312150515729424566457877506750143309373530935753200289268708887534547727963566467022394645411459783283850179462948336166850122612644608954071634034109200099007) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P06AtanShifted_exact : atanS q11EdgeS003G013082P06AtanReduced = q11EdgeS003G013082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G013082P06AtanReduced q11EdgeS003G013082P06AtanRatio q11EdgeS003G013082P06AtanIndex q11EdgeS003G013082P06AtanSeries q11EdgeS003G013082P06AtanShifted
    q11EdgeS003G013082P06AtanIndex_exact q11EdgeS003G013082P06AtanRatio_exact q11EdgeS003G013082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G013082P06AtanSeries.lo = N3.frac (-153647939523860966081369311394404946558504811089861469426594586465689158486857784961421218227588147119261301163598311845706274467353897590021865404027674607) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_95d6a3ed06c8a600
  have hBridge9 : q11EdgeS003G013082P06AtanSeries.hi = N3.frac (-153647939521408734360361545720548191243377159035818164516263234932843602118848449295333551901199240797902235550129050581790991029031289567465255981985259537) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db3ae485d7d9813b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-153647939523860966081369311394404946558504811089861469426594586465689158486857784961421218227588147119261301163598311845706274467353897590021865404027674607 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (48338889459078287474194979907636719709307461020916688642039920663012237293714688172315286008835852993104753408851928913265804006496231552176705434131660589808384857446721 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G013082P06AtanSeries.lo) = N3.frac (48338889459078287474194979907636719709307461020916688642039920663012237293714688172315286008835852993104753408851928913265804006496231552176705434131660589808384857446721) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-153647939521408734360361545720548191243377159035818164516263234932843602118848449295333551901199240797902235550129050581790991029031289567465255981985259537 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (48338889459312150515729424566457877506750143309373530935753200289268708887534547727963566467022394645411459783283850179462948336166850122612644608954071634034109200099007 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G013082P06AtanSeries.hi) = N3.frac (48338889459312150515729424566457877506750143309373530935753200289268708887534547727963566467022394645411459783283850179462948336166850122612644608954071634034109200099007) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G013082P06AtanShifted.lo = N3.frac (48338889459078287474194979907636719709307461020916688642039920663012237293714688172315286008835852993104753408851928913265804006496231552176705434131660589808384857446721) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0c2fc8a9781fd96e
  have hBridge21 : q11EdgeS003G013082P06AtanShifted.hi = N3.frac (48338889459312150515729424566457877506750143309373530935753200289268708887534547727963566467022394645411459783283850179462948336166850122612644608954071634034109200099007) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1e48d97bed5aafdc
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (48338889459078287474194979907636719709307461020916688642039920663012237293714688172315286008835852993104753408851928913265804006496231552176705434131660589808384857446721 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (48338889459078287474194979907636719709307461020916688642039920663012237293714688172315286008835852993104753408851928913265804006496231552176705434131660589808384857446721 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G013082P06AtanSeries.lo) = q11EdgeS003G013082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (48338889459312150515729424566457877506750143309373530935753200289268708887534547727963566467022394645411459783283850179462948336166850122612644608954071634034109200099007 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (48338889459312150515729424566457877506750143309373530935753200289268708887534547727963566467022394645411459783283850179462948336166850122612644608954071634034109200099007 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G013082P06AtanSeries.hi) = q11EdgeS003G013082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G013082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a19a7bade9a93828 : q11EdgeS003G013082P06AtanPositive.lo = N3.frac (355563401599220510790997846427288607861020378696972844585448360932003214141635054193922000422275306098985108750439871472501149310661625313476637128954252587218069227149633) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ca67e658bd99d233 : q11EdgeS003G013082P06AtanPositive.hi = N3.frac (355563401599454373833817952009071903899035257988547704490521143217334827454224748951822393977377380024282161990357461272100756763645283987485837598080421718864336115885759) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G013082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G013082P06AtanPositive_exact : atanP q11EdgeS003G013082P06AtanMagnitude = q11EdgeS003G013082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G013082P06AtanMagnitude q11EdgeS003G013082P06AtanReduced q11EdgeS003G013082P06AtanShifted q11EdgeS003G013082P06AtanPositive
    q11EdgeS003G013082P06AtanReduced_exact q11EdgeS003G013082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P06AtanMagnitude = N3.frac (1738800501318921690489) (330787242475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt7 : (1 : Int) * 330787242475000000000 < (1738800501318921690489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1408013258843921690488 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G013082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G013082P06AtanShifted.lo = N3.frac (48338889459078287474194979907636719709307461020916688642039920663012237293714688172315286008835852993104753408851928913265804006496231552176705434131660589808384857446721) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0c2fc8a9781fd96e
  have hBridge24 : q11EdgeS003G013082P06AtanShifted.hi = N3.frac (48338889459312150515729424566457877506750143309373530935753200289268708887534547727963566467022394645411459783283850179462948336166850122612644608954071634034109200099007) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1e48d97bed5aafdc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (48338889459312150515729424566457877506750143309373530935753200289268708887534547727963566467022394645411459783283850179462948336166850122612644608954071634034109200099007 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (355563401599220510790997846427288607861020378696972844585448360932003214141635054193922000422275306098985108750439871472501149310661625313476637128954252587218069227149633 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082P06AtanShifted.hi) = N3.frac (355563401599220510790997846427288607861020378696972844585448360932003214141635054193922000422275306098985108750439871472501149310661625313476637128954252587218069227149633) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (48338889459078287474194979907636719709307461020916688642039920663012237293714688172315286008835852993104753408851928913265804006496231552176705434131660589808384857446721 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (355563401599454373833817952009071903899035257988547704490521143217334827454224748951822393977377380024282161990357461272100756763645283987485837598080421718864336115885759 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082P06AtanShifted.lo) = N3.frac (355563401599454373833817952009071903899035257988547704490521143217334827454224748951822393977377380024282161990357461272100756763645283987485837598080421718864336115885759) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G013082P06AtanPositive.lo = N3.frac (355563401599220510790997846427288607861020378696972844585448360932003214141635054193922000422275306098985108750439871472501149310661625313476637128954252587218069227149633) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a19a7bade9a93828
  have hBridge46 : q11EdgeS003G013082P06AtanPositive.hi = N3.frac (355563401599454373833817952009071903899035257988547704490521143217334827454224748951822393977377380024282161990357461272100756763645283987485837598080421718864336115885759) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ca67e658bd99d233
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (355563401599220510790997846427288607861020378696972844585448360932003214141635054193922000422275306098985108750439871472501149310661625313476637128954252587218069227149633 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (355563401599220510790997846427288607861020378696972844585448360932003214141635054193922000422275306098985108750439871472501149310661625313476637128954252587218069227149633 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G013082P06AtanShifted.hi) = q11EdgeS003G013082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (355563401599454373833817952009071903899035257988547704490521143217334827454224748951822393977377380024282161990357461272100756763645283987485837598080421718864336115885759 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (355563401599454373833817952009071903899035257988547704490521143217334827454224748951822393977377380024282161990357461272100756763645283987485837598080421718864336115885759 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G013082P06AtanShifted.lo) = q11EdgeS003G013082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G013082P06AtanValue_exact : atanI q11EdgeS003G013082P06AtanArgument = q11EdgeS003G013082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G013082P06AtanArgument q11EdgeS003G013082P06AtanMagnitude q11EdgeS003G013082P06AtanPositive q11EdgeS003G013082P06AtanValue
    q11EdgeS003G013082P06AtanMagnitude_exact q11EdgeS003G013082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P06AtanArgument = N3.frac (1738800501318921690489) (330787242475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (330787242475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330787242474999999999 rfl
  have hInt7 : (0 : Int) * 330787242475000000000 ≤ (1738800501318921690489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1738800501318921690489 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G013082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G013082P06AtanPositive.lo = N3.frac (355563401599220510790997846427288607861020378696972844585448360932003214141635054193922000422275306098985108750439871472501149310661625313476637128954252587218069227149633) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a19a7bade9a93828
  have hBridge10 : q11EdgeS003G013082P06AtanPositive.hi = N3.frac (355563401599454373833817952009071903899035257988547704490521143217334827454224748951822393977377380024282161990357461272100756763645283987485837598080421718864336115885759) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ca67e658bd99d233
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1520409026546 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (355563401599220510790997846427288607861020378696972844585448360932003214141635054193922000422275306098985108750439871472501149310661625313476637128954252587218069227149633 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 111245159965173943937826607334348255189619533447707954142358322764705377961153008284541101611288992772111978405720567221014255050131436501465702486270707423147272551006208 rfl
  have hInt13 : (355563401599220510790997846427288607861020378696972844585448360932003214141635054193922000422275306098985108750439871472501149310661625313476637128954252587218069227149633 : Int) * 1099511627776 < ((1520409026546 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 145887024627253704176612793289255267082280998367320389611608717685717241421953446313528271485844713908380646256887453493638003810620180982642806730497292576852727448993791 rfl
  have hBridge14 : (rdn q11EdgeS003G013082P06AtanPositive.lo) = N3.frac (1520409026546) 1099511627776 := root129_rdn_cert (1520409026546 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1520409026548 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (355563401599454373833817952009071903899035257988547704490521143217334827454224748951822393977377380024282161990357461272100756763645283987485837598080421718864336115885759 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 111248110260528973590122526354976238505346938418411300686610723591969555840082507527772579951004118249543174395530570187045932777217570826574247524974048891136250147241983 rfl
  have hInt17 : (355563401599454373833817952009071903899035257988547704490521143217334827454224748951822393977377380024282161990357461272100756763645283987485837598080421718864336115885759 : Int) * 1099511627776 ≤ (1520409026548 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 145884074331898674524316874268627283766553593396617043067356316858453063543023947070296793146129588430949450267077450527606326083534046657534261691793951108863749852758016 rfl
  have hBridge18 : (rup q11EdgeS003G013082P06AtanPositive.hi) = N3.frac (1520409026548) 1099511627776 := root129_rup_cert (1520409026548 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G013082P06AtanValue.lo = N3.frac (760204513273) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G013082P06AtanValue.hi = N3.frac (380102256637) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1520409026546 : Int) * 549755813888 = (760204513273 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G013082P06AtanPositive.lo) = q11EdgeS003G013082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1520409026548 : Int) * 274877906944 = (380102256637 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G013082P06AtanPositive.hi) = q11EdgeS003G013082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G013082P06 : EV := ⟨⟨((-303654284735 : Rat) / 549755813888), ((-607308569467 : Rat) / 1099511627776)⟩, ⟨((735709890887 : Rat) / 2199023255552), ((735709890889 : Rat) / 2199023255552)⟩, ⟨((760204513273 : Rat) / 549755813888), ((380102256637 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G013082P06AtU_exact : edge q11EdgeS003G013082P06U q11EdgeS003G013082Y = q11EdgeS003G013082P06 := by
  refine q11Edge082_exact q11EdgeS003G013082P06U q11EdgeS003G013082Y q11EdgeS003G013082P06LogArgument q11EdgeS003G013082P06AtanArgument q11EdgeS003G013082P06LogValue q11EdgeS003G013082P06AtanValue q11EdgeS003G013082P06
    q11EdgeS003G013082P06LogArgument_exact q11EdgeS003G013082P06AtanArgument_exact q11EdgeS003G013082P06LogValue_exact q11EdgeS003G013082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G013082P06U = N3.frac (1738800501318921690489) (1266692313233418805000) := rfl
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
  have hInt18 : (0 : Int) * 1266692313233418805000 ≤ (1738800501318921690489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1738800501318921690489 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G013082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (253338462646683761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 253338462646683760 rfl
  have hInt22 : (0 : Int) * 253338462646683761 ≤ (66157448495000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66157448495000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G013082P06LogValue.lo = N3.frac (735709890887) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G013082P06LogValue.hi = N3.frac (735709890889) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (735709890887 : Int) * (2199023255552 : Int) = (735709890887 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P06LogValue.lo) = N3.frac (735709890887) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (735709890889 : Int) * (2199023255552 : Int) = (735709890889 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P06LogValue.hi) = N3.frac (735709890889) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G013082P06AtanValue.lo = N3.frac (760204513273) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G013082P06AtanValue.hi = N3.frac (380102256637) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((735709890887 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1463313364665 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1463313364665) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (557097170885849270450831491072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1738800501318921690489 : Int) * (-1463313364665 : Int) * (557097170885849270450831491072000 : Int) = (-508882002413236013827821663834237 : Int) * 1266692313233418805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P06LogValue.lo) - (1 : Rat))) = N3.frac (-508882002413236013827821663834237) (557097170885849270450831491072000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2176160823772848712698560512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (66157448495000000 : Int) * (760204513273 : Int) * (2176160823772848712698560512 : Int) = (785831108320703771470859375 : Int) * 253338462646683761 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G013082Y * q11EdgeS003G013082P06AtanValue.lo) = N3.frac (785831108320703771470859375) (2176160823772848712698560512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (557097170885849270450831491072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2176160823772848712698560512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (557097170885849270450831491072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-508882002413236013827821663834237 : Int) * 2176160823772848712698560512 + (785831108320703771470859375 : Int) * 557097170885849270450831491072000) * (557097170885849270450831491072000 : Int) = (-307709238683135848331281663834237 : Int) * 557097170885849270450831491072000 * 2176160823772848712698560512 := rfl
  have hBridge57 : ((q11EdgeS003G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P06AtanValue.lo)) = N3.frac (-307709238683135848331281663834237) (557097170885849270450831491072000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((735709890889 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1463313364663 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1463313364663) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1266692313233418805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1738800501318921690489 : Int) * (-1463313364663 : Int) * (2785485854429246352254157455360000 : Int) = (-2544410012062702468136470475790207 : Int) * 1266692313233418805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P06LogValue.hi) - (1 : Rat))) = N3.frac (-2544410012062702468136470475790207) (2785485854429246352254157455360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (253338462646683761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1088080411886424356349280256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (66157448495000000 : Int) * (380102256637 : Int) * (1088080411886424356349280256 : Int) = (392915554160868740801796875 : Int) * 253338462646683761 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G013082Y * q11EdgeS003G013082P06AtanValue.hi) = N3.frac (392915554160868740801796875) (1088080411886424356349280256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1088080411886424356349280256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2785485854429246352254157455360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2544410012062702468136470475790207 : Int) * 1088080411886424356349280256 + (392915554160868740801796875 : Int) * 2785485854429246352254157455360000) * (2785485854429246352254157455360000 : Int) = (-1538546193410878491683870475790207 : Int) * 2785485854429246352254157455360000 * 1088080411886424356349280256 := rfl
  have hBridge77 : ((q11EdgeS003G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P06AtanValue.hi)) = N3.frac (-1538546193410878491683870475790207) (2785485854429246352254157455360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (557097170885849270450831491072000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-607308569470 : Int) * 557097170885849270450831491072000 ≤ (-307709238683135848331281663834237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 260849824671459312239843462873088 rfl
  have hInt80 : (-307709238683135848331281663834237 : Int) * 1099511627776 < ((-607308569470 : Int)+1) * 557097170885849270450831491072000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296247346214389958210988028198911 rfl
  have hBridge81 : (rdn ((q11EdgeS003G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P06AtanValue.lo))) = N3.frac (-607308569470) 1099511627776 := root129_rdn_cert (-607308569470 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2785485854429246352254157455360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-607308569467 : Int)-1) * 2785485854429246352254157455360000 < (-1538546193410878491683870475790207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1011757831349475330270570498490367 rfl
  have hInt84 : (-1538546193410878491683870475790207 : Int) * 1099511627776 ≤ (-607308569467 : Int) * 2785485854429246352254157455360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1773728023079771021983586956869632 rfl
  have hBridge85 : (rup ((q11EdgeS003G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P06AtanValue.hi))) = N3.frac (-607308569467) 1099511627776 := root129_rup_cert (-607308569467 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G013082P06.g.lo = N3.frac (-303654284735) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-607308569470 : Int) * 549755813888 = (-303654284735 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P06AtanValue.lo))) = q11EdgeS003G013082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G013082P06.g.hi = N3.frac (-607308569467) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-607308569467 : Int) * 1099511627776 = (-607308569467 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G013082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G013082Y * q11EdgeS003G013082P06AtanValue.hi))) = q11EdgeS003G013082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G013082P06.l.lo = N3.frac (735709890887) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735709890887 : Int) * 2199023255552 = (735709890887 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P06LogValue.lo) = q11EdgeS003G013082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G013082P06.l.hi = N3.frac (735709890889) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (735709890889 : Int) * 2199023255552 = (735709890889 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G013082P06LogValue.hi) = q11EdgeS003G013082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G013082P06.a.lo = N3.frac (760204513273) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (760204513273 : Int) * 549755813888 = (760204513273 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G013082P06AtanValue.lo = q11EdgeS003G013082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G013082P06.a.hi = N3.frac (380102256637) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (380102256637 : Int) * 274877906944 = (380102256637 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G013082P06AtanValue.hi = q11EdgeS003G013082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G013082P06_exact : edge (q11EdgeS003G013082X - pinnedEdge 6) q11EdgeS003G013082Y = q11EdgeS003G013082P06 := by
  rw [q11EdgeS003G013082P06U_exact]
  exact q11EdgeS003G013082P06AtU_exact

end Li2Lean.P0.Q11Data
end
