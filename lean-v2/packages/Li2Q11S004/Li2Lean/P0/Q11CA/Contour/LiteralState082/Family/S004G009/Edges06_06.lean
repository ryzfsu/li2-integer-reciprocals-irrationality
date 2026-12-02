/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G009.Coordinates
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
def q11EdgeS004G009082P06U : Rat := ((101047591300271180169 : Rat) / 85799672839270405000)
def q11EdgeS004G009082P06LogArgument : Rat := ((13354893194806790744248189898084058868561 : Rat) / 7361583859325835640989132708864025000000)
def q11EdgeS004G009082P06AtanArgument : Rat := ((101047591300271180169 : Rat) / 56073857431250000000)
theorem q11EdgeS004G009082P06U_exact : q11EdgeS004G009082X - pinnedEdge 6 = q11EdgeS004G009082P06U := by
  have hBridge1 : q11EdgeS004G009082X = N3.frac (186847264139541585169) (85799672839270405000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186847264139541585169 : Int) * 32 - (32 : Int) * 85799672839270405000) * (85799672839270405000 : Int) = (101047591300271180169 : Int) * 85799672839270405000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G009082X - pinnedEdge 6) = N3.frac (101047591300271180169) (85799672839270405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G009082P06U = N3.frac (101047591300271180169) (85799672839270405000) := rfl
  have hInt9 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (101047591300271180169 : Int) * 85799672839270405000 = (101047591300271180169 : Int) * 85799672839270405000 := rfl
  have hBridge12 : (q11EdgeS004G009082X - pinnedEdge 6) = q11EdgeS004G009082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G009082P06LogArgument_exact : q11EdgeS004G009082P06U ^ 2 + q11EdgeS004G009082Y ^ 2 = q11EdgeS004G009082P06LogArgument := by
  have hBridge1 : q11EdgeS004G009082P06U = N3.frac (101047591300271180169) (85799672839270405000) := rfl
  have hInt2 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (101047591300271180169 : Int) * (101047591300271180169 : Int) * (7361583859325835640989132708864025000000 : Int) = (10210615707586639895771627398084058868561 : Int) * 85799672839270405000 * 85799672839270405000 := rfl
  have hBridge6 : (q11EdgeS004G009082P06U * q11EdgeS004G009082P06U) = N3.frac (10210615707586639895771627398084058868561) (7361583859325835640989132708864025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P06U ^ 2) = (q11EdgeS004G009082P06U * q11EdgeS004G009082P06U) := pow_two q11EdgeS004G009082P06U
  have hBridge8 : (q11EdgeS004G009082P06U ^ 2) = N3.frac (10210615707586639895771627398084058868561) (7361583859325835640989132708864025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082Y = N3.frac (11214771486250000) (17159934567854081) := rfl
  have hInt10 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (294463354373033425639565308354561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11214771486250000 : Int) * (11214771486250000 : Int) * (294463354373033425639565308354561 : Int) = (125771099488806033939062500000000 : Int) * 17159934567854081 * 17159934567854081 := rfl
  have hBridge14 : (q11EdgeS004G009082Y * q11EdgeS004G009082Y) = N3.frac (125771099488806033939062500000000) (294463354373033425639565308354561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G009082Y ^ 2) = (q11EdgeS004G009082Y * q11EdgeS004G009082Y) := pow_two q11EdgeS004G009082Y
  have hBridge16 : (q11EdgeS004G009082Y ^ 2) = N3.frac (125771099488806033939062500000000) (294463354373033425639565308354561) := hBridge15.trans hBridge14
  have hInt17 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (294463354373033425639565308354561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((10210615707586639895771627398084058868561 : Int) * 294463354373033425639565308354561 + (125771099488806033939062500000000 : Int) * 7361583859325835640989132708864025000000) * (7361583859325835640989132708864025000000 : Int) = (13354893194806790744248189898084058868561 : Int) * 7361583859325835640989132708864025000000 * 294463354373033425639565308354561 := rfl
  have hBridge21 : ((q11EdgeS004G009082P06U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = N3.frac (13354893194806790744248189898084058868561) (7361583859325835640989132708864025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G009082P06LogArgument = N3.frac (13354893194806790744248189898084058868561) (7361583859325835640989132708864025000000) := rfl
  have hInt23 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13354893194806790744248189898084058868561 : Int) * 7361583859325835640989132708864025000000 = (13354893194806790744248189898084058868561 : Int) * 7361583859325835640989132708864025000000 := rfl
  have hBridge26 : ((q11EdgeS004G009082P06U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = q11EdgeS004G009082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G009082P06AtanArgument_exact : q11EdgeS004G009082P06U / q11EdgeS004G009082Y = q11EdgeS004G009082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G009082P06U = N3.frac (101047591300271180169) (85799672839270405000) := rfl
  have hBridge2 : q11EdgeS004G009082Y = N3.frac (11214771486250000) (17159934567854081) := rfl
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11214771486250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (101047591300271180169 : Int) * 17159934567854081 * (56073857431250000000 : Int) = (101047591300271180169 : Int) * 85799672839270405000 * (11214771486250000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G009082P06U / q11EdgeS004G009082Y) = N3.frac (101047591300271180169) (56073857431250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G009082P06AtanArgument = N3.frac (101047591300271180169) (56073857431250000000) := rfl
  have hInt10 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101047591300271180169 : Int) * 56073857431250000000 = (101047591300271180169 : Int) * 56073857431250000000 := rfl
  have hBridge13 : (q11EdgeS004G009082P06U / q11EdgeS004G009082Y) = q11EdgeS004G009082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G009082P06LogK : Int := 1
def q11EdgeS004G009082P06LogDown : Rat := ((498665118675 : Rat) / 549755813888)
def q11EdgeS004G009082P06LogUp : Rat := ((997330237351 : Rat) / 1099511627776)
def q11EdgeS004G009082P06LogY : Rat := ((-51090695213 : Rat) / 1048420932563)
theorem q11EdgeS004G009082P06LogK_exact : logRed q11EdgeS004G009082P06LogArgument = q11EdgeS004G009082P06LogK := by
  have hBridge1 : q11EdgeS004G009082P06LogArgument = N3.frac (13354893194806790744248189898084058868561) (7361583859325835640989132708864025000000) := rfl
  have hInt2 : (7361583859325835640989132708864025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1138436343550185243654502157453772050959 : Int) * 13354893194806790744248189898084058868561 + (2065275091302353169270525140690360214479 : Int) * 7361583859325835640989132708864025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G009082P06LogArgument.num = (13354893194806790744248189898084058868561 : Int) ∧ q11EdgeS004G009082P06LogArgument.den = (7361583859325835640989132708864025000000 : Nat) := N3.canonical hInt2 (-1138436343550185243654502157453772050959) (2065275091302353169270525140690360214479) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 13354893194806790744248189898084058868561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13354893194806790744248189898084058868561 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13354893194806790744248189898084058868561 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7361583859325835640989132708864025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7361583859325835640989132708864025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7361583859325835640989132708864025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (14723167718651671281978265417728050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13354893194806790744248189898084058868561 : Int) * 1 * (14723167718651671281978265417728050000000 : Int) = (13354893194806790744248189898084058868561 : Int) * 7361583859325835640989132708864025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G009082P06LogArgument / pow2z (1 : Int)) = N3.frac (13354893194806790744248189898084058868561) (14723167718651671281978265417728050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (14723167718651671281978265417728050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14723167718651671281978265417728049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13354893194806790744248189898084058868561 : Int) * 3 ≤ (4 : Int) * 14723167718651671281978265417728050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18827991290186312895168491976660023394317 rfl
  have hBridge42 : (q11EdgeS004G009082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (14723167718651671281978265417728050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14723167718651671281978265417728049999999 rfl
  have hInt45 : (2 : Int) * 14723167718651671281978265417728050000000 ≤ (13354893194806790744248189898084058868561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10618344147117029668788038858796076605683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G009082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G009082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G009082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13354893194806790744248189898084058868561 : Int) - (Nat.log2 7361583859325835640989132708864025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G009082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G009082P06LogDown_exact : rdn (q11EdgeS004G009082P06LogArgument / pow2z q11EdgeS004G009082P06LogK) = q11EdgeS004G009082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G009082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G009082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G009082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P06LogArgument = N3.frac (13354893194806790744248189898084058868561) (7361583859325835640989132708864025000000) := rfl
  have hInt10 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14723167718651671281978265417728050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13354893194806790744248189898084058868561 : Int) * 1 * (14723167718651671281978265417728050000000 : Int) = (13354893194806790744248189898084058868561 : Int) * 7361583859325835640989132708864025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P06LogArgument / pow2z q11EdgeS004G009082P06LogK) = N3.frac (13354893194806790744248189898084058868561) (14723167718651671281978265417728050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (14723167718651671281978265417728050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (997330237350 : Int) * 14723167718651671281978265417728050000000 ≤ (13354893194806790744248189898084058868561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9910219397375557579950105995846440750336 rfl
  have hInt18 : (13354893194806790744248189898084058868561 : Int) * 1099511627776 < ((997330237350 : Int)+1) * 14723167718651671281978265417728050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4812948321276113702028159421881609249663 rfl
  have hBridge19 : (rdn (q11EdgeS004G009082P06LogArgument / pow2z q11EdgeS004G009082P06LogK)) = N3.frac (997330237350) 1099511627776 := root129_rdn_cert (997330237350 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G009082P06LogDown = N3.frac (498665118675) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997330237350 : Int) * 549755813888 = (498665118675 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G009082P06LogArgument / pow2z q11EdgeS004G009082P06LogK)) = q11EdgeS004G009082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G009082P06LogUp_exact : rup (q11EdgeS004G009082P06LogArgument / pow2z q11EdgeS004G009082P06LogK) = q11EdgeS004G009082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G009082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G009082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G009082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P06LogArgument = N3.frac (13354893194806790744248189898084058868561) (7361583859325835640989132708864025000000) := rfl
  have hInt10 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14723167718651671281978265417728050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13354893194806790744248189898084058868561 : Int) * 1 * (14723167718651671281978265417728050000000 : Int) = (13354893194806790744248189898084058868561 : Int) * 7361583859325835640989132708864025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P06LogArgument / pow2z q11EdgeS004G009082P06LogK) = N3.frac (13354893194806790744248189898084058868561) (14723167718651671281978265417728050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (14723167718651671281978265417728050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((997330237351 : Int)-1) * 14723167718651671281978265417728050000000 < (13354893194806790744248189898084058868561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9910219397375557579950105995846440750335 rfl
  have hInt18 : (13354893194806790744248189898084058868561 : Int) * 1099511627776 ≤ (997330237351 : Int) * 14723167718651671281978265417728050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4812948321276113702028159421881609249664 rfl
  have hBridge19 : (rup (q11EdgeS004G009082P06LogArgument / pow2z q11EdgeS004G009082P06LogK)) = N3.frac (997330237351) 1099511627776 := root129_rup_cert (997330237351 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G009082P06LogUp = N3.frac (997330237351) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997330237351 : Int) * 1099511627776 = (997330237351 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G009082P06LogArgument / pow2z q11EdgeS004G009082P06LogK)) = q11EdgeS004G009082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G009082P06LogY_exact : logCoordinate q11EdgeS004G009082P06LogDown = q11EdgeS004G009082P06LogY := by
  have hBridge1 : q11EdgeS004G009082P06LogDown = N3.frac (498665118675) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((498665118675 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-51090695213 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G009082P06LogDown - (1 : Rat)) = N3.frac (-51090695213) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((498665118675 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1048420932563 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G009082P06LogDown + (1 : Rat)) = N3.frac (1048420932563) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-51090695213 : Int) * 549755813888 * (1048420932563 : Int) = (-51090695213 : Int) * 549755813888 * (1048420932563 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G009082P06LogDown - (1 : Rat)) / (q11EdgeS004G009082P06LogDown + (1 : Rat))) = N3.frac (-51090695213) (1048420932563) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G009082P06LogDown = ((q11EdgeS004G009082P06LogDown - (1 : Rat)) / (q11EdgeS004G009082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G009082P06LogDown = N3.frac (-51090695213) (1048420932563) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G009082P06LogY = N3.frac (-51090695213) (1048420932563) := rfl
  have hInt23 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-51090695213 : Int) * 1048420932563 = (-51090695213 : Int) * 1048420932563 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G009082P06LogDown = q11EdgeS004G009082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G009082P06LogH0 : Rat := ((5564218847866246260570194894735772304431578151175957090434680594102952105274389846043631849322210581235002691520652650175692 : Rat) / 5559811569494368288228001801558372095308160525683494513567484622113041423937442656573813804420938377334830962392779367416785)
def q11EdgeS004G009082P06LogH1 : Rat := ((1688444763517349485469765454823197581423490307127243294956869340049646377097282992298696633027131203 : Rat) / 5058115081573558611586149521957580556306330682477528384674122102841285172008512651920609794668260265)
def q11EdgeS004G009082P06LogH2 : Rat := ((921901951572189368276440079152618372772638762549636715345774162703417834592 : Rat) / 4601689798053470322406112558034806059187526128123655476136811027549693429185)
def q11EdgeS004G009082P06LogH3 : Rat := ((119834229415590417368398130653288721023613235072479 : Rat) / 837290123138984139519417054383052766325044674131973)
def q11EdgeS004G009082P06LogH4 : Rat := ((12114543302435105481276980 : Rat) / 108819458731790788781147931)
def q11EdgeS004G009082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082P06LogP1 : Rat := ((2610259137347661115369 : Rat) / 1099186451836270593748969)
def q11EdgeS004G009082P06LogP2 : Rat := ((6813452764106955975063955004245617128006161 : Rat) / 1208210855900410013736532546007291149098188562961)
def q11EdgeS004G009082P06LogP3 : Rat := ((17784877334396860066650853072691109448466240723695409380363788409 : Rat) / 1328049003767235302281706365955210983892503933080420050833134495685337209)
def q11EdgeS004G009082P06LogP4 : Rat := ((46423138568716718663863078181499744876073167430331262416392482851129282878251253957921 : Rat) / 1459773472315601330905093657130614879164886199849214541031492670372665273306930058274346261087521)
def q11EdgeS004G009082P06LogP5 : Rat := ((121176421633349437390736728201881470580816767490357528728814827233108862098503805892040649357410690652387849 : Rat) / 1604563223519298207280808600738346925052860180572437089052665114606938361886707837395040058995941811640643856390412515849)
def q11EdgeS004G009082P06LogP6 : Rat := ((316301861799543162764454470121038853169873574130971016401843735356745059773620216521537783663112760091960307558040094846522751281 : Rat) / 1763714156407146166111897537958443521223473927022717169999884599916732535751446895891628947410603311001006809221078287130142064519536000039909681)
theorem q11EdgeS004G009082P06LogH6_exact : hsum (q11EdgeS004G009082P06LogY ^ 2) 6 0 = q11EdgeS004G009082P06LogH6 := by
  have hBridge1 : q11EdgeS004G009082P06LogY = N3.frac (-51090695213) (1048420932563) := rfl
  have hInt2 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51090695213 : Int) * (-51090695213 : Int) * (1099186451836270593748969 : Int) = (2610259137347661115369 : Int) * 1048420932563 * 1048420932563 := rfl
  have hBridge6 : (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogY) = N3.frac (2610259137347661115369) (1099186451836270593748969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P06LogY ^ 2) = (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogY) := pow_two q11EdgeS004G009082P06LogY
  have hBridge8 : (q11EdgeS004G009082P06LogY ^ 2) = N3.frac (2610259137347661115369) (1099186451836270593748969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G009082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G009082P06LogH5_exact : hsum (q11EdgeS004G009082P06LogY ^ 2) 5 1 = q11EdgeS004G009082P06LogH5 := by
  have hBridge1 : q11EdgeS004G009082P06LogY = N3.frac (-51090695213) (1048420932563) := rfl
  have hInt2 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51090695213 : Int) * (-51090695213 : Int) * (1099186451836270593748969 : Int) = (2610259137347661115369 : Int) * 1048420932563 * 1048420932563 := rfl
  have hBridge6 : (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogY) = N3.frac (2610259137347661115369) (1099186451836270593748969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P06LogY ^ 2) = (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogY) := pow_two q11EdgeS004G009082P06LogY
  have hBridge8 : (q11EdgeS004G009082P06LogY ^ 2) = N3.frac (2610259137347661115369) (1099186451836270593748969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2610259137347661115369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1099186451836270593748969 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G009082P06LogY ^ 2) * q11EdgeS004G009082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082P06LogY ^ 2) * q11EdgeS004G009082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082P06LogY ^ 2) * q11EdgeS004G009082P06LogH6)) = q11EdgeS004G009082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P06LogY ^ 2) 5 0 q11EdgeS004G009082P06LogH6 q11EdgeS004G009082P06LogH5 q11EdgeS004G009082P06LogH6_exact hBridge32
theorem q11EdgeS004G009082P06LogH4_exact : hsum (q11EdgeS004G009082P06LogY ^ 2) 4 2 = q11EdgeS004G009082P06LogH4 := by
  have hBridge1 : q11EdgeS004G009082P06LogY = N3.frac (-51090695213) (1048420932563) := rfl
  have hInt2 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51090695213 : Int) * (-51090695213 : Int) * (1099186451836270593748969 : Int) = (2610259137347661115369 : Int) * 1048420932563 * 1048420932563 := rfl
  have hBridge6 : (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogY) = N3.frac (2610259137347661115369) (1099186451836270593748969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P06LogY ^ 2) = (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogY) := pow_two q11EdgeS004G009082P06LogY
  have hBridge8 : (q11EdgeS004G009082P06LogY ^ 2) = N3.frac (2610259137347661115369) (1099186451836270593748969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P06LogH4 = N3.frac (12114543302435105481276980) (108819458731790788781147931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12091050970198976531238659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2610259137347661115369 : Int) * (1 : Int) * (12091050970198976531238659 : Int) = (2610259137347661115369 : Int) * 1099186451836270593748969 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G009082P06LogY ^ 2) * q11EdgeS004G009082P06LogH5) = N3.frac (2610259137347661115369) (12091050970198976531238659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12091050970198976531238659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108819458731790788781147931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12091050970198976531238659 + (2610259137347661115369 : Int) * 9) * (108819458731790788781147931 : Int) = (12114543302435105481276980 : Int) * 9 * 12091050970198976531238659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082P06LogY ^ 2) * q11EdgeS004G009082P06LogH5)) = N3.frac (12114543302435105481276980) (108819458731790788781147931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108819458731790788781147931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108819458731790788781147931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12114543302435105481276980 : Int) * 108819458731790788781147931 = (12114543302435105481276980 : Int) * 108819458731790788781147931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082P06LogY ^ 2) * q11EdgeS004G009082P06LogH5)) = q11EdgeS004G009082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P06LogY ^ 2) 4 1 q11EdgeS004G009082P06LogH5 q11EdgeS004G009082P06LogH4 q11EdgeS004G009082P06LogH5_exact hBridge32
theorem q11EdgeS004G009082P06LogH3_exact : hsum (q11EdgeS004G009082P06LogY ^ 2) 3 3 = q11EdgeS004G009082P06LogH3 := by
  have hBridge1 : q11EdgeS004G009082P06LogY = N3.frac (-51090695213) (1048420932563) := rfl
  have hInt2 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51090695213 : Int) * (-51090695213 : Int) * (1099186451836270593748969 : Int) = (2610259137347661115369 : Int) * 1048420932563 * 1048420932563 := rfl
  have hBridge6 : (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogY) = N3.frac (2610259137347661115369) (1099186451836270593748969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P06LogY ^ 2) = (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogY) := pow_two q11EdgeS004G009082P06LogY
  have hBridge8 : (q11EdgeS004G009082P06LogY ^ 2) = N3.frac (2610259137347661115369) (1099186451836270593748969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P06LogH3 = N3.frac (119834229415590417368398130653288721023613235072479) (837290123138984139519417054383052766325044674131973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P06LogH4 = N3.frac (12114543302435105481276980) (108819458731790788781147931) := rfl
  have hInt19 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108819458731790788781147931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119612874734140591359916722054721823760720667733139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2610259137347661115369 : Int) * (12114543302435105481276980 : Int) * (119612874734140591359916722054721823760720667733139 : Int) = (31622097349975144068772656938128180413223905620 : Int) * 1099186451836270593748969 * 108819458731790788781147931 := rfl
  have hBridge23 : ((q11EdgeS004G009082P06LogY ^ 2) * q11EdgeS004G009082P06LogH4) = N3.frac (31622097349975144068772656938128180413223905620) (119612874734140591359916722054721823760720667733139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119612874734140591359916722054721823760720667733139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (837290123138984139519417054383052766325044674131973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 119612874734140591359916722054721823760720667733139 + (31622097349975144068772656938128180413223905620 : Int) * 7) * (837290123138984139519417054383052766325044674131973 : Int) = (119834229415590417368398130653288721023613235072479 : Int) * 7 * 119612874734140591359916722054721823760720667733139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082P06LogY ^ 2) * q11EdgeS004G009082P06LogH4)) = N3.frac (119834229415590417368398130653288721023613235072479) (837290123138984139519417054383052766325044674131973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (837290123138984139519417054383052766325044674131973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (837290123138984139519417054383052766325044674131973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119834229415590417368398130653288721023613235072479 : Int) * 837290123138984139519417054383052766325044674131973 = (119834229415590417368398130653288721023613235072479 : Int) * 837290123138984139519417054383052766325044674131973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082P06LogY ^ 2) * q11EdgeS004G009082P06LogH4)) = q11EdgeS004G009082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P06LogY ^ 2) 3 2 q11EdgeS004G009082P06LogH4 q11EdgeS004G009082P06LogH3 q11EdgeS004G009082P06LogH4_exact hBridge32
theorem q11EdgeS004G009082P06LogH2_exact : hsum (q11EdgeS004G009082P06LogY ^ 2) 2 4 = q11EdgeS004G009082P06LogH2 := by
  have hBridge1 : q11EdgeS004G009082P06LogY = N3.frac (-51090695213) (1048420932563) := rfl
  have hInt2 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51090695213 : Int) * (-51090695213 : Int) * (1099186451836270593748969 : Int) = (2610259137347661115369 : Int) * 1048420932563 * 1048420932563 := rfl
  have hBridge6 : (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogY) = N3.frac (2610259137347661115369) (1099186451836270593748969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P06LogY ^ 2) = (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogY) := pow_two q11EdgeS004G009082P06LogY
  have hBridge8 : (q11EdgeS004G009082P06LogY ^ 2) = N3.frac (2610259137347661115369) (1099186451836270593748969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P06LogH2 = N3.frac (921901951572189368276440079152618372772638762549636715345774162703417834592) (4601689798053470322406112558034806059187526128123655476136811027549693429185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P06LogH3 = N3.frac (119834229415590417368398130653288721023613235072479) (837290123138984139519417054383052766325044674131973) := rfl
  have hInt19 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (837290123138984139519417054383052766325044674131973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (920337959610694064481222511606961211837505225624731095227362205509938685837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2610259137347661115369 : Int) * (119834229415590417368398130653288721023613235072479 : Int) * (920337959610694064481222511606961211837505225624731095227362205509938685837 : Int) = (312798392299060759043513509131432187026707384981124023682391438695829751 : Int) * 1099186451836270593748969 * 837290123138984139519417054383052766325044674131973 := rfl
  have hBridge23 : ((q11EdgeS004G009082P06LogY ^ 2) * q11EdgeS004G009082P06LogH3) = N3.frac (312798392299060759043513509131432187026707384981124023682391438695829751) (920337959610694064481222511606961211837505225624731095227362205509938685837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (920337959610694064481222511606961211837505225624731095227362205509938685837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4601689798053470322406112558034806059187526128123655476136811027549693429185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 920337959610694064481222511606961211837505225624731095227362205509938685837 + (312798392299060759043513509131432187026707384981124023682391438695829751 : Int) * 5) * (4601689798053470322406112558034806059187526128123655476136811027549693429185 : Int) = (921901951572189368276440079152618372772638762549636715345774162703417834592 : Int) * 5 * 920337959610694064481222511606961211837505225624731095227362205509938685837 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082P06LogY ^ 2) * q11EdgeS004G009082P06LogH3)) = N3.frac (921901951572189368276440079152618372772638762549636715345774162703417834592) (4601689798053470322406112558034806059187526128123655476136811027549693429185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4601689798053470322406112558034806059187526128123655476136811027549693429185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4601689798053470322406112558034806059187526128123655476136811027549693429185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (921901951572189368276440079152618372772638762549636715345774162703417834592 : Int) * 4601689798053470322406112558034806059187526128123655476136811027549693429185 = (921901951572189368276440079152618372772638762549636715345774162703417834592 : Int) * 4601689798053470322406112558034806059187526128123655476136811027549693429185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082P06LogY ^ 2) * q11EdgeS004G009082P06LogH3)) = q11EdgeS004G009082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P06LogY ^ 2) 2 3 q11EdgeS004G009082P06LogH3 q11EdgeS004G009082P06LogH2 q11EdgeS004G009082P06LogH3_exact hBridge32
theorem q11EdgeS004G009082P06LogH1_exact : hsum (q11EdgeS004G009082P06LogY ^ 2) 1 5 = q11EdgeS004G009082P06LogH1 := by
  have hBridge1 : q11EdgeS004G009082P06LogY = N3.frac (-51090695213) (1048420932563) := rfl
  have hInt2 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51090695213 : Int) * (-51090695213 : Int) * (1099186451836270593748969 : Int) = (2610259137347661115369 : Int) * 1048420932563 * 1048420932563 := rfl
  have hBridge6 : (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogY) = N3.frac (2610259137347661115369) (1099186451836270593748969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P06LogY ^ 2) = (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogY) := pow_two q11EdgeS004G009082P06LogY
  have hBridge8 : (q11EdgeS004G009082P06LogY ^ 2) = N3.frac (2610259137347661115369) (1099186451836270593748969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P06LogH1 = N3.frac (1688444763517349485469765454823197581423490307127243294956869340049646377097282992298696633027131203) (5058115081573558611586149521957580556306330682477528384674122102841285172008512651920609794668260265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P06LogH2 = N3.frac (921901951572189368276440079152618372772638762549636715345774162703417834592) (4601689798053470322406112558034806059187526128123655476136811027549693429185) := rfl
  have hInt19 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4601689798053470322406112558034806059187526128123655476136811027549693429185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5058115081573558611586149521957580556306330682477528384674122102841285172008512651920609794668260265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2610259137347661115369 : Int) * (921901951572189368276440079152618372772638762549636715345774162703417834592 : Int) * (5058115081573558611586149521957580556306330682477528384674122102841285172008512651920609794668260265 : Int) = (2406402992829948274382280837337395988046746301400500065495305769217986427778774991826701471044448 : Int) * 1099186451836270593748969 * 4601689798053470322406112558034806059187526128123655476136811027549693429185 := rfl
  have hBridge23 : ((q11EdgeS004G009082P06LogY ^ 2) * q11EdgeS004G009082P06LogH2) = N3.frac (2406402992829948274382280837337395988046746301400500065495305769217986427778774991826701471044448) (5058115081573558611586149521957580556306330682477528384674122102841285172008512651920609794668260265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5058115081573558611586149521957580556306330682477528384674122102841285172008512651920609794668260265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5058115081573558611586149521957580556306330682477528384674122102841285172008512651920609794668260265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5058115081573558611586149521957580556306330682477528384674122102841285172008512651920609794668260265 + (2406402992829948274382280837337395988046746301400500065495305769217986427778774991826701471044448 : Int) * 3) * (5058115081573558611586149521957580556306330682477528384674122102841285172008512651920609794668260265 : Int) = (1688444763517349485469765454823197581423490307127243294956869340049646377097282992298696633027131203 : Int) * 3 * 5058115081573558611586149521957580556306330682477528384674122102841285172008512651920609794668260265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082P06LogY ^ 2) * q11EdgeS004G009082P06LogH2)) = N3.frac (1688444763517349485469765454823197581423490307127243294956869340049646377097282992298696633027131203) (5058115081573558611586149521957580556306330682477528384674122102841285172008512651920609794668260265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5058115081573558611586149521957580556306330682477528384674122102841285172008512651920609794668260265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5058115081573558611586149521957580556306330682477528384674122102841285172008512651920609794668260265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1688444763517349485469765454823197581423490307127243294956869340049646377097282992298696633027131203 : Int) * 5058115081573558611586149521957580556306330682477528384674122102841285172008512651920609794668260265 = (1688444763517349485469765454823197581423490307127243294956869340049646377097282992298696633027131203 : Int) * 5058115081573558611586149521957580556306330682477528384674122102841285172008512651920609794668260265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082P06LogY ^ 2) * q11EdgeS004G009082P06LogH2)) = q11EdgeS004G009082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P06LogY ^ 2) 1 4 q11EdgeS004G009082P06LogH2 q11EdgeS004G009082P06LogH1 q11EdgeS004G009082P06LogH2_exact hBridge32
theorem q11EdgeS004G009082P06LogH0_exact : hsum (q11EdgeS004G009082P06LogY ^ 2) 0 6 = q11EdgeS004G009082P06LogH0 := by
  have hBridge1 : q11EdgeS004G009082P06LogY = N3.frac (-51090695213) (1048420932563) := rfl
  have hInt2 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51090695213 : Int) * (-51090695213 : Int) * (1099186451836270593748969 : Int) = (2610259137347661115369 : Int) * 1048420932563 * 1048420932563 := rfl
  have hBridge6 : (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogY) = N3.frac (2610259137347661115369) (1099186451836270593748969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P06LogY ^ 2) = (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogY) := pow_two q11EdgeS004G009082P06LogY
  have hBridge8 : (q11EdgeS004G009082P06LogY ^ 2) = N3.frac (2610259137347661115369) (1099186451836270593748969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P06LogH0 = N3.frac (5564218847866246260570194894735772304431578151175957090434680594102952105274389846043631849322210581235002691520652650175692) (5559811569494368288228001801558372095308160525683494513567484622113041423937442656573813804420938377334830962392779367416785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P06LogH1 = N3.frac (1688444763517349485469765454823197581423490307127243294956869340049646377097282992298696633027131203) (5058115081573558611586149521957580556306330682477528384674122102841285172008512651920609794668260265) := rfl
  have hInt19 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5058115081573558611586149521957580556306330682477528384674122102841285172008512651920609794668260265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5559811569494368288228001801558372095308160525683494513567484622113041423937442656573813804420938377334830962392779367416785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2610259137347661115369 : Int) * (1688444763517349485469765454823197581423490307127243294956869340049646377097282992298696633027131203 : Int) * (5559811569494368288228001801558372095308160525683494513567484622113041423937442656573813804420938377334830962392779367416785 : Int) = (4407278371877972342193093177400209123417625492462576867195971989910681336947189469818044901272203900171729127873282758907 : Int) * 1099186451836270593748969 * 5058115081573558611586149521957580556306330682477528384674122102841285172008512651920609794668260265 := rfl
  have hBridge23 : ((q11EdgeS004G009082P06LogY ^ 2) * q11EdgeS004G009082P06LogH1) = N3.frac (4407278371877972342193093177400209123417625492462576867195971989910681336947189469818044901272203900171729127873282758907) (5559811569494368288228001801558372095308160525683494513567484622113041423937442656573813804420938377334830962392779367416785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5559811569494368288228001801558372095308160525683494513567484622113041423937442656573813804420938377334830962392779367416785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5559811569494368288228001801558372095308160525683494513567484622113041423937442656573813804420938377334830962392779367416785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5559811569494368288228001801558372095308160525683494513567484622113041423937442656573813804420938377334830962392779367416785 + (4407278371877972342193093177400209123417625492462576867195971989910681336947189469818044901272203900171729127873282758907 : Int) * 1) * (5559811569494368288228001801558372095308160525683494513567484622113041423937442656573813804420938377334830962392779367416785 : Int) = (5564218847866246260570194894735772304431578151175957090434680594102952105274389846043631849322210581235002691520652650175692 : Int) * 1 * 5559811569494368288228001801558372095308160525683494513567484622113041423937442656573813804420938377334830962392779367416785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082P06LogY ^ 2) * q11EdgeS004G009082P06LogH1)) = N3.frac (5564218847866246260570194894735772304431578151175957090434680594102952105274389846043631849322210581235002691520652650175692) (5559811569494368288228001801558372095308160525683494513567484622113041423937442656573813804420938377334830962392779367416785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5559811569494368288228001801558372095308160525683494513567484622113041423937442656573813804420938377334830962392779367416785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5559811569494368288228001801558372095308160525683494513567484622113041423937442656573813804420938377334830962392779367416785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5564218847866246260570194894735772304431578151175957090434680594102952105274389846043631849322210581235002691520652650175692 : Int) * 5559811569494368288228001801558372095308160525683494513567484622113041423937442656573813804420938377334830962392779367416785 = (5564218847866246260570194894735772304431578151175957090434680594102952105274389846043631849322210581235002691520652650175692 : Int) * 5559811569494368288228001801558372095308160525683494513567484622113041423937442656573813804420938377334830962392779367416785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082P06LogY ^ 2) * q11EdgeS004G009082P06LogH1)) = q11EdgeS004G009082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P06LogY ^ 2) 0 5 q11EdgeS004G009082P06LogH1 q11EdgeS004G009082P06LogH0 q11EdgeS004G009082P06LogH1_exact hBridge32
theorem q11EdgeS004G009082P06LogP0_exact : (q11EdgeS004G009082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G009082P06LogP0 := by
  have hBridge1 : q11EdgeS004G009082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G009082P06LogP1_exact : (q11EdgeS004G009082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G009082P06LogP1 := by
  have hBridge1 : q11EdgeS004G009082P06LogP1 = N3.frac (2610259137347661115369) (1099186451836270593748969) := rfl
  have hBridge2 : q11EdgeS004G009082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082P06LogY = N3.frac (-51090695213) (1048420932563) := rfl
  have hInt4 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51090695213 : Int) * (-51090695213 : Int) * (1099186451836270593748969 : Int) = (2610259137347661115369 : Int) * 1048420932563 * 1048420932563 := rfl
  have hBridge8 : (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogY) = N3.frac (2610259137347661115369) (1099186451836270593748969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P06LogY ^ 2) = (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogY) := pow_two q11EdgeS004G009082P06LogY
  have hBridge10 : (q11EdgeS004G009082P06LogY ^ 2) = N3.frac (2610259137347661115369) (1099186451836270593748969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2610259137347661115369 : Int) * (1099186451836270593748969 : Int) = (2610259137347661115369 : Int) * 1 * 1099186451836270593748969 := rfl
  have hBridge15 : (q11EdgeS004G009082P06LogP0 * (q11EdgeS004G009082P06LogY ^ 2)) = N3.frac (2610259137347661115369) (1099186451836270593748969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2610259137347661115369 : Int) * 1099186451836270593748969 = (2610259137347661115369 : Int) * 1099186451836270593748969 := rfl
  have hBridge19 : (q11EdgeS004G009082P06LogP0 * (q11EdgeS004G009082P06LogY ^ 2)) = q11EdgeS004G009082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P06LogY ^ 2) 0 q11EdgeS004G009082P06LogP0 q11EdgeS004G009082P06LogP1 q11EdgeS004G009082P06LogP0_exact hBridge19
theorem q11EdgeS004G009082P06LogP2_exact : (q11EdgeS004G009082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G009082P06LogP2 := by
  have hBridge1 : q11EdgeS004G009082P06LogP2 = N3.frac (6813452764106955975063955004245617128006161) (1208210855900410013736532546007291149098188562961) := rfl
  have hBridge2 : q11EdgeS004G009082P06LogP1 = N3.frac (2610259137347661115369) (1099186451836270593748969) := rfl
  have hBridge3 : q11EdgeS004G009082P06LogY = N3.frac (-51090695213) (1048420932563) := rfl
  have hInt4 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51090695213 : Int) * (-51090695213 : Int) * (1099186451836270593748969 : Int) = (2610259137347661115369 : Int) * 1048420932563 * 1048420932563 := rfl
  have hBridge8 : (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogY) = N3.frac (2610259137347661115369) (1099186451836270593748969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P06LogY ^ 2) = (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogY) := pow_two q11EdgeS004G009082P06LogY
  have hBridge10 : (q11EdgeS004G009082P06LogY ^ 2) = N3.frac (2610259137347661115369) (1099186451836270593748969) := hBridge9.trans hBridge8
  have hInt11 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1208210855900410013736532546007291149098188562961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2610259137347661115369 : Int) * (2610259137347661115369 : Int) * (1208210855900410013736532546007291149098188562961 : Int) = (6813452764106955975063955004245617128006161 : Int) * 1099186451836270593748969 * 1099186451836270593748969 := rfl
  have hBridge15 : (q11EdgeS004G009082P06LogP1 * (q11EdgeS004G009082P06LogY ^ 2)) = N3.frac (6813452764106955975063955004245617128006161) (1208210855900410013736532546007291149098188562961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1208210855900410013736532546007291149098188562961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1208210855900410013736532546007291149098188562961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6813452764106955975063955004245617128006161 : Int) * 1208210855900410013736532546007291149098188562961 = (6813452764106955975063955004245617128006161 : Int) * 1208210855900410013736532546007291149098188562961 := rfl
  have hBridge19 : (q11EdgeS004G009082P06LogP1 * (q11EdgeS004G009082P06LogY ^ 2)) = q11EdgeS004G009082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P06LogY ^ 2) 1 q11EdgeS004G009082P06LogP1 q11EdgeS004G009082P06LogP2 q11EdgeS004G009082P06LogP1_exact hBridge19
theorem q11EdgeS004G009082P06LogP3_exact : (q11EdgeS004G009082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G009082P06LogP3 := by
  have hBridge1 : q11EdgeS004G009082P06LogP3 = N3.frac (17784877334396860066650853072691109448466240723695409380363788409) (1328049003767235302281706365955210983892503933080420050833134495685337209) := rfl
  have hBridge2 : q11EdgeS004G009082P06LogP2 = N3.frac (6813452764106955975063955004245617128006161) (1208210855900410013736532546007291149098188562961) := rfl
  have hBridge3 : q11EdgeS004G009082P06LogY = N3.frac (-51090695213) (1048420932563) := rfl
  have hInt4 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51090695213 : Int) * (-51090695213 : Int) * (1099186451836270593748969 : Int) = (2610259137347661115369 : Int) * 1048420932563 * 1048420932563 := rfl
  have hBridge8 : (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogY) = N3.frac (2610259137347661115369) (1099186451836270593748969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P06LogY ^ 2) = (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogY) := pow_two q11EdgeS004G009082P06LogY
  have hBridge10 : (q11EdgeS004G009082P06LogY ^ 2) = N3.frac (2610259137347661115369) (1099186451836270593748969) := hBridge9.trans hBridge8
  have hInt11 : (1208210855900410013736532546007291149098188562961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1328049003767235302281706365955210983892503933080420050833134495685337209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6813452764106955975063955004245617128006161 : Int) * (2610259137347661115369 : Int) * (1328049003767235302281706365955210983892503933080420050833134495685337209 : Int) = (17784877334396860066650853072691109448466240723695409380363788409 : Int) * 1208210855900410013736532546007291149098188562961 * 1099186451836270593748969 := rfl
  have hBridge15 : (q11EdgeS004G009082P06LogP2 * (q11EdgeS004G009082P06LogY ^ 2)) = N3.frac (17784877334396860066650853072691109448466240723695409380363788409) (1328049003767235302281706365955210983892503933080420050833134495685337209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1328049003767235302281706365955210983892503933080420050833134495685337209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1328049003767235302281706365955210983892503933080420050833134495685337209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17784877334396860066650853072691109448466240723695409380363788409 : Int) * 1328049003767235302281706365955210983892503933080420050833134495685337209 = (17784877334396860066650853072691109448466240723695409380363788409 : Int) * 1328049003767235302281706365955210983892503933080420050833134495685337209 := rfl
  have hBridge19 : (q11EdgeS004G009082P06LogP2 * (q11EdgeS004G009082P06LogY ^ 2)) = q11EdgeS004G009082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P06LogY ^ 2) 2 q11EdgeS004G009082P06LogP2 q11EdgeS004G009082P06LogP3 q11EdgeS004G009082P06LogP2_exact hBridge19
theorem q11EdgeS004G009082P06LogP4_exact : (q11EdgeS004G009082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G009082P06LogP4 := by
  have hBridge1 : q11EdgeS004G009082P06LogP4 = N3.frac (46423138568716718663863078181499744876073167430331262416392482851129282878251253957921) (1459773472315601330905093657130614879164886199849214541031492670372665273306930058274346261087521) := rfl
  have hBridge2 : q11EdgeS004G009082P06LogP3 = N3.frac (17784877334396860066650853072691109448466240723695409380363788409) (1328049003767235302281706365955210983892503933080420050833134495685337209) := rfl
  have hBridge3 : q11EdgeS004G009082P06LogY = N3.frac (-51090695213) (1048420932563) := rfl
  have hInt4 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51090695213 : Int) * (-51090695213 : Int) * (1099186451836270593748969 : Int) = (2610259137347661115369 : Int) * 1048420932563 * 1048420932563 := rfl
  have hBridge8 : (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogY) = N3.frac (2610259137347661115369) (1099186451836270593748969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P06LogY ^ 2) = (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogY) := pow_two q11EdgeS004G009082P06LogY
  have hBridge10 : (q11EdgeS004G009082P06LogY ^ 2) = N3.frac (2610259137347661115369) (1099186451836270593748969) := hBridge9.trans hBridge8
  have hInt11 : (1328049003767235302281706365955210983892503933080420050833134495685337209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1459773472315601330905093657130614879164886199849214541031492670372665273306930058274346261087521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17784877334396860066650853072691109448466240723695409380363788409 : Int) * (2610259137347661115369 : Int) * (1459773472315601330905093657130614879164886199849214541031492670372665273306930058274346261087521 : Int) = (46423138568716718663863078181499744876073167430331262416392482851129282878251253957921 : Int) * 1328049003767235302281706365955210983892503933080420050833134495685337209 * 1099186451836270593748969 := rfl
  have hBridge15 : (q11EdgeS004G009082P06LogP3 * (q11EdgeS004G009082P06LogY ^ 2)) = N3.frac (46423138568716718663863078181499744876073167430331262416392482851129282878251253957921) (1459773472315601330905093657130614879164886199849214541031492670372665273306930058274346261087521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1459773472315601330905093657130614879164886199849214541031492670372665273306930058274346261087521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1459773472315601330905093657130614879164886199849214541031492670372665273306930058274346261087521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46423138568716718663863078181499744876073167430331262416392482851129282878251253957921 : Int) * 1459773472315601330905093657130614879164886199849214541031492670372665273306930058274346261087521 = (46423138568716718663863078181499744876073167430331262416392482851129282878251253957921 : Int) * 1459773472315601330905093657130614879164886199849214541031492670372665273306930058274346261087521 := rfl
  have hBridge19 : (q11EdgeS004G009082P06LogP3 * (q11EdgeS004G009082P06LogY ^ 2)) = q11EdgeS004G009082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P06LogY ^ 2) 3 q11EdgeS004G009082P06LogP3 q11EdgeS004G009082P06LogP4 q11EdgeS004G009082P06LogP3_exact hBridge19
theorem q11EdgeS004G009082P06LogP5_exact : (q11EdgeS004G009082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G009082P06LogP5 := by
  have hBridge1 : q11EdgeS004G009082P06LogP5 = N3.frac (121176421633349437390736728201881470580816767490357528728814827233108862098503805892040649357410690652387849) (1604563223519298207280808600738346925052860180572437089052665114606938361886707837395040058995941811640643856390412515849) := rfl
  have hBridge2 : q11EdgeS004G009082P06LogP4 = N3.frac (46423138568716718663863078181499744876073167430331262416392482851129282878251253957921) (1459773472315601330905093657130614879164886199849214541031492670372665273306930058274346261087521) := rfl
  have hBridge3 : q11EdgeS004G009082P06LogY = N3.frac (-51090695213) (1048420932563) := rfl
  have hInt4 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51090695213 : Int) * (-51090695213 : Int) * (1099186451836270593748969 : Int) = (2610259137347661115369 : Int) * 1048420932563 * 1048420932563 := rfl
  have hBridge8 : (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogY) = N3.frac (2610259137347661115369) (1099186451836270593748969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P06LogY ^ 2) = (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogY) := pow_two q11EdgeS004G009082P06LogY
  have hBridge10 : (q11EdgeS004G009082P06LogY ^ 2) = N3.frac (2610259137347661115369) (1099186451836270593748969) := hBridge9.trans hBridge8
  have hInt11 : (1459773472315601330905093657130614879164886199849214541031492670372665273306930058274346261087521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1604563223519298207280808600738346925052860180572437089052665114606938361886707837395040058995941811640643856390412515849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46423138568716718663863078181499744876073167430331262416392482851129282878251253957921 : Int) * (2610259137347661115369 : Int) * (1604563223519298207280808600738346925052860180572437089052665114606938361886707837395040058995941811640643856390412515849 : Int) = (121176421633349437390736728201881470580816767490357528728814827233108862098503805892040649357410690652387849 : Int) * 1459773472315601330905093657130614879164886199849214541031492670372665273306930058274346261087521 * 1099186451836270593748969 := rfl
  have hBridge15 : (q11EdgeS004G009082P06LogP4 * (q11EdgeS004G009082P06LogY ^ 2)) = N3.frac (121176421633349437390736728201881470580816767490357528728814827233108862098503805892040649357410690652387849) (1604563223519298207280808600738346925052860180572437089052665114606938361886707837395040058995941811640643856390412515849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1604563223519298207280808600738346925052860180572437089052665114606938361886707837395040058995941811640643856390412515849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1604563223519298207280808600738346925052860180572437089052665114606938361886707837395040058995941811640643856390412515849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121176421633349437390736728201881470580816767490357528728814827233108862098503805892040649357410690652387849 : Int) * 1604563223519298207280808600738346925052860180572437089052665114606938361886707837395040058995941811640643856390412515849 = (121176421633349437390736728201881470580816767490357528728814827233108862098503805892040649357410690652387849 : Int) * 1604563223519298207280808600738346925052860180572437089052665114606938361886707837395040058995941811640643856390412515849 := rfl
  have hBridge19 : (q11EdgeS004G009082P06LogP4 * (q11EdgeS004G009082P06LogY ^ 2)) = q11EdgeS004G009082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P06LogY ^ 2) 4 q11EdgeS004G009082P06LogP4 q11EdgeS004G009082P06LogP5 q11EdgeS004G009082P06LogP4_exact hBridge19
theorem q11EdgeS004G009082P06LogP6_exact : (q11EdgeS004G009082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G009082P06LogP6 := by
  have hBridge1 : q11EdgeS004G009082P06LogP6 = N3.frac (316301861799543162764454470121038853169873574130971016401843735356745059773620216521537783663112760091960307558040094846522751281) (1763714156407146166111897537958443521223473927022717169999884599916732535751446895891628947410603311001006809221078287130142064519536000039909681) := rfl
  have hBridge2 : q11EdgeS004G009082P06LogP5 = N3.frac (121176421633349437390736728201881470580816767490357528728814827233108862098503805892040649357410690652387849) (1604563223519298207280808600738346925052860180572437089052665114606938361886707837395040058995941811640643856390412515849) := rfl
  have hBridge3 : q11EdgeS004G009082P06LogY = N3.frac (-51090695213) (1048420932563) := rfl
  have hInt4 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51090695213 : Int) * (-51090695213 : Int) * (1099186451836270593748969 : Int) = (2610259137347661115369 : Int) * 1048420932563 * 1048420932563 := rfl
  have hBridge8 : (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogY) = N3.frac (2610259137347661115369) (1099186451836270593748969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P06LogY ^ 2) = (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogY) := pow_two q11EdgeS004G009082P06LogY
  have hBridge10 : (q11EdgeS004G009082P06LogY ^ 2) = N3.frac (2610259137347661115369) (1099186451836270593748969) := hBridge9.trans hBridge8
  have hInt11 : (1604563223519298207280808600738346925052860180572437089052665114606938361886707837395040058995941811640643856390412515849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1763714156407146166111897537958443521223473927022717169999884599916732535751446895891628947410603311001006809221078287130142064519536000039909681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121176421633349437390736728201881470580816767490357528728814827233108862098503805892040649357410690652387849 : Int) * (2610259137347661115369 : Int) * (1763714156407146166111897537958443521223473927022717169999884599916732535751446895891628947410603311001006809221078287130142064519536000039909681 : Int) = (316301861799543162764454470121038853169873574130971016401843735356745059773620216521537783663112760091960307558040094846522751281 : Int) * 1604563223519298207280808600738346925052860180572437089052665114606938361886707837395040058995941811640643856390412515849 * 1099186451836270593748969 := rfl
  have hBridge15 : (q11EdgeS004G009082P06LogP5 * (q11EdgeS004G009082P06LogY ^ 2)) = N3.frac (316301861799543162764454470121038853169873574130971016401843735356745059773620216521537783663112760091960307558040094846522751281) (1763714156407146166111897537958443521223473927022717169999884599916732535751446895891628947410603311001006809221078287130142064519536000039909681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1763714156407146166111897537958443521223473927022717169999884599916732535751446895891628947410603311001006809221078287130142064519536000039909681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1763714156407146166111897537958443521223473927022717169999884599916732535751446895891628947410603311001006809221078287130142064519536000039909681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (316301861799543162764454470121038853169873574130971016401843735356745059773620216521537783663112760091960307558040094846522751281 : Int) * 1763714156407146166111897537958443521223473927022717169999884599916732535751446895891628947410603311001006809221078287130142064519536000039909681 = (316301861799543162764454470121038853169873574130971016401843735356745059773620216521537783663112760091960307558040094846522751281 : Int) * 1763714156407146166111897537958443521223473927022717169999884599916732535751446895891628947410603311001006809221078287130142064519536000039909681 := rfl
  have hBridge19 : (q11EdgeS004G009082P06LogP5 * (q11EdgeS004G009082P06LogY ^ 2)) = q11EdgeS004G009082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P06LogY ^ 2) 5 q11EdgeS004G009082P06LogP5 q11EdgeS004G009082P06LogP6 q11EdgeS004G009082P06LogP5_exact hBridge19
def q11EdgeS004G009082P06LogPositive : QI := ⟨((327438818559 : Rat) / 549755813888), ((1279057885 : Rat) / 2147483648)⟩
theorem q11EdgeS004G009082P06LogPositive_exact : logPos q11EdgeS004G009082P06LogArgument q11EdgeS004G009082P06LogK = q11EdgeS004G009082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G009082P06LogArgument q11EdgeS004G009082P06LogK q11EdgeS004G009082P06LogDown q11EdgeS004G009082P06LogUp q11EdgeS004G009082P06LogY q11EdgeS004G009082P06LogH0 q11EdgeS004G009082P06LogP6 q11EdgeS004G009082P06LogPositive
    q11EdgeS004G009082P06LogDown_exact q11EdgeS004G009082P06LogUp_exact q11EdgeS004G009082P06LogY_exact q11EdgeS004G009082P06LogH0_exact q11EdgeS004G009082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P06LogDown = N3.frac (498665118675) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G009082P06LogUp = N3.frac (997330237351) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G009082P06LogY = N3.frac (-51090695213) (1048420932563) := rfl
  have hBridge7 : q11EdgeS004G009082P06LogH0 = N3.frac (5564218847866246260570194894735772304431578151175957090434680594102952105274389846043631849322210581235002691520652650175692) (5559811569494368288228001801558372095308160525683494513567484622113041423937442656573813804420938377334830962392779367416785) := rfl
  have hBridge8 : q11EdgeS004G009082P06LogP6 = N3.frac (316301861799543162764454470121038853169873574130971016401843735356745059773620216521537783663112760091960307558040094846522751281) (1763714156407146166111897537958443521223473927022717169999884599916732535751446895891628947410603311001006809221078287130142064519536000039909681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (498665118675 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 498665118674 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G009082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1048420932563 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048420932562 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-51090695213 : Int) * 1 < (0 : Int) * 1048420932563 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51090695212 rfl
  have hBridge16 : q11EdgeS004G009082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G009082P06LogY) = N3.frac (51090695213) (1048420932563) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-51090695213) (1048420932563))
  have hInt18 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5559811569494368288228001801558372095308160525683494513567484622113041423937442656573813804420938377334830962392779367416785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5829022830563842283120575623559872538843137975201193630891116283549916541288743061378454011276523105768939460093804526284610945999269955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-51090695213 : Int) * (5564218847866246260570194894735772304431578151175957090434680594102952105274389846043631849322210581235002691520652650175692 : Int) * (5829022830563842283120575623559872538843137975201193630891116283549916541288743061378454011276523105768939460093804526284610945999269955 : Int) = (-284279809254764403089192806958953960973880408534320861240964543918319691154110541358757188713300601437281099639716324044966990873362396 : Int) * 1048420932563 * 5559811569494368288228001801558372095308160525683494513567484622113041423937442656573813804420938377334830962392779367416785 := rfl
  have hBridge22 : (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogH0) = N3.frac (-284279809254764403089192806958953960973880408534320861240964543918319691154110541358757188713300601437281099639716324044966990873362396) (5829022830563842283120575623559872538843137975201193630891116283549916541288743061378454011276523105768939460093804526284610945999269955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5829022830563842283120575623559872538843137975201193630891116283549916541288743061378454011276523105768939460093804526284610945999269955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5829022830563842283120575623559872538843137975201193630891116283549916541288743061378454011276523105768939460093804526284610945999269955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-284279809254764403089192806958953960973880408534320861240964543918319691154110541358757188713300601437281099639716324044966990873362396 : Int) * (5829022830563842283120575623559872538843137975201193630891116283549916541288743061378454011276523105768939460093804526284610945999269955 : Int) = (-568559618509528806178385613917907921947760817068641722481929087836639382308221082717514377426601202874562199279432648089933981746724792 : Int) * 1 * 5829022830563842283120575623559872538843137975201193630891116283549916541288743061378454011276523105768939460093804526284610945999269955 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogH0)) = N3.frac (-568559618509528806178385613917907921947760817068641722481929087836639382308221082717514377426601202874562199279432648089933981746724792) (5829022830563842283120575623559872538843137975201193630891116283549916541288743061378454011276523105768939460093804526284610945999269955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1763714156407146166111897537958443521223473927022717169999884599916732535751446895891628947410603311001006809221078287130142064519536000039909681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1849114840634945024992485724555895047661080017295672941457471218847082877280375692567273194429390807394131075955475925429414224230246047693892912972311842403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51090695213 : Int) * (316301861799543162764454470121038853169873574130971016401843735356745059773620216521537783663112760091960307558040094846522751281 : Int) * (1849114840634945024992485724555895047661080017295672941457471218847082877280375692567273194429390807394131075955475925429414224230246047693892912972311842403 : Int) = (16160082016504907431436793843169411266233069689668401542723422214364893672637497259916953955195624696709533925141566793437305898567776317853 : Int) * 1048420932563 * 1763714156407146166111897537958443521223473927022717169999884599916732535751446895891628947410603311001006809221078287130142064519536000039909681 := rfl
  have hBridge32 : ((-q11EdgeS004G009082P06LogY) * q11EdgeS004G009082P06LogP6) = N3.frac (16160082016504907431436793843169411266233069689668401542723422214364893672637497259916953955195624696709533925141566793437305898567776317853) (1849114840634945024992485724555895047661080017295672941457471218847082877280375692567273194429390807394131075955475925429414224230246047693892912972311842403) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1048420932563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-51090695213 : Int) * (-51090695213 : Int) * (1099186451836270593748969 : Int) = (2610259137347661115369 : Int) * 1048420932563 * 1048420932563 := rfl
  have hBridge37 : (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogY) = N3.frac (2610259137347661115369) (1099186451836270593748969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G009082P06LogY ^ 2) = (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogY) := pow_two q11EdgeS004G009082P06LogY
  have hBridge39 : (q11EdgeS004G009082P06LogY ^ 2) = N3.frac (2610259137347661115369) (1099186451836270593748969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1099186451836270593748969 - (2610259137347661115369 : Int) * 1) * (1099186451836270593748969 : Int) = (1096576192698922932633600 : Int) * 1 * 1099186451836270593748969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G009082P06LogY ^ 2)) = N3.frac (1096576192698922932633600) (1099186451836270593748969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1849114840634945024992485724555895047661080017295672941457471218847082877280375692567273194429390807394131075955475925429414224230246047693892912972311842403 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1099186451836270593748969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1844723712177430624773112675694305283573267369021293064339511579894366745439677620018141948094247448543161304018117879370851796775337079002869922710893363200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1096576192698922932633600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (16160082016504907431436793843169411266233069689668401542723422214364893672637497259916953955195624696709533925141566793437305898567776317853 : Int) * 1099186451836270593748969 * (1844723712177430624773112675694305283573267369021293064339511579894366745439677620018141948094247448543161304018117879370851796775337079002869922710893363200 : Int) = (16160082016504907431436793843169411266233069689668401542723422214364893672637497259916953955195624696709533925141566793437305898567776317853 : Int) * 1849114840634945024992485724555895047661080017295672941457471218847082877280375692567273194429390807394131075955475925429414224230246047693892912972311842403 * (1096576192698922932633600 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G009082P06LogY) * q11EdgeS004G009082P06LogP6) / ((1 : Rat) - (q11EdgeS004G009082P06LogY ^ 2))) = N3.frac (16160082016504907431436793843169411266233069689668401542723422214364893672637497259916953955195624696709533925141566793437305898567776317853) (1844723712177430624773112675694305283573267369021293064339511579894366745439677620018141948094247448543161304018117879370851796775337079002869922710893363200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1844723712177430624773112675694305283573267369021293064339511579894366745439677620018141948094247448543161304018117879370851796775337079002869922710893363200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (922361856088715312386556337847152641786633684510646532169755789947183372719838810009070974047123724271580652009058939685425898387668539501434961355446681600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (16160082016504907431436793843169411266233069689668401542723422214364893672637497259916953955195624696709533925141566793437305898567776317853 : Int) * (922361856088715312386556337847152641786633684510646532169755789947183372719838810009070974047123724271580652009058939685425898387668539501434961355446681600 : Int) = (16160082016504907431436793843169411266233069689668401542723422214364893672637497259916953955195624696709533925141566793437305898567776317853 : Int) * 1 * 1844723712177430624773112675694305283573267369021293064339511579894366745439677620018141948094247448543161304018117879370851796775337079002869922710893363200 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G009082P06LogY) * q11EdgeS004G009082P06LogP6) / ((1 : Rat) - (q11EdgeS004G009082P06LogY ^ 2)))) = N3.frac (16160082016504907431436793843169411266233069689668401542723422214364893672637497259916953955195624696709533925141566793437305898567776317853) (922361856088715312386556337847152641786633684510646532169755789947183372719838810009070974047123724271580652009058939685425898387668539501434961355446681600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G009082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G009082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G009082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G009082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((997330237351 : Int) * 549755813888 - (498665118675 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G009082P06LogUp - q11EdgeS004G009082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (997330237350 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (498665118675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (997330237350 : Int) = (1 : Int) * 1099511627776 * (498665118675 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G009082P06LogUp - q11EdgeS004G009082P06LogDown) / q11EdgeS004G009082P06LogDown) = N3.frac (1) (997330237350) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5829022830563842283120575623559872538843137975201193630891116283549916541288743061378454011276523105768939460093804526284610945999269955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (922361856088715312386556337847152641786633684510646532169755789947183372719838810009070974047123724271580652009058939685425898387668539501434961355446681600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (213065588756493237161294514042692260252712381121959348931213587477799359098282765112095395004885580306735130614092615067333382527551432624831476073108183449600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-568559618509528806178385613917907921947760817068641722481929087836639382308221082717514377426601202874562199279432648089933981746724792 : Int) * 922361856088715312386556337847152641786633684510646532169755789947183372719838810009070974047123724271580652009058939685425898387668539501434961355446681600 - (16160082016504907431436793843169411266233069689668401542723422214364893672637497259916953955195624696709533925141566793437305898567776317853 : Int) * 5829022830563842283120575623559872538843137975201193630891116283549916541288743061378454011276523105768939460093804526284610945999269955) * (213065588756493237161294514042692260252712381121959348931213587477799359098282765112095395004885580306735130614092615067333382527551432624831476073108183449600 : Int) = (-20782298059584376064282975367899486980461314998803413936438650299508327115117233163067586618306589073608987223465830267935931454308941448083982831038161831083 : Int) * 5829022830563842283120575623559872538843137975201193630891116283549916541288743061378454011276523105768939460093804526284610945999269955 * 922361856088715312386556337847152641786633684510646532169755789947183372719838810009070974047123724271580652009058939685425898387668539501434961355446681600 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082P06LogY) * q11EdgeS004G009082P06LogP6) / ((1 : Rat) - (q11EdgeS004G009082P06LogY ^ 2))))) = N3.frac (-20782298059584376064282975367899486980461314998803413936438650299508327115117233163067586618306589073608987223465830267935931454308941448083982831038161831083) (213065588756493237161294514042692260252712381121959348931213587477799359098282765112095395004885580306735130614092615067333382527551432624831476073108183449600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G009082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (213065588756493237161294514042692260252712381121959348931213587477799359098282765112095395004885580306735130614092615067333382527551432624831476073108183449600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4063903594140877478814974099019856648496863958777605990051528691822039777722983648530872249696456533560469257623531628939311647940663006302480241262592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-20782298059584376064282975367899486980461314998803413936438650299508327115117233163067586618306589073608987223465830267935931454308941448083982831038161831083 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 213065588756493237161294514042692260252712381121959348931213587477799359098282765112095395004885580306735130614092615067333382527551432624831476073108183449600) * (4063903594140877478814974099019856648496863958777605990051528691822039777722983648530872249696456533560469257623531628939311647940663006302480241262592000000000000000000000 : Int) = (2420492440439676189146221239860764927357336588704759020055969602374951777252879468260115763556795612028112336352549335586237169820733519540042138152449392493578072025319489 : Int) * 213065588756493237161294514042692260252712381121959348931213587477799359098282765112095395004885580306735130614092615067333382527551432624831476073108183449600 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082P06LogY) * q11EdgeS004G009082P06LogP6) / ((1 : Rat) - (q11EdgeS004G009082P06LogY ^ 2))))) + ((q11EdgeS004G009082P06LogK : Rat) * L2.lo)) = N3.frac (2420492440439676189146221239860764927357336588704759020055969602374951777252879468260115763556795612028112336352549335586237169820733519540042138152449392493578072025319489) (4063903594140877478814974099019856648496863958777605990051528691822039777722983648530872249696456533560469257623531628939311647940663006302480241262592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5829022830563842283120575623559872538843137975201193630891116283549916541288743061378454011276523105768939460093804526284610945999269955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (922361856088715312386556337847152641786633684510646532169755789947183372719838810009070974047123724271580652009058939685425898387668539501434961355446681600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (213065588756493237161294514042692260252712381121959348931213587477799359098282765112095395004885580306735130614092615067333382527551432624831476073108183449600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-568559618509528806178385613917907921947760817068641722481929087836639382308221082717514377426601202874562199279432648089933981746724792 : Int) * 922361856088715312386556337847152641786633684510646532169755789947183372719838810009070974047123724271580652009058939685425898387668539501434961355446681600 + (16160082016504907431436793843169411266233069689668401542723422214364893672637497259916953955195624696709533925141566793437305898567776317853 : Int) * 5829022830563842283120575623559872538843137975201193630891116283549916541288743061378454011276523105768939460093804526284610945999269955) * (213065588756493237161294514042692260252712381121959348931213587477799359098282765112095395004885580306735130614092615067333382527551432624831476073108183449600 : Int) = (-20782298059584368598325083742632253656662559454535408936760453672706814376896170126486709859782854991976259923087220388131258038905082880048657692725502982997 : Int) * 5829022830563842283120575623559872538843137975201193630891116283549916541288743061378454011276523105768939460093804526284610945999269955 * 922361856088715312386556337847152641786633684510646532169755789947183372719838810009070974047123724271580652009058939685425898387668539501434961355446681600 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082P06LogY) * q11EdgeS004G009082P06LogP6) / ((1 : Rat) - (q11EdgeS004G009082P06LogY ^ 2))))) = N3.frac (-20782298059584368598325083742632253656662559454535408936760453672706814376896170126486709859782854991976259923087220388131258038905082880048657692725502982997) (213065588756493237161294514042692260252712381121959348931213587477799359098282765112095395004885580306735130614092615067333382527551432624831476073108183449600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (213065588756493237161294514042692260252712381121959348931213587477799359098282765112095395004885580306735130614092615067333382527551432624831476073108183449600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (997330237350 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (213065588756493237161294514042692260252712381121959348931213587477799359098282765112095395004885580306735130614092615067333382527551432624831476073108183449600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-20782298059584368598325083742632253656662559454535408936760453672706814376896170126486709859782854991976259923087220388131258038905082880048657692725502982997 : Int) * 997330237350 + (1 : Int) * 213065588756493237161294514042692260252712381121959348931213587477799359098282765112095395004885580306735130614092615067333382527551432624831476073108183449600) * (213065588756493237161294514042692260252712381121959348931213587477799359098282765112095395004885580306735130614092615067333382527551432624831476073108183449600 : Int) = (-20782298059370732652299193166878825644904612065502792255992412835033505877484714516217998733241480010365826370431297666734293451960151241425506874621179640661 : Int) * 213065588756493237161294514042692260252712381121959348931213587477799359098282765112095395004885580306735130614092615067333382527551432624831476073108183449600 * 997330237350 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082P06LogY) * q11EdgeS004G009082P06LogP6) / ((1 : Rat) - (q11EdgeS004G009082P06LogY ^ 2))))) + ((q11EdgeS004G009082P06LogUp - q11EdgeS004G009082P06LogDown) / q11EdgeS004G009082P06LogDown)) = N3.frac (-20782298059370732652299193166878825644904612065502792255992412835033505877484714516217998733241480010365826370431297666734293451960151241425506874621179640661) (213065588756493237161294514042692260252712381121959348931213587477799359098282765112095395004885580306735130614092615067333382527551432624831476073108183449600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G009082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (213065588756493237161294514042692260252712381121959348931213587477799359098282765112095395004885580306735130614092615067333382527551432624831476073108183449600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4063903594140877478814974099019856648496863958777605990051528691822039777722983648530872249696456533560469257623531628939311647940663006302480241262592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-20782298059370732652299193166878825644904612065502792255992412835033505877484714516217998733241480010365826370431297666734293451960151241425506874621179640661 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 213065588756493237161294514042692260252712381121959348931213587477799359098282765112095395004885580306735130614092615067333382527551432624831476073108183449600) * (4063903594140877478814974099019856648496863958777605990051528691822039777722983648530872249696456533560469257623531628939311647940663006302480241262592000000000000000000000 : Int) = (2420492440443751113847851790050301109240538139137790368107020739261487051502218233105532542963598587269873663105010162107316674462512137813315784296258398670466184590800831 : Int) * 213065588756493237161294514042692260252712381121959348931213587477799359098282765112095395004885580306735130614092615067333382527551432624831476073108183449600 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082P06LogY) * q11EdgeS004G009082P06LogP6) / ((1 : Rat) - (q11EdgeS004G009082P06LogY ^ 2))))) + ((q11EdgeS004G009082P06LogUp - q11EdgeS004G009082P06LogDown) / q11EdgeS004G009082P06LogDown)) + ((q11EdgeS004G009082P06LogK : Rat) * L2.hi)) = N3.frac (2420492440443751113847851790050301109240538139137790368107020739261487051502218233105532542963598587269873663105010162107316674462512137813315784296258398670466184590800831) (4063903594140877478814974099019856648496863958777605990051528691822039777722983648530872249696456533560469257623531628939311647940663006302480241262592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4063903594140877478814974099019856648496863958777605990051528691822039777722983648530872249696456533560469257623531628939311647940663006302480241262592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (654877637118 : Int) * 4063903594140877478814974099019856648496863958777605990051528691822039777722983648530872249696456533560469257623531628939311647940663006302480241262592000000000000000000000 ≤ (2420492440439676189146221239860764927357336588704759020055969602374951777252879468260115763556795612028112336352549335586237169820733519540042138152449392493578072025319489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1005583321018838436239899144446590905318639201809643369059684306584207618960998809797135372090784611799937423656953187593973946114631750702290857986485599098800436846526464 rfl
  have hInt115 : (2420492440439676189146221239860764927357336588704759020055969602374951777252879468260115763556795612028112336352549335586237169820733519540042138152449392493578072025319489 : Int) * 1099511627776 < ((654877637118 : Int)+1) * 4063903594140877478814974099019856648496863958777605990051528691822039777722983648530872249696456533560469257623531628939311647940663006302480241262592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3058320273122039042575074954573265743178224756967962620991844385237832158761984838733736877605671921760531833966578441345337701826031255600189383276106400901199563153473535 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082P06LogY) * q11EdgeS004G009082P06LogP6) / ((1 : Rat) - (q11EdgeS004G009082P06LogY ^ 2))))) + ((q11EdgeS004G009082P06LogK : Rat) * L2.lo))) = N3.frac (654877637118) 1099511627776 := root129_rdn_cert (654877637118 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4063903594140877478814974099019856648496863958777605990051528691822039777722983648530872249696456533560469257623531628939311647940663006302480241262592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((654877637120 : Int)-1) * 4063903594140877478814974099019856648496863958777605990051528691822039777722983648530872249696456533560469257623531628939311647940663006302480241262592000000000000000000000 < (2420492440443751113847851790050301109240538139137790368107020739261487051502218233105532542963598587269873663105010162107316674462512137813315784296258398670466184590800831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1422106818632398317692317710273672083731030416678878044937951621495209668079503299983718118583151589123087347899898884048418651653213812261876383122980836195510168223481855 rfl
  have hInt119 : (2420492440443751113847851790050301109240538139137790368107020739261487051502218233105532542963598587269873663105010162107316674462512137813315784296258398670466184590800831 : Int) * 1099511627776 ≤ (654877637120 : Int) * 4063903594140877478814974099019856648496863958777605990051528691822039777722983648530872249696456533560469257623531628939311647940663006302480241262592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2641796775508479161122656388746184564765833542098727945113577070326830109643480348547154131113304944437381909723632744890892996287449194040603858139611163804489831776518144 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082P06LogY) * q11EdgeS004G009082P06LogP6) / ((1 : Rat) - (q11EdgeS004G009082P06LogY ^ 2))))) + ((q11EdgeS004G009082P06LogUp - q11EdgeS004G009082P06LogDown) / q11EdgeS004G009082P06LogDown)) + ((q11EdgeS004G009082P06LogK : Rat) * L2.hi))) = N3.frac (654877637120) 1099511627776 := root129_rup_cert (654877637120 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G009082P06LogPositive.lo = N3.frac (327438818559) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G009082P06LogPositive.hi = N3.frac (1279057885) (2147483648) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (654877637118 : Int) * 549755813888 = (327438818559 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082P06LogY) * q11EdgeS004G009082P06LogP6) / ((1 : Rat) - (q11EdgeS004G009082P06LogY ^ 2))))) + ((q11EdgeS004G009082P06LogK : Rat) * L2.lo))) = q11EdgeS004G009082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (654877637120 : Int) * 2147483648 = (1279057885 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G009082P06LogY * q11EdgeS004G009082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082P06LogY) * q11EdgeS004G009082P06LogP6) / ((1 : Rat) - (q11EdgeS004G009082P06LogY ^ 2))))) + ((q11EdgeS004G009082P06LogUp - q11EdgeS004G009082P06LogDown) / q11EdgeS004G009082P06LogDown)) + ((q11EdgeS004G009082P06LogK : Rat) * L2.hi))) = q11EdgeS004G009082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G009082P06LogValue : QI := ⟨((327438818559 : Rat) / 549755813888), ((1279057885 : Rat) / 2147483648)⟩
theorem q11EdgeS004G009082P06LogValue_exact : logI q11EdgeS004G009082P06LogArgument = q11EdgeS004G009082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G009082P06LogArgument q11EdgeS004G009082P06LogK q11EdgeS004G009082P06LogPositive q11EdgeS004G009082P06LogValue q11EdgeS004G009082P06LogK_exact q11EdgeS004G009082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P06LogArgument = N3.frac (13354893194806790744248189898084058868561) (7361583859325835640989132708864025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7361583859325835640989132708864025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7361583859325835640989132708864024999999 rfl
  have hInt7 : (0 : Int) * 7361583859325835640989132708864025000000 < (13354893194806790744248189898084058868561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13354893194806790744248189898084058868560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G009082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082P06LogPositive.lo = N3.frac (327438818559) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G009082P06LogPositive.hi = N3.frac (1279057885) (2147483648) := rfl
  have hBridge11 : q11EdgeS004G009082P06LogValue.lo = N3.frac (327438818559) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G009082P06LogValue.hi = N3.frac (1279057885) (2147483648) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (327438818559 : Int) * 549755813888 = (327438818559 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G009082P06LogPositive.lo = q11EdgeS004G009082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1279057885 : Int) * 2147483648 = (1279057885 : Int) * 2147483648 := rfl
  have hBridge20 : q11EdgeS004G009082P06LogPositive.hi = q11EdgeS004G009082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G009082P06AtanMagnitude : Rat := ((101047591300271180169 : Rat) / 56073857431250000000)
def q11EdgeS004G009082P06AtanReduced : Rat := ((56073857431250000000 : Rat) / 101047591300271180169)
def q11EdgeS004G009082P06AtanRatio : Rat := ((11100123562228819831 : Rat) / 258169040031792360338)
def q11EdgeS004G009082P06AtanDown : Rat := ((2954632681 : Rat) / 68719476736)
def q11EdgeS004G009082P06AtanUp : Rat := ((47274122897 : Rat) / 1099511627776)
def q11EdgeS004G009082P06AtanIndex : Nat := 2
theorem q11EdgeS004G009082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G009082P06AtanArgument = q11EdgeS004G009082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G009082P06AtanArgument = N3.frac (101047591300271180169) (56073857431250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt5 : (0 : Int) * 56073857431250000000 ≤ (101047591300271180169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101047591300271180169 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G009082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G009082P06AtanMagnitude = N3.frac (101047591300271180169) (56073857431250000000) := rfl
  have hInt8 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (101047591300271180169 : Int) * 56073857431250000000 = (101047591300271180169 : Int) * 56073857431250000000 := rfl
  have hBridge11 : q11EdgeS004G009082P06AtanArgument = q11EdgeS004G009082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G009082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G009082P06AtanMagnitude = q11EdgeS004G009082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G009082P06AtanMagnitude = N3.frac (101047591300271180169) (56073857431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt5 : (1 : Int) * 56073857431250000000 < (101047591300271180169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44973733869021180168 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G009082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101047591300271180169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (101047591300271180169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 56073857431250000000 * (101047591300271180169 : Int) = (56073857431250000000 : Int) * 1 * (101047591300271180169 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G009082P06AtanMagnitude) = N3.frac (56073857431250000000) (101047591300271180169) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G009082P06AtanReduced = N3.frac (56073857431250000000) (101047591300271180169) := rfl
  have hInt14 : (101047591300271180169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (101047591300271180169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (56073857431250000000 : Int) * 101047591300271180169 = (56073857431250000000 : Int) * 101047591300271180169 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G009082P06AtanMagnitude) = q11EdgeS004G009082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G009082P06AtanIndex_exact : atIdx q11EdgeS004G009082P06AtanReduced = q11EdgeS004G009082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G009082P06AtanReduced = N3.frac (56073857431250000000) (101047591300271180169) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (101047591300271180169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101047591300271180168 rfl
  have hInt12 : (1 : Int) * 101047591300271180169 ≤ (56073857431250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 347543268149728819831 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G009082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (101047591300271180169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101047591300271180168 rfl
  have hInt24 : (3 : Int) * 101047591300271180169 ≤ (56073857431250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145448085549186459493 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G009082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (101047591300271180169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101047591300271180168 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (56073857431250000000 : Int) * 8 < (5 : Int) * 101047591300271180169 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56647097051355900844 rfl
  have hBridge37 : q11EdgeS004G009082P06AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G009082P06AtanIndex]
theorem q11EdgeS004G009082P06AtanRatio_exact : (q11EdgeS004G009082P06AtanReduced - (q11EdgeS004G009082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G009082P06AtanReduced * ((q11EdgeS004G009082P06AtanIndex : Rat) / 4)) = q11EdgeS004G009082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G009082P06AtanReduced = N3.frac (56073857431250000000) (101047591300271180169) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G009082P06AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G009082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G009082P06AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G009082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (101047591300271180169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (202095182600542360338 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((56073857431250000000 : Int) * 2 - (1 : Int) * 101047591300271180169) * (202095182600542360338 : Int) = (11100123562228819831 : Int) * 101047591300271180169 * 2 := rfl
  have hBridge16 : (q11EdgeS004G009082P06AtanReduced - ((q11EdgeS004G009082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (11100123562228819831) (202095182600542360338) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (101047591300271180169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (101047591300271180169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56073857431250000000 : Int) * (1 : Int) * (101047591300271180169 : Int) = (28036928715625000000 : Int) * 101047591300271180169 * 2 := rfl
  have hBridge22 : (q11EdgeS004G009082P06AtanReduced * ((q11EdgeS004G009082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (28036928715625000000) (101047591300271180169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (101047591300271180169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101047591300271180169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 101047591300271180169 + (28036928715625000000 : Int) * 1) * (101047591300271180169 : Int) = (129084520015896180169 : Int) * 1 * 101047591300271180169 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G009082P06AtanReduced * ((q11EdgeS004G009082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (129084520015896180169) (101047591300271180169) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (202095182600542360338 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (101047591300271180169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (258169040031792360338 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129084520015896180169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11100123562228819831 : Int) * 101047591300271180169 * (258169040031792360338 : Int) = (11100123562228819831 : Int) * 202095182600542360338 * (129084520015896180169 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G009082P06AtanReduced - ((q11EdgeS004G009082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082P06AtanReduced * ((q11EdgeS004G009082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11100123562228819831) (258169040031792360338) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G009082P06AtanRatio = N3.frac (11100123562228819831) (258169040031792360338) := rfl
  have hInt35 : (258169040031792360338 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (258169040031792360338 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11100123562228819831 : Int) * 258169040031792360338 = (11100123562228819831 : Int) * 258169040031792360338 := rfl
  have hBridge38 : ((q11EdgeS004G009082P06AtanReduced - ((q11EdgeS004G009082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082P06AtanReduced * ((q11EdgeS004G009082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G009082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G009082P06AtanDown_exact : rdn q11EdgeS004G009082P06AtanRatio = q11EdgeS004G009082P06AtanDown := by
  have hBridge1 : q11EdgeS004G009082P06AtanRatio = N3.frac (11100123562228819831) (258169040031792360338) := rfl
  have hInt2 : 0 < (258169040031792360338 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (47274122896 : Int) * 258169040031792360338 ≤ (11100123562228819831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15645533189711127008 rfl
  have hInt4 : (11100123562228819831 : Int) * 1099511627776 < ((47274122896 : Int)+1) * 258169040031792360338 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 242523506842081233329 rfl
  have hBridge5 : (rdn q11EdgeS004G009082P06AtanRatio) = N3.frac (47274122896) 1099511627776 := root129_rdn_cert (47274122896 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082P06AtanDown = N3.frac (2954632681) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47274122896 : Int) * 68719476736 = (2954632681 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G009082P06AtanRatio) = q11EdgeS004G009082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G009082P06AtanUp_exact : rup q11EdgeS004G009082P06AtanRatio = q11EdgeS004G009082P06AtanUp := by
  have hBridge1 : q11EdgeS004G009082P06AtanRatio = N3.frac (11100123562228819831) (258169040031792360338) := rfl
  have hInt2 : 0 < (258169040031792360338 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((47274122897 : Int)-1) * 258169040031792360338 < (11100123562228819831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15645533189711127007 rfl
  have hInt4 : (11100123562228819831 : Int) * 1099511627776 ≤ (47274122897 : Int) * 258169040031792360338 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 242523506842081233330 rfl
  have hBridge5 : (rup q11EdgeS004G009082P06AtanRatio) = N3.frac (47274122897) 1099511627776 := root129_rup_cert (47274122897 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082P06AtanUp = N3.frac (47274122897) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47274122897 : Int) * 1099511627776 = (47274122897 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G009082P06AtanRatio) = q11EdgeS004G009082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G009082P06AtanH0 : Rat := ((105619364971808886271543972547519810622313394054559479247398872350084369931376181821651902812518842714767495209 : Rat) / (45 * 2 ^ 360))
def q11EdgeS004G009082P06AtanH1 : Rat := ((7451585207484341770891331522004652574075627115149771323448901637135812152262919429678951 : Rat) / (45 * 2 ^ 288))
def q11EdgeS004G009082P06AtanH2 : Rat := ((946560892973463786872059611180677588601986349490513778837222320649 : Rat) / (45 * 2 ^ 216))
def q11EdgeS004G009082P06AtanH3 : Rat := ((200418564265514261260410856148048993419110845 : Rat) / (63 * 2 ^ 144))
def q11EdgeS004G009082P06AtanH4 : Rat := ((4715223874822672556437 : Rat) / (9 * 2 ^ 72))
def q11EdgeS004G009082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082P06AtanP1 : Rat := ((8729854279633247761 : Rat) / (1 * 2 ^ 72))
def q11EdgeS004G009082P06AtanP2 : Rat := ((76210355743630931193467041364811513121 : Rat) / (1 * 2 ^ 144))
def q11EdgeS004G009082P06AtanP3 : Rat := ((665305300240908748815710605092677849619387769629895372081 : Rat) / (1 * 2 ^ 216))
def q11EdgeS004G009082P06AtanP4 : Rat := ((5808018322570780063456355634086853059367224287829580367592530027633555160641 : Rat) / (1 * 2 ^ 288))
def q11EdgeS004G009082P06AtanP5 : Rat := ((50703153609482841215947280001186047564466438960842084651854942507520306363428583166784908574801 : Rat) / (1 * 2 ^ 360))
def q11EdgeS004G009082P06AtanP6 : Rat := ((442631142528645734864959002924682274960546012478837461772872511916934743025838905536139807368119134347061434270561 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS004G009082P06AtanH6_exact : hsum (-q11EdgeS004G009082P06AtanDown ^ 2) 6 0 = q11EdgeS004G009082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G009082P06AtanDown = N3.frac (2954632681) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2954632681 : Int) * (2954632681 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (8729854279633247761 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanDown) = N3.frac (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P06AtanDown ^ 2) = (q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanDown) := pow_two q11EdgeS004G009082P06AtanDown
  have hBridge8 : (q11EdgeS004G009082P06AtanDown ^ 2) = N3.frac (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P06AtanDown ^ 2)) = N3.frac (-8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G009082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G009082P06AtanH5_exact : hsum (-q11EdgeS004G009082P06AtanDown ^ 2) 5 1 = q11EdgeS004G009082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G009082P06AtanDown = N3.frac (2954632681) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2954632681 : Int) * (2954632681 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (8729854279633247761 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanDown) = N3.frac (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P06AtanDown ^ 2) = (q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanDown) := pow_two q11EdgeS004G009082P06AtanDown
  have hBridge8 : (q11EdgeS004G009082P06AtanDown ^ 2) = N3.frac (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P06AtanDown ^ 2)) = N3.frac (-8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8729854279633247761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P06AtanDown ^ 2)) * q11EdgeS004G009082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082P06AtanDown ^ 2)) * q11EdgeS004G009082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082P06AtanDown ^ 2)) * q11EdgeS004G009082P06AtanH6)) = q11EdgeS004G009082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P06AtanDown ^ 2) 5 0 q11EdgeS004G009082P06AtanH6 q11EdgeS004G009082P06AtanH5 q11EdgeS004G009082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c7059e0ec1924ebd : q11EdgeS004G009082P06AtanH4 = N3.frac (4715223874822672556437) (((9 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS004G009082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P06AtanH4_exact : hsum (-q11EdgeS004G009082P06AtanDown ^ 2) 4 2 = q11EdgeS004G009082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G009082P06AtanDown = N3.frac (2954632681) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2954632681 : Int) * (2954632681 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (8729854279633247761 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanDown) = N3.frac (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P06AtanDown ^ 2) = (q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanDown) := pow_two q11EdgeS004G009082P06AtanDown
  have hBridge8 : (q11EdgeS004G009082P06AtanDown ^ 2) = N3.frac (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P06AtanDown ^ 2)) = N3.frac (-8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P06AtanH4 = N3.frac (4715223874822672556437) (((9 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_c7059e0ec1924ebd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-8729854279633247761 : Int) * (1 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (-793623116330295251 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P06AtanDown ^ 2)) * q11EdgeS004G009082P06AtanH5) = N3.frac (-793623116330295251) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 72 : Nat) : Int) + (-793623116330295251 : Int) * 9) * (((9 * 2 ^ 72 : Nat) : Int) : Int) = (4715223874822672556437 : Int) * 9 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082P06AtanDown ^ 2)) * q11EdgeS004G009082P06AtanH5)) = N3.frac (4715223874822672556437) (((9 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (4715223874822672556437 : Int) * ((9 * 2 ^ 72 : Nat) : Int) = (4715223874822672556437 : Int) * ((9 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082P06AtanDown ^ 2)) * q11EdgeS004G009082P06AtanH5)) = q11EdgeS004G009082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P06AtanDown ^ 2) 4 1 q11EdgeS004G009082P06AtanH5 q11EdgeS004G009082P06AtanH4 q11EdgeS004G009082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3480d051536140da : q11EdgeS004G009082P06AtanH3 = N3.frac (200418564265514261260410856148048993419110845) (((63 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS004G009082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P06AtanH3_exact : hsum (-q11EdgeS004G009082P06AtanDown ^ 2) 3 3 = q11EdgeS004G009082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G009082P06AtanDown = N3.frac (2954632681) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2954632681 : Int) * (2954632681 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (8729854279633247761 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanDown) = N3.frac (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P06AtanDown ^ 2) = (q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanDown) := pow_two q11EdgeS004G009082P06AtanDown
  have hBridge8 : (q11EdgeS004G009082P06AtanDown ^ 2) = N3.frac (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P06AtanDown ^ 2)) = N3.frac (-8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P06AtanH3 = N3.frac (200418564265514261260410856148048993419110845) (((63 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_3480d051536140da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P06AtanH4 = N3.frac (4715223874822672556437) (((9 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_c7059e0ec1924ebd
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-8729854279633247761 : Int) * (4715223874822672556437 : Int) * (((9 * 2 ^ 144 : Nat) : Int) : Int) = (-41163217323049573344372615112322876387557 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((9 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P06AtanDown ^ 2)) * q11EdgeS004G009082P06AtanH4) = N3.frac (-41163217323049573344372615112322876387557) (((9 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 144 : Nat) : Int) + (-41163217323049573344372615112322876387557 : Int) * 7) * (((63 * 2 ^ 144 : Nat) : Int) : Int) = (200418564265514261260410856148048993419110845 : Int) * 7 * ((9 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082P06AtanDown ^ 2)) * q11EdgeS004G009082P06AtanH4)) = N3.frac (200418564265514261260410856148048993419110845) (((63 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (200418564265514261260410856148048993419110845 : Int) * ((63 * 2 ^ 144 : Nat) : Int) = (200418564265514261260410856148048993419110845 : Int) * ((63 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082P06AtanDown ^ 2)) * q11EdgeS004G009082P06AtanH4)) = q11EdgeS004G009082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P06AtanDown ^ 2) 3 2 q11EdgeS004G009082P06AtanH4 q11EdgeS004G009082P06AtanH3 q11EdgeS004G009082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9ca6dfc9c93c5c9e : q11EdgeS004G009082P06AtanH2 = N3.frac (946560892973463786872059611180677588601986349490513778837222320649) (((45 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS004G009082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P06AtanH2_exact : hsum (-q11EdgeS004G009082P06AtanDown ^ 2) 2 4 = q11EdgeS004G009082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G009082P06AtanDown = N3.frac (2954632681) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2954632681 : Int) * (2954632681 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (8729854279633247761 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanDown) = N3.frac (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P06AtanDown ^ 2) = (q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanDown) := pow_two q11EdgeS004G009082P06AtanDown
  have hBridge8 : (q11EdgeS004G009082P06AtanDown ^ 2) = N3.frac (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P06AtanDown ^ 2)) = N3.frac (-8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P06AtanH2 = N3.frac (946560892973463786872059611180677588601986349490513778837222320649) (((45 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_9ca6dfc9c93c5c9e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P06AtanH3 = N3.frac (200418564265514261260410856148048993419110845) (((63 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_3480d051536140da
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-8729854279633247761 : Int) * (200418564265514261260410856148048993419110845 : Int) * (((9 * 2 ^ 216 : Nat) : Int) : Int) = (-249946408710178681840527594471260453613901822885644490315295435 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((63 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P06AtanDown ^ 2)) * q11EdgeS004G009082P06AtanH3) = N3.frac (-249946408710178681840527594471260453613901822885644490315295435) (((9 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 216 : Nat) : Int) + (-249946408710178681840527594471260453613901822885644490315295435 : Int) * 5) * (((45 * 2 ^ 216 : Nat) : Int) : Int) = (946560892973463786872059611180677588601986349490513778837222320649 : Int) * 5 * ((9 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082P06AtanDown ^ 2)) * q11EdgeS004G009082P06AtanH3)) = N3.frac (946560892973463786872059611180677588601986349490513778837222320649) (((45 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (946560892973463786872059611180677588601986349490513778837222320649 : Int) * ((45 * 2 ^ 216 : Nat) : Int) = (946560892973463786872059611180677588601986349490513778837222320649 : Int) * ((45 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082P06AtanDown ^ 2)) * q11EdgeS004G009082P06AtanH3)) = q11EdgeS004G009082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P06AtanDown ^ 2) 2 3 q11EdgeS004G009082P06AtanH3 q11EdgeS004G009082P06AtanH2 q11EdgeS004G009082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_69de9c4331f78869 : q11EdgeS004G009082P06AtanH1 = N3.frac (7451585207484341770891331522004652574075627115149771323448901637135812152262919429678951) (((45 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS004G009082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P06AtanH1_exact : hsum (-q11EdgeS004G009082P06AtanDown ^ 2) 1 5 = q11EdgeS004G009082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G009082P06AtanDown = N3.frac (2954632681) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2954632681 : Int) * (2954632681 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (8729854279633247761 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanDown) = N3.frac (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P06AtanDown ^ 2) = (q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanDown) := pow_two q11EdgeS004G009082P06AtanDown
  have hBridge8 : (q11EdgeS004G009082P06AtanDown ^ 2) = N3.frac (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P06AtanDown ^ 2)) = N3.frac (-8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P06AtanH1 = N3.frac (7451585207484341770891331522004652574075627115149771323448901637135812152262919429678951) (((45 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_69de9c4331f78869
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P06AtanH2 = N3.frac (946560892973463786872059611180677588601986349490513778837222320649) (((45 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_9ca6dfc9c93c5c9e
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-8729854279633247761 : Int) * (946560892973463786872059611180677588601986349490513778837222320649 : Int) * (((45 * 2 ^ 288 : Nat) : Int) : Int) = (-8263338662457861439402200197660027431215146810444438158058016261580302925081203316889 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((45 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P06AtanDown ^ 2)) * q11EdgeS004G009082P06AtanH2) = N3.frac (-8263338662457861439402200197660027431215146810444438158058016261580302925081203316889) (((45 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 288 : Nat) : Int) + (-8263338662457861439402200197660027431215146810444438158058016261580302925081203316889 : Int) * 3) * (((45 * 2 ^ 288 : Nat) : Int) : Int) = (7451585207484341770891331522004652574075627115149771323448901637135812152262919429678951 : Int) * 3 * ((45 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082P06AtanDown ^ 2)) * q11EdgeS004G009082P06AtanH2)) = N3.frac (7451585207484341770891331522004652574075627115149771323448901637135812152262919429678951) (((45 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (7451585207484341770891331522004652574075627115149771323448901637135812152262919429678951 : Int) * ((45 * 2 ^ 288 : Nat) : Int) = (7451585207484341770891331522004652574075627115149771323448901637135812152262919429678951 : Int) * ((45 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082P06AtanDown ^ 2)) * q11EdgeS004G009082P06AtanH2)) = q11EdgeS004G009082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P06AtanDown ^ 2) 1 4 q11EdgeS004G009082P06AtanH2 q11EdgeS004G009082P06AtanH1 q11EdgeS004G009082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_af382016ebbbb938 : q11EdgeS004G009082P06AtanH0 = N3.frac (105619364971808886271543972547519810622313394054559479247398872350084369931376181821651902812518842714767495209) (((45 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS004G009082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P06AtanH0_exact : hsum (-q11EdgeS004G009082P06AtanDown ^ 2) 0 6 = q11EdgeS004G009082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G009082P06AtanDown = N3.frac (2954632681) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2954632681 : Int) * (2954632681 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (8729854279633247761 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanDown) = N3.frac (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P06AtanDown ^ 2) = (q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanDown) := pow_two q11EdgeS004G009082P06AtanDown
  have hBridge8 : (q11EdgeS004G009082P06AtanDown ^ 2) = N3.frac (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P06AtanDown ^ 2)) = N3.frac (-8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P06AtanH0 = N3.frac (105619364971808886271543972547519810622313394054559479247398872350084369931376181821651902812518842714767495209) (((45 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_af382016ebbbb938
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P06AtanH1 = N3.frac (7451585207484341770891331522004652574075627115149771323448901637135812152262919429678951) (((45 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_69de9c4331f78869
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-8729854279633247761 : Int) * (7451585207484341770891331522004652574075627115149771323448901637135812152262919429678951 : Int) * (((45 * 2 ^ 360 : Nat) : Int) : Int) = (-65051253013608983482654308000355609592320646314914934429221368865036198781198134214552114795748921669578711 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((45 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P06AtanDown ^ 2)) * q11EdgeS004G009082P06AtanH1) = N3.frac (-65051253013608983482654308000355609592320646314914934429221368865036198781198134214552114795748921669578711) (((45 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 360 : Nat) : Int) + (-65051253013608983482654308000355609592320646314914934429221368865036198781198134214552114795748921669578711 : Int) * 1) * (((45 * 2 ^ 360 : Nat) : Int) : Int) = (105619364971808886271543972547519810622313394054559479247398872350084369931376181821651902812518842714767495209 : Int) * 1 * ((45 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082P06AtanDown ^ 2)) * q11EdgeS004G009082P06AtanH1)) = N3.frac (105619364971808886271543972547519810622313394054559479247398872350084369931376181821651902812518842714767495209) (((45 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (105619364971808886271543972547519810622313394054559479247398872350084369931376181821651902812518842714767495209 : Int) * ((45 * 2 ^ 360 : Nat) : Int) = (105619364971808886271543972547519810622313394054559479247398872350084369931376181821651902812518842714767495209 : Int) * ((45 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082P06AtanDown ^ 2)) * q11EdgeS004G009082P06AtanH1)) = q11EdgeS004G009082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P06AtanDown ^ 2) 0 5 q11EdgeS004G009082P06AtanH1 q11EdgeS004G009082P06AtanH0 q11EdgeS004G009082P06AtanH1_exact hBridge33
theorem q11EdgeS004G009082P06AtanP0_exact : (q11EdgeS004G009082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G009082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G009082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_85e64ec06b897060 : q11EdgeS004G009082P06AtanP1 = N3.frac (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS004G009082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P06AtanP1_exact : (q11EdgeS004G009082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G009082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G009082P06AtanP1 = N3.frac (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_85e64ec06b897060
  have hBridge2 : q11EdgeS004G009082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082P06AtanDown = N3.frac (2954632681) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2954632681 : Int) * (2954632681 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (8729854279633247761 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanDown) = N3.frac (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P06AtanDown ^ 2) = (q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanDown) := pow_two q11EdgeS004G009082P06AtanDown
  have hBridge10 : (q11EdgeS004G009082P06AtanDown ^ 2) = N3.frac (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8729854279633247761 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (8729854279633247761 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P06AtanP0 * (q11EdgeS004G009082P06AtanDown ^ 2)) = N3.frac (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8729854279633247761 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (8729854279633247761 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P06AtanP0 * (q11EdgeS004G009082P06AtanDown ^ 2)) = q11EdgeS004G009082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P06AtanDown ^ 2) 0 q11EdgeS004G009082P06AtanP0 q11EdgeS004G009082P06AtanP1 q11EdgeS004G009082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_06a550c0096867db : q11EdgeS004G009082P06AtanP2 = N3.frac (76210355743630931193467041364811513121) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS004G009082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P06AtanP2_exact : (q11EdgeS004G009082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G009082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G009082P06AtanP2 = N3.frac (76210355743630931193467041364811513121) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_06a550c0096867db
  have hBridge2 : q11EdgeS004G009082P06AtanP1 = N3.frac (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_85e64ec06b897060
  have hBridge3 : q11EdgeS004G009082P06AtanDown = N3.frac (2954632681) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2954632681 : Int) * (2954632681 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (8729854279633247761 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanDown) = N3.frac (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P06AtanDown ^ 2) = (q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanDown) := pow_two q11EdgeS004G009082P06AtanDown
  have hBridge10 : (q11EdgeS004G009082P06AtanDown ^ 2) = N3.frac (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8729854279633247761 : Int) * (8729854279633247761 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (76210355743630931193467041364811513121 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P06AtanP1 * (q11EdgeS004G009082P06AtanDown ^ 2)) = N3.frac (76210355743630931193467041364811513121) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76210355743630931193467041364811513121 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (76210355743630931193467041364811513121 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P06AtanP1 * (q11EdgeS004G009082P06AtanDown ^ 2)) = q11EdgeS004G009082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P06AtanDown ^ 2) 1 q11EdgeS004G009082P06AtanP1 q11EdgeS004G009082P06AtanP2 q11EdgeS004G009082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8f7872adb51f3e5c : q11EdgeS004G009082P06AtanP3 = N3.frac (665305300240908748815710605092677849619387769629895372081) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS004G009082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P06AtanP3_exact : (q11EdgeS004G009082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G009082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G009082P06AtanP3 = N3.frac (665305300240908748815710605092677849619387769629895372081) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_8f7872adb51f3e5c
  have hBridge2 : q11EdgeS004G009082P06AtanP2 = N3.frac (76210355743630931193467041364811513121) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_06a550c0096867db
  have hBridge3 : q11EdgeS004G009082P06AtanDown = N3.frac (2954632681) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2954632681 : Int) * (2954632681 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (8729854279633247761 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanDown) = N3.frac (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P06AtanDown ^ 2) = (q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanDown) := pow_two q11EdgeS004G009082P06AtanDown
  have hBridge10 : (q11EdgeS004G009082P06AtanDown ^ 2) = N3.frac (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76210355743630931193467041364811513121 : Int) * (8729854279633247761 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (665305300240908748815710605092677849619387769629895372081 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P06AtanP2 * (q11EdgeS004G009082P06AtanDown ^ 2)) = N3.frac (665305300240908748815710605092677849619387769629895372081) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (665305300240908748815710605092677849619387769629895372081 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (665305300240908748815710605092677849619387769629895372081 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P06AtanP2 * (q11EdgeS004G009082P06AtanDown ^ 2)) = q11EdgeS004G009082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P06AtanDown ^ 2) 2 q11EdgeS004G009082P06AtanP2 q11EdgeS004G009082P06AtanP3 q11EdgeS004G009082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ad67520e41ea51ae : q11EdgeS004G009082P06AtanP4 = N3.frac (5808018322570780063456355634086853059367224287829580367592530027633555160641) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS004G009082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P06AtanP4_exact : (q11EdgeS004G009082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G009082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G009082P06AtanP4 = N3.frac (5808018322570780063456355634086853059367224287829580367592530027633555160641) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_ad67520e41ea51ae
  have hBridge2 : q11EdgeS004G009082P06AtanP3 = N3.frac (665305300240908748815710605092677849619387769629895372081) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_8f7872adb51f3e5c
  have hBridge3 : q11EdgeS004G009082P06AtanDown = N3.frac (2954632681) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2954632681 : Int) * (2954632681 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (8729854279633247761 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanDown) = N3.frac (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P06AtanDown ^ 2) = (q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanDown) := pow_two q11EdgeS004G009082P06AtanDown
  have hBridge10 : (q11EdgeS004G009082P06AtanDown ^ 2) = N3.frac (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (665305300240908748815710605092677849619387769629895372081 : Int) * (8729854279633247761 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (5808018322570780063456355634086853059367224287829580367592530027633555160641 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P06AtanP3 * (q11EdgeS004G009082P06AtanDown ^ 2)) = N3.frac (5808018322570780063456355634086853059367224287829580367592530027633555160641) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5808018322570780063456355634086853059367224287829580367592530027633555160641 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (5808018322570780063456355634086853059367224287829580367592530027633555160641 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P06AtanP3 * (q11EdgeS004G009082P06AtanDown ^ 2)) = q11EdgeS004G009082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P06AtanDown ^ 2) 3 q11EdgeS004G009082P06AtanP3 q11EdgeS004G009082P06AtanP4 q11EdgeS004G009082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_12ed63e77d71725a : q11EdgeS004G009082P06AtanP5 = N3.frac (50703153609482841215947280001186047564466438960842084651854942507520306363428583166784908574801) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS004G009082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P06AtanP5_exact : (q11EdgeS004G009082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G009082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G009082P06AtanP5 = N3.frac (50703153609482841215947280001186047564466438960842084651854942507520306363428583166784908574801) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_12ed63e77d71725a
  have hBridge2 : q11EdgeS004G009082P06AtanP4 = N3.frac (5808018322570780063456355634086853059367224287829580367592530027633555160641) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_ad67520e41ea51ae
  have hBridge3 : q11EdgeS004G009082P06AtanDown = N3.frac (2954632681) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2954632681 : Int) * (2954632681 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (8729854279633247761 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanDown) = N3.frac (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P06AtanDown ^ 2) = (q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanDown) := pow_two q11EdgeS004G009082P06AtanDown
  have hBridge10 : (q11EdgeS004G009082P06AtanDown ^ 2) = N3.frac (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5808018322570780063456355634086853059367224287829580367592530027633555160641 : Int) * (8729854279633247761 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (50703153609482841215947280001186047564466438960842084651854942507520306363428583166784908574801 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P06AtanP4 * (q11EdgeS004G009082P06AtanDown ^ 2)) = N3.frac (50703153609482841215947280001186047564466438960842084651854942507520306363428583166784908574801) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50703153609482841215947280001186047564466438960842084651854942507520306363428583166784908574801 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (50703153609482841215947280001186047564466438960842084651854942507520306363428583166784908574801 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P06AtanP4 * (q11EdgeS004G009082P06AtanDown ^ 2)) = q11EdgeS004G009082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P06AtanDown ^ 2) 4 q11EdgeS004G009082P06AtanP4 q11EdgeS004G009082P06AtanP5 q11EdgeS004G009082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5c60edc3ce94f920 : q11EdgeS004G009082P06AtanP6 = N3.frac (442631142528645734864959002924682274960546012478837461772872511916934743025838905536139807368119134347061434270561) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS004G009082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P06AtanP6_exact : (q11EdgeS004G009082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G009082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G009082P06AtanP6 = N3.frac (442631142528645734864959002924682274960546012478837461772872511916934743025838905536139807368119134347061434270561) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_5c60edc3ce94f920
  have hBridge2 : q11EdgeS004G009082P06AtanP5 = N3.frac (50703153609482841215947280001186047564466438960842084651854942507520306363428583166784908574801) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_12ed63e77d71725a
  have hBridge3 : q11EdgeS004G009082P06AtanDown = N3.frac (2954632681) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2954632681 : Int) * (2954632681 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (8729854279633247761 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanDown) = N3.frac (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P06AtanDown ^ 2) = (q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanDown) := pow_two q11EdgeS004G009082P06AtanDown
  have hBridge10 : (q11EdgeS004G009082P06AtanDown ^ 2) = N3.frac (8729854279633247761) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50703153609482841215947280001186047564466438960842084651854942507520306363428583166784908574801 : Int) * (8729854279633247761 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (442631142528645734864959002924682274960546012478837461772872511916934743025838905536139807368119134347061434270561 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P06AtanP5 * (q11EdgeS004G009082P06AtanDown ^ 2)) = N3.frac (442631142528645734864959002924682274960546012478837461772872511916934743025838905536139807368119134347061434270561) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (442631142528645734864959002924682274960546012478837461772872511916934743025838905536139807368119134347061434270561 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (442631142528645734864959002924682274960546012478837461772872511916934743025838905536139807368119134347061434270561 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P06AtanP5 * (q11EdgeS004G009082P06AtanDown ^ 2)) = q11EdgeS004G009082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P06AtanDown ^ 2) 5 q11EdgeS004G009082P06AtanP5 q11EdgeS004G009082P06AtanP6 q11EdgeS004G009082P06AtanP5_exact hBridge19
def q11EdgeS004G009082P06AtanSeries : QI := ⟨((1473692037617909008648500992748853371532827147732616292007217605042955427626129471232490885325951216264711844217829659336390265794412599568919 : Rat) / (45 * 2 ^ 468)), ((1473692037649101551761446278451072840434760628548558886227284085104287068270317735258408898043861789598886885943736484759179740665793436718569 : Rat) / (45 * 2 ^ 468))⟩
def q11EdgeS004G009082P06AtanShifted : QI := ⟨((1657028889576703475540351280763561312119753583332967707316379890376266048565816735841363710720442302450248050450134753901513799517175569020036708938446080103 : Rat) / (4291534423828125 * 2 ^ 468)), ((331405777915935645653328622539120763705514334946413818584585537954850197926725088769172242489617755813848949890854023227626642394640184004361489298783875461 : Rat) / (858306884765625 * 2 ^ 468))⟩
def q11EdgeS004G009082P06AtanPositive : QI := ⟨((696138260550309452001538723149080963332574565479696140675886199383440677090640285206265840049838602413013281961423183369965672214825436529666558975762615931 : Rat) / (858306884765625 * 2 ^ 468)), ((3480691302754522012750339318974098478108050704475062191008935726930652982877343663517391085959390941958902407452310959311564930266293522653608060970930206617 : Rat) / (4291534423828125 * 2 ^ 468))⟩
def q11EdgeS004G009082P06AtanValue : QI := ⟨((1170077864333 : Rat) / 1099511627776), ((1170077864335 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_26bd0a97295ca677 : q11EdgeS004G009082P06AtanSeries.lo = N3.frac (1473692037617909008648500992748853371532827147732616292007217605042955427626129471232490885325951216264711844217829659336390265794412599568919) (((45 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G009082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a4702fdd448c7979 : q11EdgeS004G009082P06AtanSeries.hi = N3.frac (1473692037649101551761446278451072840434760628548558886227284085104287068270317735258408898043861789598886885943736484759179740665793436718569) (((45 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G009082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P06AtanSeries_exact : atser q11EdgeS004G009082P06AtanRatio = q11EdgeS004G009082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G009082P06AtanRatio q11EdgeS004G009082P06AtanDown q11EdgeS004G009082P06AtanUp q11EdgeS004G009082P06AtanH0 q11EdgeS004G009082P06AtanP6 q11EdgeS004G009082P06AtanSeries
    q11EdgeS004G009082P06AtanDown_exact q11EdgeS004G009082P06AtanUp_exact q11EdgeS004G009082P06AtanH0_exact q11EdgeS004G009082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P06AtanDown = N3.frac (2954632681) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G009082P06AtanUp = N3.frac (47274122897) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G009082P06AtanH0 = N3.frac (105619364971808886271543972547519810622313394054559479247398872350084369931376181821651902812518842714767495209) (((45 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_af382016ebbbb938
  have hBridge7 : q11EdgeS004G009082P06AtanP6 = N3.frac (442631142528645734864959002924682274960546012478837461772872511916934743025838905536139807368119134347061434270561) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_5c60edc3ce94f920
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (2954632681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2954632681 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G009082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((45 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt14 : (((45 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt15 : (2954632681 : Int) * (105619364971808886271543972547519810622313394054559479247398872350084369931376181821651902812518842714767495209 : Int) * (((45 * 2 ^ 396 : Nat) : Int) : Int) = (312066427492173179064116061617468857959618101897632534442705992488106552506537794115250825455703988613350802661022325329 : Int) * 68719476736 * ((45 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanH0) = N3.frac (312066427492173179064116061617468857959618101897632534442705992488106552506537794115250825455703988613350802661022325329) (((45 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2954632681 : Int) * (442631142528645734864959002924682274960546012478837461772872511916934743025838905536139807368119134347061434270561 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1307812439343505666903268991766440831139857234074206985441217322956337349088480457738350501434889391843257310010532926804041 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanP6) = N3.frac (1307812439343505666903268991766440831139857234074206985441217322956337349088480457738350501434889391843257310010532926804041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1307812439343505666903268991766440831139857234074206985441217322956337349088480457738350501434889391843257310010532926804041 : Int) * 1 * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (100600956872577358992559153212803140856912094928785152726247486381256719160652342902950038571914568603327485385425609754157 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanP6) / (13 : Rat)) = N3.frac (100600956872577358992559153212803140856912094928785152726247486381256719160652342902950038571914568603327485385425609754157) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((45 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt30 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((45 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : ((312066427492173179064116061617468857959618101897632534442705992488106552506537794115250825455703988613350802661022325329 : Int) * ((1 * 2 ^ 468 : Nat) : Int) - (100600956872577358992559153212803140856912094928785152726247486381256719160652342902950038571914568603327485385425609754157 : Int) * ((45 * 2 ^ 396 : Nat) : Int)) * (((45 * 2 ^ 468 : Nat) : Int) : Int) = (1473692037617909008648500992748853371532827147732616292007217605042955427626129471232490885325951216264711844217829659336390265794412599568919 : Int) * ((45 * 2 ^ 396 : Nat) : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanH0) - ((q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanP6) / (13 : Rat))) = N3.frac (1473692037617909008648500992748853371532827147732616292007217605042955427626129471232490885325951216264711844217829659336390265794412599568919) (((45 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((45 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt35 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((45 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt37 : ((312066427492173179064116061617468857959618101897632534442705992488106552506537794115250825455703988613350802661022325329 : Int) * ((1 * 2 ^ 468 : Nat) : Int) + (100600956872577358992559153212803140856912094928785152726247486381256719160652342902950038571914568603327485385425609754157 : Int) * ((45 * 2 ^ 396 : Nat) : Int)) * (((45 * 2 ^ 468 : Nat) : Int) : Int) = (1473692037617909017702587111280815680863150936884898969129306148633619172988403245545595609784662077530215315690140833635863950482717477443049 : Int) * ((45 * 2 ^ 396 : Nat) : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanH0) + ((q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanP6) / (13 : Rat))) = N3.frac (1473692037617909017702587111280815680863150936884898969129306148633619172988403245545595609784662077530215315690140833635863950482717477443049) (((45 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((47274122897 : Int) * 68719476736 - (2954632681 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS004G009082P06AtanUp - q11EdgeS004G009082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt47 : ((1473692037617909017702587111280815680863150936884898969129306148633619172988403245545595609784662077530215315690140833635863950482717477443049 : Int) * 1099511627776 + (1 : Int) * ((45 * 2 ^ 468 : Nat) : Int)) * (((45 * 2 ^ 468 : Nat) : Int) : Int) = (1473692037649101551761446278451072840434760628548558886227284085104287068270317735258408898043861789598886885943736484759179740665793436718569 : Int) * ((45 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanH0) + ((q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G009082P06AtanUp - q11EdgeS004G009082P06AtanDown)) = N3.frac (1473692037649101551761446278451072840434760628548558886227284085104287068270317735258408898043861789598886885943736484759179740665793436718569) (((45 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G009082P06AtanSeries.lo = N3.frac (1473692037617909008648500992748853371532827147732616292007217605042955427626129471232490885325951216264711844217829659336390265794412599568919) (((45 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_26bd0a97295ca677
  have hBridge52 : q11EdgeS004G009082P06AtanSeries.hi = N3.frac (1473692037649101551761446278451072840434760628548558886227284085104287068270317735258408898043861789598886885943736484759179740665793436718569) (((45 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a4702fdd448c7979
  have hInt53 : (((45 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt54 : (((45 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt55 : (1473692037617909008648500992748853371532827147732616292007217605042955427626129471232490885325951216264711844217829659336390265794412599568919 : Int) * ((45 * 2 ^ 468 : Nat) : Int) = (1473692037617909008648500992748853371532827147732616292007217605042955427626129471232490885325951216264711844217829659336390265794412599568919 : Int) * ((45 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanH0) - ((q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanP6) / (13 : Rat))) = q11EdgeS004G009082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt58 : (((45 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt59 : (1473692037649101551761446278451072840434760628548558886227284085104287068270317735258408898043861789598886885943736484759179740665793436718569 : Int) * ((45 * 2 ^ 468 : Nat) : Int) = (1473692037649101551761446278451072840434760628548558886227284085104287068270317735258408898043861789598886885943736484759179740665793436718569 : Int) * ((45 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanH0) + ((q11EdgeS004G009082P06AtanDown * q11EdgeS004G009082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G009082P06AtanUp - q11EdgeS004G009082P06AtanDown)) = q11EdgeS004G009082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3bc2c5b689b1dfed : q11EdgeS004G009082P06AtanShifted.lo = N3.frac (1657028889576703475540351280763561312119753583332967707316379890376266048565816735841363710720442302450248050450134753901513799517175569020036708938446080103) (((4291534423828125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G009082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_43ad767ca18ebe1f : q11EdgeS004G009082P06AtanShifted.hi = N3.frac (331405777915935645653328622539120763705514334946413818584585537954850197926725088769172242489617755813848949890854023227626642394640184004361489298783875461) (((858306884765625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G009082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P06AtanShifted_exact : atanS q11EdgeS004G009082P06AtanReduced = q11EdgeS004G009082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G009082P06AtanReduced q11EdgeS004G009082P06AtanRatio q11EdgeS004G009082P06AtanIndex q11EdgeS004G009082P06AtanSeries q11EdgeS004G009082P06AtanShifted
    q11EdgeS004G009082P06AtanIndex_exact q11EdgeS004G009082P06AtanRatio_exact q11EdgeS004G009082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G009082P06AtanSeries.lo = N3.frac (1473692037617909008648500992748853371532827147732616292007217605042955427626129471232490885325951216264711844217829659336390265794412599568919) (((45 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_26bd0a97295ca677
  have hBridge9 : q11EdgeS004G009082P06AtanSeries.hi = N3.frac (1473692037649101551761446278451072840434760628548558886227284085104287068270317735258408898043861789598886885943736484759179740665793436718569) (((45 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a4702fdd448c7979
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt12 : (((4291534423828125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4291534423828125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4291534423828124)
  have hInt13 : ((463647609000806116214 : Int) * ((45 * 2 ^ 468 : Nat) : Int) + (1473692037617909008648500992748853371532827147732616292007217605042955427626129471232490885325951216264711844217829659336390265794412599568919 : Int) * 1000000000000000000000) * (((4291534423828125 * 2 ^ 468 : Nat) : Int) : Int) = (1657028889576703475540351280763561312119753583332967707316379890376266048565816735841363710720442302450248050450134753901513799517175569020036708938446080103 : Int) * 1000000000000000000000 * ((45 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G009082P06AtanSeries.lo) = N3.frac (1657028889576703475540351280763561312119753583332967707316379890376266048565816735841363710720442302450248050450134753901513799517175569020036708938446080103) (((4291534423828125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt17 : (((858306884765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 858306884765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 858306884765624)
  have hInt18 : ((463647609000806116215 : Int) * ((45 * 2 ^ 468 : Nat) : Int) + (1473692037649101551761446278451072840434760628548558886227284085104287068270317735258408898043861789598886885943736484759179740665793436718569 : Int) * 1000000000000000000000) * (((858306884765625 * 2 ^ 468 : Nat) : Int) : Int) = (331405777915935645653328622539120763705514334946413818584585537954850197926725088769172242489617755813848949890854023227626642394640184004361489298783875461 : Int) * 1000000000000000000000 * ((45 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G009082P06AtanSeries.hi) = N3.frac (331405777915935645653328622539120763705514334946413818584585537954850197926725088769172242489617755813848949890854023227626642394640184004361489298783875461) (((858306884765625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G009082P06AtanShifted.lo = N3.frac (1657028889576703475540351280763561312119753583332967707316379890376266048565816735841363710720442302450248050450134753901513799517175569020036708938446080103) (((4291534423828125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3bc2c5b689b1dfed
  have hBridge21 : q11EdgeS004G009082P06AtanShifted.hi = N3.frac (331405777915935645653328622539120763705514334946413818584585537954850197926725088769172242489617755813848949890854023227626642394640184004361489298783875461) (((858306884765625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_43ad767ca18ebe1f
  have hInt22 : (((4291534423828125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4291534423828125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4291534423828124)
  have hInt23 : (((4291534423828125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4291534423828125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4291534423828124)
  have hInt24 : (1657028889576703475540351280763561312119753583332967707316379890376266048565816735841363710720442302450248050450134753901513799517175569020036708938446080103 : Int) * ((4291534423828125 * 2 ^ 468 : Nat) : Int) = (1657028889576703475540351280763561312119753583332967707316379890376266048565816735841363710720442302450248050450134753901513799517175569020036708938446080103 : Int) * ((4291534423828125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G009082P06AtanSeries.lo) = q11EdgeS004G009082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((858306884765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 858306884765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 858306884765624)
  have hInt27 : (((858306884765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 858306884765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 858306884765624)
  have hInt28 : (331405777915935645653328622539120763705514334946413818584585537954850197926725088769172242489617755813848949890854023227626642394640184004361489298783875461 : Int) * ((858306884765625 * 2 ^ 468 : Nat) : Int) = (331405777915935645653328622539120763705514334946413818584585537954850197926725088769172242489617755813848949890854023227626642394640184004361489298783875461 : Int) * ((858306884765625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G009082P06AtanSeries.hi) = q11EdgeS004G009082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G009082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_488db09b81e23b9a : q11EdgeS004G009082P06AtanPositive.lo = N3.frac (696138260550309452001538723149080963332574565479696140675886199383440677090640285206265840049838602413013281961423183369965672214825436529666558975762615931) (((858306884765625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G009082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f00460d9a1ae957b : q11EdgeS004G009082P06AtanPositive.hi = N3.frac (3480691302754522012750339318974098478108050704475062191008935726930652982877343663517391085959390941958902407452310959311564930266293522653608060970930206617) (((4291534423828125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G009082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P06AtanPositive_exact : atanP q11EdgeS004G009082P06AtanMagnitude = q11EdgeS004G009082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G009082P06AtanMagnitude q11EdgeS004G009082P06AtanReduced q11EdgeS004G009082P06AtanShifted q11EdgeS004G009082P06AtanPositive
    q11EdgeS004G009082P06AtanReduced_exact q11EdgeS004G009082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P06AtanMagnitude = N3.frac (101047591300271180169) (56073857431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt7 : (1 : Int) * 56073857431250000000 < (101047591300271180169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44973733869021180168 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G009082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G009082P06AtanShifted.lo = N3.frac (1657028889576703475540351280763561312119753583332967707316379890376266048565816735841363710720442302450248050450134753901513799517175569020036708938446080103) (((4291534423828125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3bc2c5b689b1dfed
  have hBridge24 : q11EdgeS004G009082P06AtanShifted.hi = N3.frac (331405777915935645653328622539120763705514334946413818584585537954850197926725088769172242489617755813848949890854023227626642394640184004361489298783875461) (((858306884765625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_43ad767ca18ebe1f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((858306884765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 858306884765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 858306884765624)
  have hInt32 : (((858306884765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 858306884765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 858306884765624)
  have hInt33 : ((157079632679489661923 : Int) * ((858306884765625 * 2 ^ 468 : Nat) : Int) - (331405777915935645653328622539120763705514334946413818584585537954850197926725088769172242489617755813848949890854023227626642394640184004361489298783875461 : Int) * 100000000000000000000) * (((858306884765625 * 2 ^ 468 : Nat) : Int) : Int) = (696138260550309452001538723149080963332574565479696140675886199383440677090640285206265840049838602413013281961423183369965672214825436529666558975762615931 : Int) * 100000000000000000000 * ((858306884765625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G009082P06AtanShifted.hi) = N3.frac (696138260550309452001538723149080963332574565479696140675886199383440677090640285206265840049838602413013281961423183369965672214825436529666558975762615931) (((858306884765625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4291534423828125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4291534423828125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4291534423828124)
  have hInt42 : (((4291534423828125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4291534423828125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4291534423828124)
  have hInt43 : ((314159265358979323847 : Int) * ((4291534423828125 * 2 ^ 468 : Nat) : Int) - (1657028889576703475540351280763561312119753583332967707316379890376266048565816735841363710720442302450248050450134753901513799517175569020036708938446080103 : Int) * 200000000000000000000) * (((4291534423828125 * 2 ^ 468 : Nat) : Int) : Int) = (3480691302754522012750339318974098478108050704475062191008935726930652982877343663517391085959390941958902407452310959311564930266293522653608060970930206617 : Int) * 200000000000000000000 * ((4291534423828125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G009082P06AtanShifted.lo) = N3.frac (3480691302754522012750339318974098478108050704475062191008935726930652982877343663517391085959390941958902407452310959311564930266293522653608060970930206617) (((4291534423828125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G009082P06AtanPositive.lo = N3.frac (696138260550309452001538723149080963332574565479696140675886199383440677090640285206265840049838602413013281961423183369965672214825436529666558975762615931) (((858306884765625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_488db09b81e23b9a
  have hBridge46 : q11EdgeS004G009082P06AtanPositive.hi = N3.frac (3480691302754522012750339318974098478108050704475062191008935726930652982877343663517391085959390941958902407452310959311564930266293522653608060970930206617) (((4291534423828125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f00460d9a1ae957b
  have hInt47 : (((858306884765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 858306884765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 858306884765624)
  have hInt48 : (((858306884765625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 858306884765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 858306884765624)
  have hInt49 : (696138260550309452001538723149080963332574565479696140675886199383440677090640285206265840049838602413013281961423183369965672214825436529666558975762615931 : Int) * ((858306884765625 * 2 ^ 468 : Nat) : Int) = (696138260550309452001538723149080963332574565479696140675886199383440677090640285206265840049838602413013281961423183369965672214825436529666558975762615931 : Int) * ((858306884765625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G009082P06AtanShifted.hi) = q11EdgeS004G009082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4291534423828125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4291534423828125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4291534423828124)
  have hInt52 : (((4291534423828125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4291534423828125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4291534423828124)
  have hInt53 : (3480691302754522012750339318974098478108050704475062191008935726930652982877343663517391085959390941958902407452310959311564930266293522653608060970930206617 : Int) * ((4291534423828125 * 2 ^ 468 : Nat) : Int) = (3480691302754522012750339318974098478108050704475062191008935726930652982877343663517391085959390941958902407452310959311564930266293522653608060970930206617 : Int) * ((4291534423828125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G009082P06AtanShifted.lo) = q11EdgeS004G009082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G009082P06AtanValue_exact : atanI q11EdgeS004G009082P06AtanArgument = q11EdgeS004G009082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G009082P06AtanArgument q11EdgeS004G009082P06AtanMagnitude q11EdgeS004G009082P06AtanPositive q11EdgeS004G009082P06AtanValue
    q11EdgeS004G009082P06AtanMagnitude_exact q11EdgeS004G009082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P06AtanArgument = N3.frac (101047591300271180169) (56073857431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt7 : (0 : Int) * 56073857431250000000 ≤ (101047591300271180169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101047591300271180169 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G009082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082P06AtanPositive.lo = N3.frac (696138260550309452001538723149080963332574565479696140675886199383440677090640285206265840049838602413013281961423183369965672214825436529666558975762615931) (((858306884765625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_488db09b81e23b9a
  have hBridge10 : q11EdgeS004G009082P06AtanPositive.hi = N3.frac (3480691302754522012750339318974098478108050704475062191008935726930652982877343663517391085959390941958902407452310959311564930266293522653608060970930206617) (((4291534423828125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f00460d9a1ae957b
  have hInt11 : 0 < ((858306884765625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 858306884765625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 858306884765624)
  have hInt12 : (1170077864333 : Int) * ((858306884765625 * 2 ^ 468 : Nat) : Int) ≤ (696138260550309452001538723149080963332574565479696140675886199383440677090640285206265840049838602413013281961423183369965672214825436529666558975762615931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 330631869465868648561850387237297648126667037909135354263062201839188516846028199354103433173298352869534016574025380154128595910332770753457173261719699456 rfl
  have hInt13 : (696138260550309452001538723149080963332574565479696140675886199383440677090640285206265840049838602413013281961423183369965672214825436529666558975762615931 : Int) * 1099511627776 < ((1170077864333 : Int)+1) * ((858306884765625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 323522982400177552932541039861906432791610186709450899990278977423386842456029931639468512469088856135152252871614179986052545555420419646542826738280300543 rfl
  have hBridge14 : (rdn q11EdgeS004G009082P06AtanPositive.lo) = N3.frac (1170077864333) 1099511627776 := root129_rdn_cert (1170077864333 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4291534423828125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4291534423828125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4291534423828124)
  have hInt16 : ((1170077864335 : Int)-1) * ((4291534423828125 * 2 ^ 468 : Nat) : Int) < (3480691302754522012750339318974098478108050704475062191008935726930652982877343663517391085959390941958902407452310959311564930266293522653608060970930206617 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1653160318296609805170481286331448046378096739477098801827974349633594006574520410894457138371704358977542777751342488254203119179374149662526494345676193791 rfl
  have hInt17 : (3480691302754522012750339318974098478108050704475062191008935726930652982877343663517391085959390941958902407452310959311564930266293522653608060970930206617 : Int) * 1099511627776 ≤ (1170077864335 : Int) * ((4291534423828125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1617613941033621202301475849164572358213289383615832469438731546679282789935770244073402589840231686045888569476855312446702588149391802337473505654323806208 rfl
  have hBridge18 : (rup q11EdgeS004G009082P06AtanPositive.hi) = N3.frac (1170077864335) 1099511627776 := root129_rup_cert (1170077864335 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G009082P06AtanValue.lo = N3.frac (1170077864333) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G009082P06AtanValue.hi = N3.frac (1170077864335) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1170077864333 : Int) * 1099511627776 = (1170077864333 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G009082P06AtanPositive.lo) = q11EdgeS004G009082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1170077864335 : Int) * 1099511627776 = (1170077864335 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G009082P06AtanPositive.hi) = q11EdgeS004G009082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G009082P06 : EV := ⟨⟨((-144584681051 : Rat) / 1099511627776), ((-18073085131 : Rat) / 137438953472)⟩, ⟨((327438818559 : Rat) / 1099511627776), ((1279057885 : Rat) / 4294967296)⟩, ⟨((1170077864333 : Rat) / 1099511627776), ((1170077864335 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G009082P06AtU_exact : edge q11EdgeS004G009082P06U q11EdgeS004G009082Y = q11EdgeS004G009082P06 := by
  refine q11Edge082_exact q11EdgeS004G009082P06U q11EdgeS004G009082Y q11EdgeS004G009082P06LogArgument q11EdgeS004G009082P06AtanArgument q11EdgeS004G009082P06LogValue q11EdgeS004G009082P06AtanValue q11EdgeS004G009082P06
    q11EdgeS004G009082P06LogArgument_exact q11EdgeS004G009082P06AtanArgument_exact q11EdgeS004G009082P06LogValue_exact q11EdgeS004G009082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P06U = N3.frac (101047591300271180169) (85799672839270405000) := rfl
  have hBridge5 : q11EdgeS004G009082Y = N3.frac (11214771486250000) (17159934567854081) := rfl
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
  have hInt17 : 0 < (85799672839270405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85799672839270404999 rfl
  have hInt18 : (0 : Int) * 85799672839270405000 ≤ (101047591300271180169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101047591300271180169 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G009082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17159934567854081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17159934567854080 rfl
  have hInt22 : (0 : Int) * 17159934567854081 ≤ (11214771486250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11214771486250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G009082P06LogValue.lo = N3.frac (327438818559) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G009082P06LogValue.hi = N3.frac (1279057885) (2147483648) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (327438818559 : Int) * (1099511627776 : Int) = (327438818559 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P06LogValue.lo) = N3.frac (327438818559) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1279057885 : Int) * (4294967296 : Int) = (1279057885 : Int) * 2 * 2147483648 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P06LogValue.hi) = N3.frac (1279057885) (4294967296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G009082P06AtanValue.lo = N3.frac (1170077864333) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G009082P06AtanValue.hi = N3.frac (1170077864335) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((327438818559 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-772072809217 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P06LogValue.lo) - (1 : Rat)) = N3.frac (-772072809217) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (94337737946154458617772769280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (101047591300271180169 : Int) * (-772072809217 : Int) * (94337737946154458617772769280000 : Int) = (-78016097679811659846983770817673 : Int) * 85799672839270405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P06LogValue.lo) - (1 : Rat))) = N3.frac (-78016097679811659846983770817673) (94337737946154458617772769280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11214771486250000 : Int) * (1170077864333 : Int) * (1179221724326930732722159616 : Int) = (820134741850876517182578125 : Int) * 17159934567854081 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G009082Y * q11EdgeS004G009082P06AtanValue.lo) = N3.frac (820134741850876517182578125) (1179221724326930732722159616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (94337737946154458617772769280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (94337737946154458617772769280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-78016097679811659846983770817673 : Int) * 1179221724326930732722159616 + (820134741850876517182578125 : Int) * 94337737946154458617772769280000) * (94337737946154458617772769280000 : Int) = (-12405318331741538472377520817673 : Int) * 94337737946154458617772769280000 * 1179221724326930732722159616 := rfl
  have hBridge57 : ((q11EdgeS004G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P06AtanValue.lo)) = N3.frac (-12405318331741538472377520817673) (94337737946154458617772769280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1279057885 : Int) * 1 - (1 : Int) * 4294967296) * (4294967296 : Int) = (-3015909411 : Int) * 4294967296 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P06LogValue.hi) - (1 : Rat)) = N3.frac (-3015909411) (4294967296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (368506788852165853975674880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (101047591300271180169 : Int) * (-3015909411 : Int) * (368506788852165853975674880000 : Int) = (-304750381561369579123763670459 : Int) * 85799672839270405000 * 4294967296 := rfl
  have hBridge67 : (q11EdgeS004G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P06LogValue.hi) - (1 : Rat))) = N3.frac (-304750381561369579123763670459) (368506788852165853975674880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11214771486250000 : Int) * (1170077864335 : Int) * (1179221724326930732722159616 : Int) = (820134741852278363618359375 : Int) * 17159934567854081 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G009082Y * q11EdgeS004G009082P06AtanValue.hi) = N3.frac (820134741852278363618359375) (1179221724326930732722159616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (368506788852165853975674880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (737013577704331707951349760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-304750381561369579123763670459 : Int) * 1179221724326930732722159616 + (820134741852278363618359375 : Int) * 368506788852165853975674880000) * (737013577704331707951349760000 : Int) = (-96916549465065180986052731543 : Int) * 368506788852165853975674880000 * 1179221724326930732722159616 := rfl
  have hBridge77 : ((q11EdgeS004G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P06AtanValue.hi)) = N3.frac (-96916549465065180986052731543) (737013577704331707951349760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (94337737946154458617772769280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-144584681051 : Int) * 94337737946154458617772769280000 ≤ (-12405318331741538472377520817673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4970476553917839310844174794752 rfl
  have hInt80 : (-12405318331741538472377520817673 : Int) * 1099511627776 < ((-144584681051 : Int)+1) * 94337737946154458617772769280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89367261392236619306928594485247 rfl
  have hBridge81 : (rdn ((q11EdgeS004G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P06AtanValue.lo))) = N3.frac (-144584681051) 1099511627776 := root129_rdn_cert (-144584681051 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (737013577704331707951349760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-144584681048 : Int)-1) * 737013577704331707951349760000 < (-96916549465065180986052731543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396138427928438646827628101631 rfl
  have hInt84 : (-96916549465065180986052731543 : Int) * 1099511627776 ≤ (-144584681048 : Int) * 737013577704331707951349760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 340875149775893061123721658368 rfl
  have hBridge85 : (rup ((q11EdgeS004G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P06AtanValue.hi))) = N3.frac (-144584681048) 1099511627776 := root129_rup_cert (-144584681048 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G009082P06.g.lo = N3.frac (-144584681051) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-144584681051 : Int) * 1099511627776 = (-144584681051 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P06AtanValue.lo))) = q11EdgeS004G009082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G009082P06.g.hi = N3.frac (-18073085131) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-144584681048 : Int) * 137438953472 = (-18073085131 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G009082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P06AtanValue.hi))) = q11EdgeS004G009082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G009082P06.l.lo = N3.frac (327438818559) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (327438818559 : Int) * 1099511627776 = (327438818559 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P06LogValue.lo) = q11EdgeS004G009082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G009082P06.l.hi = N3.frac (1279057885) (4294967296) := rfl
  have hInt102 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1279057885 : Int) * 4294967296 = (1279057885 : Int) * 4294967296 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P06LogValue.hi) = q11EdgeS004G009082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G009082P06.a.lo = N3.frac (1170077864333) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1170077864333 : Int) * 1099511627776 = (1170077864333 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G009082P06AtanValue.lo = q11EdgeS004G009082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G009082P06.a.hi = N3.frac (1170077864335) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1170077864335 : Int) * 1099511627776 = (1170077864335 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G009082P06AtanValue.hi = q11EdgeS004G009082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G009082P06_exact : edge (q11EdgeS004G009082X - pinnedEdge 6) q11EdgeS004G009082Y = q11EdgeS004G009082P06 := by
  rw [q11EdgeS004G009082P06U_exact]
  exact q11EdgeS004G009082P06AtU_exact

end Li2Lean.P0.Q11Data
end
