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
def q11EdgeS004G009082P00U : Rat := ((165397345929723983919 : Rat) / 85799672839270405000)
def q11EdgeS004G009082P00LogArgument : Rat := ((30500559527816933758913838884216970598561 : Rat) / 7361583859325835640989132708864025000000)
def q11EdgeS004G009082P00AtanArgument : Rat := ((165397345929723983919 : Rat) / 56073857431250000000)
theorem q11EdgeS004G009082P00U_exact : q11EdgeS004G009082X - pinnedEdge 0 = q11EdgeS004G009082P00U := by
  have hBridge1 : q11EdgeS004G009082X = N3.frac (186847264139541585169) (85799672839270405000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186847264139541585169 : Int) * 32 - (8 : Int) * 85799672839270405000) * (85799672839270405000 : Int) = (165397345929723983919 : Int) * 85799672839270405000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G009082X - pinnedEdge 0) = N3.frac (165397345929723983919) (85799672839270405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G009082P00U = N3.frac (165397345929723983919) (85799672839270405000) := rfl
  have hInt9 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (165397345929723983919 : Int) * 85799672839270405000 = (165397345929723983919 : Int) * 85799672839270405000 := rfl
  have hBridge12 : (q11EdgeS004G009082X - pinnedEdge 0) = q11EdgeS004G009082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G009082P00LogArgument_exact : q11EdgeS004G009082P00U ^ 2 + q11EdgeS004G009082Y ^ 2 = q11EdgeS004G009082P00LogArgument := by
  have hBridge1 : q11EdgeS004G009082P00U = N3.frac (165397345929723983919) (85799672839270405000) := rfl
  have hInt2 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (165397345929723983919 : Int) * (165397345929723983919 : Int) * (7361583859325835640989132708864025000000 : Int) = (27356282040596782910437276384216970598561 : Int) * 85799672839270405000 * 85799672839270405000 := rfl
  have hBridge6 : (q11EdgeS004G009082P00U * q11EdgeS004G009082P00U) = N3.frac (27356282040596782910437276384216970598561) (7361583859325835640989132708864025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P00U ^ 2) = (q11EdgeS004G009082P00U * q11EdgeS004G009082P00U) := pow_two q11EdgeS004G009082P00U
  have hBridge8 : (q11EdgeS004G009082P00U ^ 2) = N3.frac (27356282040596782910437276384216970598561) (7361583859325835640989132708864025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((27356282040596782910437276384216970598561 : Int) * 294463354373033425639565308354561 + (125771099488806033939062500000000 : Int) * 7361583859325835640989132708864025000000) * (7361583859325835640989132708864025000000 : Int) = (30500559527816933758913838884216970598561 : Int) * 7361583859325835640989132708864025000000 * 294463354373033425639565308354561 := rfl
  have hBridge21 : ((q11EdgeS004G009082P00U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = N3.frac (30500559527816933758913838884216970598561) (7361583859325835640989132708864025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G009082P00LogArgument = N3.frac (30500559527816933758913838884216970598561) (7361583859325835640989132708864025000000) := rfl
  have hInt23 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30500559527816933758913838884216970598561 : Int) * 7361583859325835640989132708864025000000 = (30500559527816933758913838884216970598561 : Int) * 7361583859325835640989132708864025000000 := rfl
  have hBridge26 : ((q11EdgeS004G009082P00U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = q11EdgeS004G009082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G009082P00AtanArgument_exact : q11EdgeS004G009082P00U / q11EdgeS004G009082Y = q11EdgeS004G009082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G009082P00U = N3.frac (165397345929723983919) (85799672839270405000) := rfl
  have hBridge2 : q11EdgeS004G009082Y = N3.frac (11214771486250000) (17159934567854081) := rfl
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11214771486250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (165397345929723983919 : Int) * 17159934567854081 * (56073857431250000000 : Int) = (165397345929723983919 : Int) * 85799672839270405000 * (11214771486250000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G009082P00U / q11EdgeS004G009082Y) = N3.frac (165397345929723983919) (56073857431250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G009082P00AtanArgument = N3.frac (165397345929723983919) (56073857431250000000) := rfl
  have hInt10 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (165397345929723983919 : Int) * 56073857431250000000 = (165397345929723983919 : Int) * 56073857431250000000 := rfl
  have hBridge13 : (q11EdgeS004G009082P00U / q11EdgeS004G009082Y) = q11EdgeS004G009082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G009082P00LogK : Int := 2
def q11EdgeS004G009082P00LogDown : Rat := ((284718958713 : Rat) / 274877906944)
def q11EdgeS004G009082P00LogUp : Rat := ((1138875834853 : Rat) / 1099511627776)
def q11EdgeS004G009082P00LogY : Rat := ((9841051769 : Rat) / 559596865657)
theorem q11EdgeS004G009082P00LogK_exact : logRed q11EdgeS004G009082P00LogArgument = q11EdgeS004G009082P00LogK := by
  have hBridge1 : q11EdgeS004G009082P00LogArgument = N3.frac (30500559527816933758913838884216970598561) (7361583859325835640989132708864025000000) := rfl
  have hInt2 : (7361583859325835640989132708864025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (147465558297771618808497436459794819041 : Int) * 30500559527816933758913838884216970598561 + (-610980208215116729541667639290566552818 : Int) * 7361583859325835640989132708864025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G009082P00LogArgument.num = (30500559527816933758913838884216970598561 : Int) ∧ q11EdgeS004G009082P00LogArgument.den = (7361583859325835640989132708864025000000 : Nat) := N3.canonical hInt2 (147465558297771618808497436459794819041) (-610980208215116729541667639290566552818) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 30500559527816933758913838884216970598561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (30500559527816933758913838884216970598561 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 30500559527816933758913838884216970598561 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7361583859325835640989132708864025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7361583859325835640989132708864025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7361583859325835640989132708864025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (29446335437303342563956530835456100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30500559527816933758913838884216970598561 : Int) * 1 * (29446335437303342563956530835456100000000 : Int) = (30500559527816933758913838884216970598561 : Int) * 7361583859325835640989132708864025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G009082P00LogArgument / pow2z (2 : Int)) = N3.frac (30500559527816933758913838884216970598561) (29446335437303342563956530835456100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (29446335437303342563956530835456100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29446335437303342563956530835456099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (30500559527816933758913838884216970598561 : Int) * 3 ≤ (4 : Int) * 29446335437303342563956530835456100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26283663165762568979084606689173488204317 rfl
  have hBridge42 : (q11EdgeS004G009082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (29446335437303342563956530835456100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29446335437303342563956530835456099999999 rfl
  have hInt45 : (2 : Int) * 29446335437303342563956530835456100000000 ≤ (30500559527816933758913838884216970598561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32609007708844116148828454981738711795683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G009082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G009082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G009082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 30500559527816933758913838884216970598561 : Int) - (Nat.log2 7361583859325835640989132708864025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G009082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G009082P00LogDown_exact : rdn (q11EdgeS004G009082P00LogArgument / pow2z q11EdgeS004G009082P00LogK) = q11EdgeS004G009082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G009082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G009082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G009082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P00LogArgument = N3.frac (30500559527816933758913838884216970598561) (7361583859325835640989132708864025000000) := rfl
  have hInt10 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29446335437303342563956530835456100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30500559527816933758913838884216970598561 : Int) * 1 * (29446335437303342563956530835456100000000 : Int) = (30500559527816933758913838884216970598561 : Int) * 7361583859325835640989132708864025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P00LogArgument / pow2z q11EdgeS004G009082P00LogK) = N3.frac (30500559527816933758913838884216970598561) (29446335437303342563956530835456100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (29446335437303342563956530835456100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1138875834852 : Int) * 29446335437303342563956530835456100000000 ≤ (30500559527816933758913838884216970598561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17906022904381081850658008291340953230336 rfl
  have hInt18 : (30500559527816933758913838884216970598561 : Int) * 1099511627776 < ((1138875834852 : Int)+1) * 29446335437303342563956530835456100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11540312532922260713298522544115146769663 rfl
  have hBridge19 : (rdn (q11EdgeS004G009082P00LogArgument / pow2z q11EdgeS004G009082P00LogK)) = N3.frac (1138875834852) 1099511627776 := root129_rdn_cert (1138875834852 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G009082P00LogDown = N3.frac (284718958713) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1138875834852 : Int) * 274877906944 = (284718958713 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G009082P00LogArgument / pow2z q11EdgeS004G009082P00LogK)) = q11EdgeS004G009082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G009082P00LogUp_exact : rup (q11EdgeS004G009082P00LogArgument / pow2z q11EdgeS004G009082P00LogK) = q11EdgeS004G009082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G009082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G009082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G009082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P00LogArgument = N3.frac (30500559527816933758913838884216970598561) (7361583859325835640989132708864025000000) := rfl
  have hInt10 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29446335437303342563956530835456100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30500559527816933758913838884216970598561 : Int) * 1 * (29446335437303342563956530835456100000000 : Int) = (30500559527816933758913838884216970598561 : Int) * 7361583859325835640989132708864025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P00LogArgument / pow2z q11EdgeS004G009082P00LogK) = N3.frac (30500559527816933758913838884216970598561) (29446335437303342563956530835456100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (29446335437303342563956530835456100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1138875834853 : Int)-1) * 29446335437303342563956530835456100000000 < (30500559527816933758913838884216970598561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17906022904381081850658008291340953230335 rfl
  have hInt18 : (30500559527816933758913838884216970598561 : Int) * 1099511627776 ≤ (1138875834853 : Int) * 29446335437303342563956530835456100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11540312532922260713298522544115146769664 rfl
  have hBridge19 : (rup (q11EdgeS004G009082P00LogArgument / pow2z q11EdgeS004G009082P00LogK)) = N3.frac (1138875834853) 1099511627776 := root129_rup_cert (1138875834853 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G009082P00LogUp = N3.frac (1138875834853) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1138875834853 : Int) * 1099511627776 = (1138875834853 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G009082P00LogArgument / pow2z q11EdgeS004G009082P00LogK)) = q11EdgeS004G009082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G009082P00LogY_exact : logCoordinate q11EdgeS004G009082P00LogDown = q11EdgeS004G009082P00LogY := by
  have hBridge1 : q11EdgeS004G009082P00LogDown = N3.frac (284718958713) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((284718958713 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (9841051769 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G009082P00LogDown - (1 : Rat)) = N3.frac (9841051769) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((284718958713 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (559596865657 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G009082P00LogDown + (1 : Rat)) = N3.frac (559596865657) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9841051769 : Int) * 274877906944 * (559596865657 : Int) = (9841051769 : Int) * 274877906944 * (559596865657 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G009082P00LogDown - (1 : Rat)) / (q11EdgeS004G009082P00LogDown + (1 : Rat))) = N3.frac (9841051769) (559596865657) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G009082P00LogDown = ((q11EdgeS004G009082P00LogDown - (1 : Rat)) / (q11EdgeS004G009082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G009082P00LogDown = N3.frac (9841051769) (559596865657) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G009082P00LogY = N3.frac (9841051769) (559596865657) := rfl
  have hInt23 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9841051769 : Int) * 559596865657 = (9841051769 : Int) * 559596865657 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G009082P00LogDown = q11EdgeS004G009082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G009082P00LogH0 : Rat := ((10435199322610622434545192893459021405326535765454266475227242491910601870307958694014338974792984254105650630566289892012 : Rat) / 10434123482328115821131028650260605147291738479977118664598094937336413343859800278605882760484981782230154506470699457785)
def q11EdgeS004G009082P00LogH1 : Rat := ((11108739140202353762770427772019386479646283915070743294048324455820406967496852253018225269916707 : Rat) / 33320033198027430869252800628966416618261837139612818887209417296785260010458828153712591947259465)
def q11EdgeS004G009082P00LogH2 : Rat := ((21285351409845942785921020925563895176189731573462311449501205661686984032 : Rat) / 106403246444034896612728784155692099342034997657512113021898968022575685785)
def q11EdgeS004G009082P00LogH3 : Rat := ((9710481542074306058739554931003246399646835519375 : Rat) / 67957020249909441703180253598373616521244188966293)
def q11EdgeS004G009082P00LogH4 : Rat := ((3445506789283804808722388 : Rat) / 31001716553260712098123251)
def q11EdgeS004G009082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082P00LogP1 : Rat := ((96846299920138029361 : Rat) / 313148652053138506041649)
def q11EdgeS004G009082P00LogP2 : Rat := ((9379205808221327272186362954344498068321 : Rat) / 98062078282697607075296181238634367274522639201)
def q11EdgeS004G009082P00LogP3 : Rat := ((908341378715703268527032259160376283677978460076556081972881 : Rat) / 30708007631756102918536445643778383648494948818906814724934767106082449)
def q11EdgeS004G009082P00LogP4 : Rat := ((87969501592972680937567250320981366623090795778829522572061869679544900383759041 : Rat) / 9616171197121913670780029041548749384779750978243237774086411918264144303162720967882421918401)
def q11EdgeS004G009082P00LogP5 : Rat := ((8519520735098092396538471220995746989167660908315885879950646980109716487996384039068355635207202801 : Rat) / 3011291048290942516920931789397000042508438233759630206233216432131721022758961119366777131453097195448818039385483249)
def q11EdgeS004G009082P00LogP6 : Rat := ((825084060287144670858128193652655877751919212232252392187232993547906388016868012399844272287722077973558475225219440161 : Rat) / 942981732711991060546048779984945956459163242764519646006113179615857771954567276990174593171090362440667998813677222964971908462251985837601)
theorem q11EdgeS004G009082P00LogH6_exact : hsum (q11EdgeS004G009082P00LogY ^ 2) 6 0 = q11EdgeS004G009082P00LogH6 := by
  have hBridge1 : q11EdgeS004G009082P00LogY = N3.frac (9841051769) (559596865657) := rfl
  have hInt2 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9841051769 : Int) * (9841051769 : Int) * (313148652053138506041649 : Int) = (96846299920138029361 : Int) * 559596865657 * 559596865657 := rfl
  have hBridge6 : (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogY) = N3.frac (96846299920138029361) (313148652053138506041649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P00LogY ^ 2) = (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogY) := pow_two q11EdgeS004G009082P00LogY
  have hBridge8 : (q11EdgeS004G009082P00LogY ^ 2) = N3.frac (96846299920138029361) (313148652053138506041649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G009082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G009082P00LogH5_exact : hsum (q11EdgeS004G009082P00LogY ^ 2) 5 1 = q11EdgeS004G009082P00LogH5 := by
  have hBridge1 : q11EdgeS004G009082P00LogY = N3.frac (9841051769) (559596865657) := rfl
  have hInt2 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9841051769 : Int) * (9841051769 : Int) * (313148652053138506041649 : Int) = (96846299920138029361 : Int) * 559596865657 * 559596865657 := rfl
  have hBridge6 : (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogY) = N3.frac (96846299920138029361) (313148652053138506041649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P00LogY ^ 2) = (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogY) := pow_two q11EdgeS004G009082P00LogY
  have hBridge8 : (q11EdgeS004G009082P00LogY ^ 2) = N3.frac (96846299920138029361) (313148652053138506041649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96846299920138029361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 313148652053138506041649 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G009082P00LogY ^ 2) * q11EdgeS004G009082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082P00LogY ^ 2) * q11EdgeS004G009082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082P00LogY ^ 2) * q11EdgeS004G009082P00LogH6)) = q11EdgeS004G009082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P00LogY ^ 2) 5 0 q11EdgeS004G009082P00LogH6 q11EdgeS004G009082P00LogH5 q11EdgeS004G009082P00LogH6_exact hBridge32
theorem q11EdgeS004G009082P00LogH4_exact : hsum (q11EdgeS004G009082P00LogY ^ 2) 4 2 = q11EdgeS004G009082P00LogH4 := by
  have hBridge1 : q11EdgeS004G009082P00LogY = N3.frac (9841051769) (559596865657) := rfl
  have hInt2 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9841051769 : Int) * (9841051769 : Int) * (313148652053138506041649 : Int) = (96846299920138029361 : Int) * 559596865657 * 559596865657 := rfl
  have hBridge6 : (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogY) = N3.frac (96846299920138029361) (313148652053138506041649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P00LogY ^ 2) = (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogY) := pow_two q11EdgeS004G009082P00LogY
  have hBridge8 : (q11EdgeS004G009082P00LogY ^ 2) = N3.frac (96846299920138029361) (313148652053138506041649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P00LogH4 = N3.frac (3445506789283804808722388) (31001716553260712098123251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3444635172584523566458139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96846299920138029361 : Int) * (1 : Int) * (3444635172584523566458139 : Int) = (96846299920138029361 : Int) * 313148652053138506041649 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G009082P00LogY ^ 2) * q11EdgeS004G009082P00LogH5) = N3.frac (96846299920138029361) (3444635172584523566458139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3444635172584523566458139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31001716553260712098123251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3444635172584523566458139 + (96846299920138029361 : Int) * 9) * (31001716553260712098123251 : Int) = (3445506789283804808722388 : Int) * 9 * 3444635172584523566458139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082P00LogY ^ 2) * q11EdgeS004G009082P00LogH5)) = N3.frac (3445506789283804808722388) (31001716553260712098123251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31001716553260712098123251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31001716553260712098123251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3445506789283804808722388 : Int) * 31001716553260712098123251 = (3445506789283804808722388 : Int) * 31001716553260712098123251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082P00LogY ^ 2) * q11EdgeS004G009082P00LogH5)) = q11EdgeS004G009082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P00LogY ^ 2) 4 1 q11EdgeS004G009082P00LogH5 q11EdgeS004G009082P00LogH4 q11EdgeS004G009082P00LogH5_exact hBridge32
theorem q11EdgeS004G009082P00LogH3_exact : hsum (q11EdgeS004G009082P00LogY ^ 2) 3 3 = q11EdgeS004G009082P00LogH3 := by
  have hBridge1 : q11EdgeS004G009082P00LogY = N3.frac (9841051769) (559596865657) := rfl
  have hInt2 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9841051769 : Int) * (9841051769 : Int) * (313148652053138506041649 : Int) = (96846299920138029361 : Int) * 559596865657 * 559596865657 := rfl
  have hBridge6 : (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogY) = N3.frac (96846299920138029361) (313148652053138506041649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P00LogY ^ 2) = (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogY) := pow_two q11EdgeS004G009082P00LogY
  have hBridge8 : (q11EdgeS004G009082P00LogY ^ 2) = N3.frac (96846299920138029361) (313148652053138506041649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P00LogH3 = N3.frac (9710481542074306058739554931003246399646835519375) (67957020249909441703180253598373616521244188966293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P00LogH4 = N3.frac (3445506789283804808722388) (31001716553260712098123251) := rfl
  have hInt19 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31001716553260712098123251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9708145749987063100454321942624802360177741280899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96846299920138029361 : Int) * (3445506789283804808722388 : Int) * (9708145749987063100454321942624802360177741280899 : Int) = (333684583891851183604712625492005638442034068 : Int) * 313148652053138506041649 * 31001716553260712098123251 := rfl
  have hBridge23 : ((q11EdgeS004G009082P00LogY ^ 2) * q11EdgeS004G009082P00LogH4) = N3.frac (333684583891851183604712625492005638442034068) (9708145749987063100454321942624802360177741280899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9708145749987063100454321942624802360177741280899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67957020249909441703180253598373616521244188966293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9708145749987063100454321942624802360177741280899 + (333684583891851183604712625492005638442034068 : Int) * 7) * (67957020249909441703180253598373616521244188966293 : Int) = (9710481542074306058739554931003246399646835519375 : Int) * 7 * 9708145749987063100454321942624802360177741280899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082P00LogY ^ 2) * q11EdgeS004G009082P00LogH4)) = N3.frac (9710481542074306058739554931003246399646835519375) (67957020249909441703180253598373616521244188966293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67957020249909441703180253598373616521244188966293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67957020249909441703180253598373616521244188966293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9710481542074306058739554931003246399646835519375 : Int) * 67957020249909441703180253598373616521244188966293 = (9710481542074306058739554931003246399646835519375 : Int) * 67957020249909441703180253598373616521244188966293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082P00LogY ^ 2) * q11EdgeS004G009082P00LogH4)) = q11EdgeS004G009082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P00LogY ^ 2) 3 2 q11EdgeS004G009082P00LogH4 q11EdgeS004G009082P00LogH3 q11EdgeS004G009082P00LogH4_exact hBridge32
theorem q11EdgeS004G009082P00LogH2_exact : hsum (q11EdgeS004G009082P00LogY ^ 2) 2 4 = q11EdgeS004G009082P00LogH2 := by
  have hBridge1 : q11EdgeS004G009082P00LogY = N3.frac (9841051769) (559596865657) := rfl
  have hInt2 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9841051769 : Int) * (9841051769 : Int) * (313148652053138506041649 : Int) = (96846299920138029361 : Int) * 559596865657 * 559596865657 := rfl
  have hBridge6 : (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogY) = N3.frac (96846299920138029361) (313148652053138506041649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P00LogY ^ 2) = (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogY) := pow_two q11EdgeS004G009082P00LogY
  have hBridge8 : (q11EdgeS004G009082P00LogY ^ 2) = N3.frac (96846299920138029361) (313148652053138506041649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P00LogH2 = N3.frac (21285351409845942785921020925563895176189731573462311449501205661686984032) (106403246444034896612728784155692099342034997657512113021898968022575685785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P00LogH3 = N3.frac (9710481542074306058739554931003246399646835519375) (67957020249909441703180253598373616521244188966293) := rfl
  have hInt19 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67957020249909441703180253598373616521244188966293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21280649288806979322545756831138419868406999531502422604379793604515137157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96846299920138029361 : Int) * (9710481542074306058739554931003246399646835519375 : Int) * (21280649288806979322545756831138419868406999531502422604379793604515137157 : Int) = (940424207792692675052818885095061556546408391977769024282411434369375 : Int) * 313148652053138506041649 * 67957020249909441703180253598373616521244188966293 := rfl
  have hBridge23 : ((q11EdgeS004G009082P00LogY ^ 2) * q11EdgeS004G009082P00LogH3) = N3.frac (940424207792692675052818885095061556546408391977769024282411434369375) (21280649288806979322545756831138419868406999531502422604379793604515137157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21280649288806979322545756831138419868406999531502422604379793604515137157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (106403246444034896612728784155692099342034997657512113021898968022575685785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21280649288806979322545756831138419868406999531502422604379793604515137157 + (940424207792692675052818885095061556546408391977769024282411434369375 : Int) * 5) * (106403246444034896612728784155692099342034997657512113021898968022575685785 : Int) = (21285351409845942785921020925563895176189731573462311449501205661686984032 : Int) * 5 * 21280649288806979322545756831138419868406999531502422604379793604515137157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082P00LogY ^ 2) * q11EdgeS004G009082P00LogH3)) = N3.frac (21285351409845942785921020925563895176189731573462311449501205661686984032) (106403246444034896612728784155692099342034997657512113021898968022575685785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106403246444034896612728784155692099342034997657512113021898968022575685785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (106403246444034896612728784155692099342034997657512113021898968022575685785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21285351409845942785921020925563895176189731573462311449501205661686984032 : Int) * 106403246444034896612728784155692099342034997657512113021898968022575685785 = (21285351409845942785921020925563895176189731573462311449501205661686984032 : Int) * 106403246444034896612728784155692099342034997657512113021898968022575685785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082P00LogY ^ 2) * q11EdgeS004G009082P00LogH3)) = q11EdgeS004G009082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P00LogY ^ 2) 2 3 q11EdgeS004G009082P00LogH3 q11EdgeS004G009082P00LogH2 q11EdgeS004G009082P00LogH3_exact hBridge32
theorem q11EdgeS004G009082P00LogH1_exact : hsum (q11EdgeS004G009082P00LogY ^ 2) 1 5 = q11EdgeS004G009082P00LogH1 := by
  have hBridge1 : q11EdgeS004G009082P00LogY = N3.frac (9841051769) (559596865657) := rfl
  have hInt2 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9841051769 : Int) * (9841051769 : Int) * (313148652053138506041649 : Int) = (96846299920138029361 : Int) * 559596865657 * 559596865657 := rfl
  have hBridge6 : (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogY) = N3.frac (96846299920138029361) (313148652053138506041649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P00LogY ^ 2) = (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogY) := pow_two q11EdgeS004G009082P00LogY
  have hBridge8 : (q11EdgeS004G009082P00LogY ^ 2) = N3.frac (96846299920138029361) (313148652053138506041649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P00LogH1 = N3.frac (11108739140202353762770427772019386479646283915070743294048324455820406967496852253018225269916707) (33320033198027430869252800628966416618261837139612818887209417296785260010458828153712591947259465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P00LogH2 = N3.frac (21285351409845942785921020925563895176189731573462311449501205661686984032) (106403246444034896612728784155692099342034997657512113021898968022575685785) := rfl
  have hInt19 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (106403246444034896612728784155692099342034997657512113021898968022575685785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33320033198027430869252800628966416618261837139612818887209417296785260010458828153712591947259465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96846299920138029361 : Int) * (21285351409845942785921020925563895176189731573462311449501205661686984032 : Int) * (33320033198027430869252800628966416618261837139612818887209417296785260010458828153712591947259465 : Int) = (2061407526543473019494229030580940225671535199803664978518690225320297343909535114027954163552 : Int) * 313148652053138506041649 * 106403246444034896612728784155692099342034997657512113021898968022575685785 := rfl
  have hBridge23 : ((q11EdgeS004G009082P00LogY ^ 2) * q11EdgeS004G009082P00LogH2) = N3.frac (2061407526543473019494229030580940225671535199803664978518690225320297343909535114027954163552) (33320033198027430869252800628966416618261837139612818887209417296785260010458828153712591947259465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33320033198027430869252800628966416618261837139612818887209417296785260010458828153712591947259465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33320033198027430869252800628966416618261837139612818887209417296785260010458828153712591947259465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33320033198027430869252800628966416618261837139612818887209417296785260010458828153712591947259465 + (2061407526543473019494229030580940225671535199803664978518690225320297343909535114027954163552 : Int) * 3) * (33320033198027430869252800628966416618261837139612818887209417296785260010458828153712591947259465 : Int) = (11108739140202353762770427772019386479646283915070743294048324455820406967496852253018225269916707 : Int) * 3 * 33320033198027430869252800628966416618261837139612818887209417296785260010458828153712591947259465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082P00LogY ^ 2) * q11EdgeS004G009082P00LogH2)) = N3.frac (11108739140202353762770427772019386479646283915070743294048324455820406967496852253018225269916707) (33320033198027430869252800628966416618261837139612818887209417296785260010458828153712591947259465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33320033198027430869252800628966416618261837139612818887209417296785260010458828153712591947259465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33320033198027430869252800628966416618261837139612818887209417296785260010458828153712591947259465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11108739140202353762770427772019386479646283915070743294048324455820406967496852253018225269916707 : Int) * 33320033198027430869252800628966416618261837139612818887209417296785260010458828153712591947259465 = (11108739140202353762770427772019386479646283915070743294048324455820406967496852253018225269916707 : Int) * 33320033198027430869252800628966416618261837139612818887209417296785260010458828153712591947259465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082P00LogY ^ 2) * q11EdgeS004G009082P00LogH2)) = q11EdgeS004G009082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P00LogY ^ 2) 1 4 q11EdgeS004G009082P00LogH2 q11EdgeS004G009082P00LogH1 q11EdgeS004G009082P00LogH2_exact hBridge32
theorem q11EdgeS004G009082P00LogH0_exact : hsum (q11EdgeS004G009082P00LogY ^ 2) 0 6 = q11EdgeS004G009082P00LogH0 := by
  have hBridge1 : q11EdgeS004G009082P00LogY = N3.frac (9841051769) (559596865657) := rfl
  have hInt2 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9841051769 : Int) * (9841051769 : Int) * (313148652053138506041649 : Int) = (96846299920138029361 : Int) * 559596865657 * 559596865657 := rfl
  have hBridge6 : (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogY) = N3.frac (96846299920138029361) (313148652053138506041649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P00LogY ^ 2) = (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogY) := pow_two q11EdgeS004G009082P00LogY
  have hBridge8 : (q11EdgeS004G009082P00LogY ^ 2) = N3.frac (96846299920138029361) (313148652053138506041649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P00LogH0 = N3.frac (10435199322610622434545192893459021405326535765454266475227242491910601870307958694014338974792984254105650630566289892012) (10434123482328115821131028650260605147291738479977118664598094937336413343859800278605882760484981782230154506470699457785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P00LogH1 = N3.frac (11108739140202353762770427772019386479646283915070743294048324455820406967496852253018225269916707) (33320033198027430869252800628966416618261837139612818887209417296785260010458828153712591947259465) := rfl
  have hInt19 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33320033198027430869252800628966416618261837139612818887209417296785260010458828153712591947259465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10434123482328115821131028650260605147291738479977118664598094937336413343859800278605882760484981782230154506470699457785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96846299920138029361 : Int) * (11108739140202353762770427772019386479646283915070743294048324455820406967496852253018225269916707 : Int) * (10434123482328115821131028650260605147291738479977118664598094937336413343859800278605882760484981782230154506470699457785 : Int) = (1075840282506613414164243198416258034797285477147810629147554574188526448158415408456214308002471875496124095590434227 : Int) * 313148652053138506041649 * 33320033198027430869252800628966416618261837139612818887209417296785260010458828153712591947259465 := rfl
  have hBridge23 : ((q11EdgeS004G009082P00LogY ^ 2) * q11EdgeS004G009082P00LogH1) = N3.frac (1075840282506613414164243198416258034797285477147810629147554574188526448158415408456214308002471875496124095590434227) (10434123482328115821131028650260605147291738479977118664598094937336413343859800278605882760484981782230154506470699457785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10434123482328115821131028650260605147291738479977118664598094937336413343859800278605882760484981782230154506470699457785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10434123482328115821131028650260605147291738479977118664598094937336413343859800278605882760484981782230154506470699457785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10434123482328115821131028650260605147291738479977118664598094937336413343859800278605882760484981782230154506470699457785 + (1075840282506613414164243198416258034797285477147810629147554574188526448158415408456214308002471875496124095590434227 : Int) * 1) * (10434123482328115821131028650260605147291738479977118664598094937336413343859800278605882760484981782230154506470699457785 : Int) = (10435199322610622434545192893459021405326535765454266475227242491910601870307958694014338974792984254105650630566289892012 : Int) * 1 * 10434123482328115821131028650260605147291738479977118664598094937336413343859800278605882760484981782230154506470699457785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082P00LogY ^ 2) * q11EdgeS004G009082P00LogH1)) = N3.frac (10435199322610622434545192893459021405326535765454266475227242491910601870307958694014338974792984254105650630566289892012) (10434123482328115821131028650260605147291738479977118664598094937336413343859800278605882760484981782230154506470699457785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10434123482328115821131028650260605147291738479977118664598094937336413343859800278605882760484981782230154506470699457785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10434123482328115821131028650260605147291738479977118664598094937336413343859800278605882760484981782230154506470699457785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10435199322610622434545192893459021405326535765454266475227242491910601870307958694014338974792984254105650630566289892012 : Int) * 10434123482328115821131028650260605147291738479977118664598094937336413343859800278605882760484981782230154506470699457785 = (10435199322610622434545192893459021405326535765454266475227242491910601870307958694014338974792984254105650630566289892012 : Int) * 10434123482328115821131028650260605147291738479977118664598094937336413343859800278605882760484981782230154506470699457785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082P00LogY ^ 2) * q11EdgeS004G009082P00LogH1)) = q11EdgeS004G009082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P00LogY ^ 2) 0 5 q11EdgeS004G009082P00LogH1 q11EdgeS004G009082P00LogH0 q11EdgeS004G009082P00LogH1_exact hBridge32
theorem q11EdgeS004G009082P00LogP0_exact : (q11EdgeS004G009082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G009082P00LogP0 := by
  have hBridge1 : q11EdgeS004G009082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G009082P00LogP1_exact : (q11EdgeS004G009082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G009082P00LogP1 := by
  have hBridge1 : q11EdgeS004G009082P00LogP1 = N3.frac (96846299920138029361) (313148652053138506041649) := rfl
  have hBridge2 : q11EdgeS004G009082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082P00LogY = N3.frac (9841051769) (559596865657) := rfl
  have hInt4 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9841051769 : Int) * (9841051769 : Int) * (313148652053138506041649 : Int) = (96846299920138029361 : Int) * 559596865657 * 559596865657 := rfl
  have hBridge8 : (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogY) = N3.frac (96846299920138029361) (313148652053138506041649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P00LogY ^ 2) = (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogY) := pow_two q11EdgeS004G009082P00LogY
  have hBridge10 : (q11EdgeS004G009082P00LogY ^ 2) = N3.frac (96846299920138029361) (313148652053138506041649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (96846299920138029361 : Int) * (313148652053138506041649 : Int) = (96846299920138029361 : Int) * 1 * 313148652053138506041649 := rfl
  have hBridge15 : (q11EdgeS004G009082P00LogP0 * (q11EdgeS004G009082P00LogY ^ 2)) = N3.frac (96846299920138029361) (313148652053138506041649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96846299920138029361 : Int) * 313148652053138506041649 = (96846299920138029361 : Int) * 313148652053138506041649 := rfl
  have hBridge19 : (q11EdgeS004G009082P00LogP0 * (q11EdgeS004G009082P00LogY ^ 2)) = q11EdgeS004G009082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P00LogY ^ 2) 0 q11EdgeS004G009082P00LogP0 q11EdgeS004G009082P00LogP1 q11EdgeS004G009082P00LogP0_exact hBridge19
theorem q11EdgeS004G009082P00LogP2_exact : (q11EdgeS004G009082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G009082P00LogP2 := by
  have hBridge1 : q11EdgeS004G009082P00LogP2 = N3.frac (9379205808221327272186362954344498068321) (98062078282697607075296181238634367274522639201) := rfl
  have hBridge2 : q11EdgeS004G009082P00LogP1 = N3.frac (96846299920138029361) (313148652053138506041649) := rfl
  have hBridge3 : q11EdgeS004G009082P00LogY = N3.frac (9841051769) (559596865657) := rfl
  have hInt4 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9841051769 : Int) * (9841051769 : Int) * (313148652053138506041649 : Int) = (96846299920138029361 : Int) * 559596865657 * 559596865657 := rfl
  have hBridge8 : (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogY) = N3.frac (96846299920138029361) (313148652053138506041649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P00LogY ^ 2) = (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogY) := pow_two q11EdgeS004G009082P00LogY
  have hBridge10 : (q11EdgeS004G009082P00LogY ^ 2) = N3.frac (96846299920138029361) (313148652053138506041649) := hBridge9.trans hBridge8
  have hInt11 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (98062078282697607075296181238634367274522639201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96846299920138029361 : Int) * (96846299920138029361 : Int) * (98062078282697607075296181238634367274522639201 : Int) = (9379205808221327272186362954344498068321 : Int) * 313148652053138506041649 * 313148652053138506041649 := rfl
  have hBridge15 : (q11EdgeS004G009082P00LogP1 * (q11EdgeS004G009082P00LogY ^ 2)) = N3.frac (9379205808221327272186362954344498068321) (98062078282697607075296181238634367274522639201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (98062078282697607075296181238634367274522639201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (98062078282697607075296181238634367274522639201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9379205808221327272186362954344498068321 : Int) * 98062078282697607075296181238634367274522639201 = (9379205808221327272186362954344498068321 : Int) * 98062078282697607075296181238634367274522639201 := rfl
  have hBridge19 : (q11EdgeS004G009082P00LogP1 * (q11EdgeS004G009082P00LogY ^ 2)) = q11EdgeS004G009082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P00LogY ^ 2) 1 q11EdgeS004G009082P00LogP1 q11EdgeS004G009082P00LogP2 q11EdgeS004G009082P00LogP1_exact hBridge19
theorem q11EdgeS004G009082P00LogP3_exact : (q11EdgeS004G009082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G009082P00LogP3 := by
  have hBridge1 : q11EdgeS004G009082P00LogP3 = N3.frac (908341378715703268527032259160376283677978460076556081972881) (30708007631756102918536445643778383648494948818906814724934767106082449) := rfl
  have hBridge2 : q11EdgeS004G009082P00LogP2 = N3.frac (9379205808221327272186362954344498068321) (98062078282697607075296181238634367274522639201) := rfl
  have hBridge3 : q11EdgeS004G009082P00LogY = N3.frac (9841051769) (559596865657) := rfl
  have hInt4 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9841051769 : Int) * (9841051769 : Int) * (313148652053138506041649 : Int) = (96846299920138029361 : Int) * 559596865657 * 559596865657 := rfl
  have hBridge8 : (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogY) = N3.frac (96846299920138029361) (313148652053138506041649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P00LogY ^ 2) = (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogY) := pow_two q11EdgeS004G009082P00LogY
  have hBridge10 : (q11EdgeS004G009082P00LogY ^ 2) = N3.frac (96846299920138029361) (313148652053138506041649) := hBridge9.trans hBridge8
  have hInt11 : (98062078282697607075296181238634367274522639201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30708007631756102918536445643778383648494948818906814724934767106082449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9379205808221327272186362954344498068321 : Int) * (96846299920138029361 : Int) * (30708007631756102918536445643778383648494948818906814724934767106082449 : Int) = (908341378715703268527032259160376283677978460076556081972881 : Int) * 98062078282697607075296181238634367274522639201 * 313148652053138506041649 := rfl
  have hBridge15 : (q11EdgeS004G009082P00LogP2 * (q11EdgeS004G009082P00LogY ^ 2)) = N3.frac (908341378715703268527032259160376283677978460076556081972881) (30708007631756102918536445643778383648494948818906814724934767106082449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30708007631756102918536445643778383648494948818906814724934767106082449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30708007631756102918536445643778383648494948818906814724934767106082449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (908341378715703268527032259160376283677978460076556081972881 : Int) * 30708007631756102918536445643778383648494948818906814724934767106082449 = (908341378715703268527032259160376283677978460076556081972881 : Int) * 30708007631756102918536445643778383648494948818906814724934767106082449 := rfl
  have hBridge19 : (q11EdgeS004G009082P00LogP2 * (q11EdgeS004G009082P00LogY ^ 2)) = q11EdgeS004G009082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P00LogY ^ 2) 2 q11EdgeS004G009082P00LogP2 q11EdgeS004G009082P00LogP3 q11EdgeS004G009082P00LogP2_exact hBridge19
theorem q11EdgeS004G009082P00LogP4_exact : (q11EdgeS004G009082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G009082P00LogP4 := by
  have hBridge1 : q11EdgeS004G009082P00LogP4 = N3.frac (87969501592972680937567250320981366623090795778829522572061869679544900383759041) (9616171197121913670780029041548749384779750978243237774086411918264144303162720967882421918401) := rfl
  have hBridge2 : q11EdgeS004G009082P00LogP3 = N3.frac (908341378715703268527032259160376283677978460076556081972881) (30708007631756102918536445643778383648494948818906814724934767106082449) := rfl
  have hBridge3 : q11EdgeS004G009082P00LogY = N3.frac (9841051769) (559596865657) := rfl
  have hInt4 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9841051769 : Int) * (9841051769 : Int) * (313148652053138506041649 : Int) = (96846299920138029361 : Int) * 559596865657 * 559596865657 := rfl
  have hBridge8 : (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogY) = N3.frac (96846299920138029361) (313148652053138506041649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P00LogY ^ 2) = (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogY) := pow_two q11EdgeS004G009082P00LogY
  have hBridge10 : (q11EdgeS004G009082P00LogY ^ 2) = N3.frac (96846299920138029361) (313148652053138506041649) := hBridge9.trans hBridge8
  have hInt11 : (30708007631756102918536445643778383648494948818906814724934767106082449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9616171197121913670780029041548749384779750978243237774086411918264144303162720967882421918401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (908341378715703268527032259160376283677978460076556081972881 : Int) * (96846299920138029361 : Int) * (9616171197121913670780029041548749384779750978243237774086411918264144303162720967882421918401 : Int) = (87969501592972680937567250320981366623090795778829522572061869679544900383759041 : Int) * 30708007631756102918536445643778383648494948818906814724934767106082449 * 313148652053138506041649 := rfl
  have hBridge15 : (q11EdgeS004G009082P00LogP3 * (q11EdgeS004G009082P00LogY ^ 2)) = N3.frac (87969501592972680937567250320981366623090795778829522572061869679544900383759041) (9616171197121913670780029041548749384779750978243237774086411918264144303162720967882421918401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9616171197121913670780029041548749384779750978243237774086411918264144303162720967882421918401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9616171197121913670780029041548749384779750978243237774086411918264144303162720967882421918401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87969501592972680937567250320981366623090795778829522572061869679544900383759041 : Int) * 9616171197121913670780029041548749384779750978243237774086411918264144303162720967882421918401 = (87969501592972680937567250320981366623090795778829522572061869679544900383759041 : Int) * 9616171197121913670780029041548749384779750978243237774086411918264144303162720967882421918401 := rfl
  have hBridge19 : (q11EdgeS004G009082P00LogP3 * (q11EdgeS004G009082P00LogY ^ 2)) = q11EdgeS004G009082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P00LogY ^ 2) 3 q11EdgeS004G009082P00LogP3 q11EdgeS004G009082P00LogP4 q11EdgeS004G009082P00LogP3_exact hBridge19
theorem q11EdgeS004G009082P00LogP5_exact : (q11EdgeS004G009082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G009082P00LogP5 := by
  have hBridge1 : q11EdgeS004G009082P00LogP5 = N3.frac (8519520735098092396538471220995746989167660908315885879950646980109716487996384039068355635207202801) (3011291048290942516920931789397000042508438233759630206233216432131721022758961119366777131453097195448818039385483249) := rfl
  have hBridge2 : q11EdgeS004G009082P00LogP4 = N3.frac (87969501592972680937567250320981366623090795778829522572061869679544900383759041) (9616171197121913670780029041548749384779750978243237774086411918264144303162720967882421918401) := rfl
  have hBridge3 : q11EdgeS004G009082P00LogY = N3.frac (9841051769) (559596865657) := rfl
  have hInt4 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9841051769 : Int) * (9841051769 : Int) * (313148652053138506041649 : Int) = (96846299920138029361 : Int) * 559596865657 * 559596865657 := rfl
  have hBridge8 : (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogY) = N3.frac (96846299920138029361) (313148652053138506041649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P00LogY ^ 2) = (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogY) := pow_two q11EdgeS004G009082P00LogY
  have hBridge10 : (q11EdgeS004G009082P00LogY ^ 2) = N3.frac (96846299920138029361) (313148652053138506041649) := hBridge9.trans hBridge8
  have hInt11 : (9616171197121913670780029041548749384779750978243237774086411918264144303162720967882421918401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3011291048290942516920931789397000042508438233759630206233216432131721022758961119366777131453097195448818039385483249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87969501592972680937567250320981366623090795778829522572061869679544900383759041 : Int) * (96846299920138029361 : Int) * (3011291048290942516920931789397000042508438233759630206233216432131721022758961119366777131453097195448818039385483249 : Int) = (8519520735098092396538471220995746989167660908315885879950646980109716487996384039068355635207202801 : Int) * 9616171197121913670780029041548749384779750978243237774086411918264144303162720967882421918401 * 313148652053138506041649 := rfl
  have hBridge15 : (q11EdgeS004G009082P00LogP4 * (q11EdgeS004G009082P00LogY ^ 2)) = N3.frac (8519520735098092396538471220995746989167660908315885879950646980109716487996384039068355635207202801) (3011291048290942516920931789397000042508438233759630206233216432131721022758961119366777131453097195448818039385483249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3011291048290942516920931789397000042508438233759630206233216432131721022758961119366777131453097195448818039385483249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3011291048290942516920931789397000042508438233759630206233216432131721022758961119366777131453097195448818039385483249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8519520735098092396538471220995746989167660908315885879950646980109716487996384039068355635207202801 : Int) * 3011291048290942516920931789397000042508438233759630206233216432131721022758961119366777131453097195448818039385483249 = (8519520735098092396538471220995746989167660908315885879950646980109716487996384039068355635207202801 : Int) * 3011291048290942516920931789397000042508438233759630206233216432131721022758961119366777131453097195448818039385483249 := rfl
  have hBridge19 : (q11EdgeS004G009082P00LogP4 * (q11EdgeS004G009082P00LogY ^ 2)) = q11EdgeS004G009082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P00LogY ^ 2) 4 q11EdgeS004G009082P00LogP4 q11EdgeS004G009082P00LogP5 q11EdgeS004G009082P00LogP4_exact hBridge19
theorem q11EdgeS004G009082P00LogP6_exact : (q11EdgeS004G009082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G009082P00LogP6 := by
  have hBridge1 : q11EdgeS004G009082P00LogP6 = N3.frac (825084060287144670858128193652655877751919212232252392187232993547906388016868012399844272287722077973558475225219440161) (942981732711991060546048779984945956459163242764519646006113179615857771954567276990174593171090362440667998813677222964971908462251985837601) := rfl
  have hBridge2 : q11EdgeS004G009082P00LogP5 = N3.frac (8519520735098092396538471220995746989167660908315885879950646980109716487996384039068355635207202801) (3011291048290942516920931789397000042508438233759630206233216432131721022758961119366777131453097195448818039385483249) := rfl
  have hBridge3 : q11EdgeS004G009082P00LogY = N3.frac (9841051769) (559596865657) := rfl
  have hInt4 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9841051769 : Int) * (9841051769 : Int) * (313148652053138506041649 : Int) = (96846299920138029361 : Int) * 559596865657 * 559596865657 := rfl
  have hBridge8 : (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogY) = N3.frac (96846299920138029361) (313148652053138506041649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P00LogY ^ 2) = (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogY) := pow_two q11EdgeS004G009082P00LogY
  have hBridge10 : (q11EdgeS004G009082P00LogY ^ 2) = N3.frac (96846299920138029361) (313148652053138506041649) := hBridge9.trans hBridge8
  have hInt11 : (3011291048290942516920931789397000042508438233759630206233216432131721022758961119366777131453097195448818039385483249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (942981732711991060546048779984945956459163242764519646006113179615857771954567276990174593171090362440667998813677222964971908462251985837601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8519520735098092396538471220995746989167660908315885879950646980109716487996384039068355635207202801 : Int) * (96846299920138029361 : Int) * (942981732711991060546048779984945956459163242764519646006113179615857771954567276990174593171090362440667998813677222964971908462251985837601 : Int) = (825084060287144670858128193652655877751919212232252392187232993547906388016868012399844272287722077973558475225219440161 : Int) * 3011291048290942516920931789397000042508438233759630206233216432131721022758961119366777131453097195448818039385483249 * 313148652053138506041649 := rfl
  have hBridge15 : (q11EdgeS004G009082P00LogP5 * (q11EdgeS004G009082P00LogY ^ 2)) = N3.frac (825084060287144670858128193652655877751919212232252392187232993547906388016868012399844272287722077973558475225219440161) (942981732711991060546048779984945956459163242764519646006113179615857771954567276990174593171090362440667998813677222964971908462251985837601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (942981732711991060546048779984945956459163242764519646006113179615857771954567276990174593171090362440667998813677222964971908462251985837601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (942981732711991060546048779984945956459163242764519646006113179615857771954567276990174593171090362440667998813677222964971908462251985837601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (825084060287144670858128193652655877751919212232252392187232993547906388016868012399844272287722077973558475225219440161 : Int) * 942981732711991060546048779984945956459163242764519646006113179615857771954567276990174593171090362440667998813677222964971908462251985837601 = (825084060287144670858128193652655877751919212232252392187232993547906388016868012399844272287722077973558475225219440161 : Int) * 942981732711991060546048779984945956459163242764519646006113179615857771954567276990174593171090362440667998813677222964971908462251985837601 := rfl
  have hBridge19 : (q11EdgeS004G009082P00LogP5 * (q11EdgeS004G009082P00LogY ^ 2)) = q11EdgeS004G009082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P00LogY ^ 2) 5 q11EdgeS004G009082P00LogP5 q11EdgeS004G009082P00LogP6 q11EdgeS004G009082P00LogP5_exact hBridge19
def q11EdgeS004G009082P00LogPositive : QI := ⟨((48841334575 : Rat) / 34359738368), ((781461353201 : Rat) / 549755813888)⟩
theorem q11EdgeS004G009082P00LogPositive_exact : logPos q11EdgeS004G009082P00LogArgument q11EdgeS004G009082P00LogK = q11EdgeS004G009082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G009082P00LogArgument q11EdgeS004G009082P00LogK q11EdgeS004G009082P00LogDown q11EdgeS004G009082P00LogUp q11EdgeS004G009082P00LogY q11EdgeS004G009082P00LogH0 q11EdgeS004G009082P00LogP6 q11EdgeS004G009082P00LogPositive
    q11EdgeS004G009082P00LogDown_exact q11EdgeS004G009082P00LogUp_exact q11EdgeS004G009082P00LogY_exact q11EdgeS004G009082P00LogH0_exact q11EdgeS004G009082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P00LogDown = N3.frac (284718958713) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G009082P00LogUp = N3.frac (1138875834853) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G009082P00LogY = N3.frac (9841051769) (559596865657) := rfl
  have hBridge7 : q11EdgeS004G009082P00LogH0 = N3.frac (10435199322610622434545192893459021405326535765454266475227242491910601870307958694014338974792984254105650630566289892012) (10434123482328115821131028650260605147291738479977118664598094937336413343859800278605882760484981782230154506470699457785) := rfl
  have hBridge8 : q11EdgeS004G009082P00LogP6 = N3.frac (825084060287144670858128193652655877751919212232252392187232993547906388016868012399844272287722077973558475225219440161) (942981732711991060546048779984945956459163242764519646006113179615857771954567276990174593171090362440667998813677222964971908462251985837601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (284718958713 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284718958712 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G009082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (559596865657 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 559596865656 rfl
  have hInt15 : (0 : Int) * 559596865657 ≤ (9841051769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9841051769 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G009082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10434123482328115821131028650260605147291738479977118664598094937336413343859800278605882760484981782230154506470699457785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5838902796588915642751396481394101896648537675565733057787047374546776731398134802349867346369006658556740201211837141684935387789745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9841051769 : Int) * (10435199322610622434545192893459021405326535765454266475227242491910601870307958694014338974792984254105650630566289892012 : Int) * (5838902796588915642751396481394101896648537675565733057787047374546776731398134802349867346369006658556740201211837141684935387789745 : Int) = (102693336753644867607672057234621131129897570817265478184632449402008796725648845480508740279252144102655558650830352613551511569228 : Int) * 559596865657 * 10434123482328115821131028650260605147291738479977118664598094937336413343859800278605882760484981782230154506470699457785 := rfl
  have hBridge21 : (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogH0) = N3.frac (102693336753644867607672057234621131129897570817265478184632449402008796725648845480508740279252144102655558650830352613551511569228) (5838902796588915642751396481394101896648537675565733057787047374546776731398134802349867346369006658556740201211837141684935387789745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5838902796588915642751396481394101896648537675565733057787047374546776731398134802349867346369006658556740201211837141684935387789745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5838902796588915642751396481394101896648537675565733057787047374546776731398134802349867346369006658556740201211837141684935387789745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (102693336753644867607672057234621131129897570817265478184632449402008796725648845480508740279252144102655558650830352613551511569228 : Int) * (5838902796588915642751396481394101896648537675565733057787047374546776731398134802349867346369006658556740201211837141684935387789745 : Int) = (205386673507289735215344114469242262259795141634530956369264898804017593451297690961017480558504288205311117301660705227103023138456 : Int) * 1 * 5838902796588915642751396481394101896648537675565733057787047374546776731398134802349867346369006658556740201211837141684935387789745 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogH0)) = N3.frac (205386673507289735215344114469242262259795141634530956369264898804017593451297690961017480558504288205311117301660705227103023138456) (5838902796588915642751396481394101896648537675565733057787047374546776731398134802349867346369006658556740201211837141684935387789745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (942981732711991060546048779984945956459163242764519646006113179615857771954567276990174593171090362440667998813677222964971908462251985837601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (527689621997437143781372212195404552879083744567929377632220113574232272479279326809439039123737283166917928765476368313690220276529725974445473416168857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9841051769 : Int) * (825084060287144670858128193652655877751919212232252392187232993547906388016868012399844272287722077973558475225219440161 : Int) * (527689621997437143781372212195404552879083744567929377632220113574232272479279326809439039123737283166917928765476368313690220276529725974445473416168857 : Int) = (8119694951062507711107305208174243697298772306683293842988651030369789746039799355267001411121605032422043567840088445009598694809 : Int) * 559596865657 * 942981732711991060546048779984945956459163242764519646006113179615857771954567276990174593171090362440667998813677222964971908462251985837601 := rfl
  have hBridge31 : (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogP6) = N3.frac (8119694951062507711107305208174243697298772306683293842988651030369789746039799355267001411121605032422043567840088445009598694809) (527689621997437143781372212195404552879083744567929377632220113574232272479279326809439039123737283166917928765476368313690220276529725974445473416168857) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (559596865657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (9841051769 : Int) * (9841051769 : Int) * (313148652053138506041649 : Int) = (96846299920138029361 : Int) * 559596865657 * 559596865657 := rfl
  have hBridge36 : (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogY) = N3.frac (96846299920138029361) (313148652053138506041649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G009082P00LogY ^ 2) = (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogY) := pow_two q11EdgeS004G009082P00LogY
  have hBridge38 : (q11EdgeS004G009082P00LogY ^ 2) = N3.frac (96846299920138029361) (313148652053138506041649) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 313148652053138506041649 - (96846299920138029361 : Int) * 1) * (313148652053138506041649 : Int) = (313051805753218368012288 : Int) * 1 * 313148652053138506041649 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G009082P00LogY ^ 2)) = N3.frac (313051805753218368012288) (313148652053138506041649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (527689621997437143781372212195404552879083744567929377632220113574232272479279326809439039123737283166917928765476368313690220276529725974445473416168857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (313148652053138506041649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (527526425422706124209277714187138527548191955361917480972743621266880448919215417296234476431967578244743234053925612741017772637852089614195769720438784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (313051805753218368012288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (8119694951062507711107305208174243697298772306683293842988651030369789746039799355267001411121605032422043567840088445009598694809 : Int) * 313148652053138506041649 * (527526425422706124209277714187138527548191955361917480972743621266880448919215417296234476431967578244743234053925612741017772637852089614195769720438784 : Int) = (8119694951062507711107305208174243697298772306683293842988651030369789746039799355267001411121605032422043567840088445009598694809 : Int) * 527689621997437143781372212195404552879083744567929377632220113574232272479279326809439039123737283166917928765476368313690220276529725974445473416168857 * (313051805753218368012288 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogP6) / ((1 : Rat) - (q11EdgeS004G009082P00LogY ^ 2))) = N3.frac (8119694951062507711107305208174243697298772306683293842988651030369789746039799355267001411121605032422043567840088445009598694809) (527526425422706124209277714187138527548191955361917480972743621266880448919215417296234476431967578244743234053925612741017772637852089614195769720438784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (527526425422706124209277714187138527548191955361917480972743621266880448919215417296234476431967578244743234053925612741017772637852089614195769720438784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (263763212711353062104638857093569263774095977680958740486371810633440224459607708648117238215983789122371617026962806370508886318926044807097884860219392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (8119694951062507711107305208174243697298772306683293842988651030369789746039799355267001411121605032422043567840088445009598694809 : Int) * (263763212711353062104638857093569263774095977680958740486371810633440224459607708648117238215983789122371617026962806370508886318926044807097884860219392 : Int) = (8119694951062507711107305208174243697298772306683293842988651030369789746039799355267001411121605032422043567840088445009598694809 : Int) * 1 * 527526425422706124209277714187138527548191955361917480972743621266880448919215417296234476431967578244743234053925612741017772637852089614195769720438784 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogP6) / ((1 : Rat) - (q11EdgeS004G009082P00LogY ^ 2)))) = N3.frac (8119694951062507711107305208174243697298772306683293842988651030369789746039799355267001411121605032422043567840088445009598694809) (263763212711353062104638857093569263774095977680958740486371810633440224459607708648117238215983789122371617026962806370508886318926044807097884860219392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G009082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G009082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G009082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G009082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1138875834853 : Int) * 274877906944 - (284718958713 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS004G009082P00LogUp - q11EdgeS004G009082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1138875834852 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (284718958713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1138875834852 : Int) = (1 : Int) * 1099511627776 * (284718958713 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G009082P00LogUp - q11EdgeS004G009082P00LogDown) / q11EdgeS004G009082P00LogDown) = N3.frac (1) (1138875834852) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5838902796588915642751396481394101896648537675565733057787047374546776731398134802349867346369006658556740201211837141684935387789745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (263763212711353062104638857093569263774095977680958740486371810633440224459607708648117238215983789122371617026962806370508886318926044807097884860219392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2072425242732059773679305305735187072510754110350390103821492797834173192182631996520921157411301200247205562354707764339712678220133209198626238187438080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((205386673507289735215344114469242262259795141634530956369264898804017593451297690961017480558504288205311117301660705227103023138456 : Int) * 263763212711353062104638857093569263774095977680958740486371810633440224459607708648117238215983789122371617026962806370508886318926044807097884860219392 - (8119694951062507711107305208174243697298772306683293842988651030369789746039799355267001411121605032422043567840088445009598694809 : Int) * 5838902796588915642751396481394101896648537675565733057787047374546776731398134802349867346369006658556740201211837141684935387789745) * (2072425242732059773679305305735187072510754110350390103821492797834173192182631996520921157411301200247205562354707764339712678220133209198626238187438080 : Int) = (72898717708734407367021169105241771802186242458477161253844631183669798734768504597750506506357827738841458982065226695831241091627776759864843298388119 : Int) * 5838902796588915642751396481394101896648537675565733057787047374546776731398134802349867346369006658556740201211837141684935387789745 * 263763212711353062104638857093569263774095977680958740486371810633440224459607708648117238215983789122371617026962806370508886318926044807097884860219392 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogP6) / ((1 : Rat) - (q11EdgeS004G009082P00LogY ^ 2))))) = N3.frac (72898717708734407367021169105241771802186242458477161253844631183669798734768504597750506506357827738841458982065226695831241091627776759864843298388119) (2072425242732059773679305305735187072510754110350390103821492797834173192182631996520921157411301200247205562354707764339712678220133209198626238187438080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G009082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2072425242732059773679305305735187072510754110350390103821492797834173192182631996520921157411301200247205562354707764339712678220133209198626238187438080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (197641872666555383079462557385939318896365557704009065992497710975091284960044097568599811307077522301407390819044853624316470930112191123831390208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((72898717708734407367021169105241771802186242458477161253844631183669798734768504597750506506357827738841458982065226695831241091627776759864843298388119 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2072425242732059773679305305735187072510754110350390103821492797834173192182631996520921157411301200247205562354707764339712678220133209198626238187438080) * (197641872666555383079462557385939318896365557704009065992497710975091284960044097568599811307077522301407390819044853624316470930112191123831390208000000000000000000000 : Int) = (280941977076598115002815975566978689944053070540129264520807460932137049480145797961843880344488164129623295063498965344696493468124270604545689618398100973093825711847 : Int) * 2072425242732059773679305305735187072510754110350390103821492797834173192182631996520921157411301200247205562354707764339712678220133209198626238187438080 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogP6) / ((1 : Rat) - (q11EdgeS004G009082P00LogY ^ 2))))) + ((q11EdgeS004G009082P00LogK : Rat) * L2.lo)) = N3.frac (280941977076598115002815975566978689944053070540129264520807460932137049480145797961843880344488164129623295063498965344696493468124270604545689618398100973093825711847) (197641872666555383079462557385939318896365557704009065992497710975091284960044097568599811307077522301407390819044853624316470930112191123831390208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5838902796588915642751396481394101896648537675565733057787047374546776731398134802349867346369006658556740201211837141684935387789745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (263763212711353062104638857093569263774095977680958740486371810633440224459607708648117238215983789122371617026962806370508886318926044807097884860219392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (14506976699124418415755137140146309507575278772452730726750449584839212345278423975646448101879108401730438936482954350377988747540932464390383667312066560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((205386673507289735215344114469242262259795141634530956369264898804017593451297690961017480558504288205311117301660705227103023138456 : Int) * 263763212711353062104638857093569263774095977680958740486371810633440224459607708648117238215983789122371617026962806370508886318926044807097884860219392 + (8119694951062507711107305208174243697298772306683293842988651030369789746039799355267001411121605032422043567840088445009598694809 : Int) * 5838902796588915642751396481394101896648537675565733057787047374546776731398134802349867346369006658556740201211837141684935387789745) * (14506976699124418415755137140146309507575278772452730726750449584839212345278423975646448101879108401730438936482954350377988747540932464390383667312066560 : Int) = (510291023961140851570041350181309278463525500782239295583615283239423753466108283797594222416569172100969583029679963424385112433856847048004958945145823 : Int) * 5838902796588915642751396481394101896648537675565733057787047374546776731398134802349867346369006658556740201211837141684935387789745 * 263763212711353062104638857093569263774095977680958740486371810633440224459607708648117238215983789122371617026962806370508886318926044807097884860219392 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogP6) / ((1 : Rat) - (q11EdgeS004G009082P00LogY ^ 2))))) = N3.frac (510291023961140851570041350181309278463525500782239295583615283239423753466108283797594222416569172100969583029679963424385112433856847048004958945145823) (14506976699124418415755137140146309507575278772452730726750449584839212345278423975646448101879108401730438936482954350377988747540932464390383667312066560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (14506976699124418415755137140146309507575278772452730726750449584839212345278423975646448101879108401730438936482954350377988747540932464390383667312066560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1138875834852 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (14506976699124418415755137140146309507575278772452730726750449584839212345278423975646448101879108401730438936482954350377988747540932464390383667312066560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((510291023961140851570041350181309278463525500782239295583615283239423753466108283797594222416569172100969583029679963424385112433856847048004958945145823 : Int) * 1138875834852 + (1 : Int) * 14506976699124418415755137140146309507575278772452730726750449584839212345278423975646448101879108401730438936482954350377988747540932464390383667312066560) * (14506976699124418415755137140146309507575278772452730726750449584839212345278423975646448101879108401730438936482954350377988747540932464390383667312066560 : Int) = (510291023973878830773024122519960741242404048151583824509471121604610519996181207674962484172247701219747075319969455601946153750232677309048784976475103 : Int) * 14506976699124418415755137140146309507575278772452730726750449584839212345278423975646448101879108401730438936482954350377988747540932464390383667312066560 * 1138875834852 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogP6) / ((1 : Rat) - (q11EdgeS004G009082P00LogY ^ 2))))) + ((q11EdgeS004G009082P00LogUp - q11EdgeS004G009082P00LogDown) / q11EdgeS004G009082P00LogDown)) = N3.frac (510291023973878830773024122519960741242404048151583824509471121604610519996181207674962484172247701219747075319969455601946153750232677309048784976475103) (14506976699124418415755137140146309507575278772452730726750449584839212345278423975646448101879108401730438936482954350377988747540932464390383667312066560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G009082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (14506976699124418415755137140146309507575278772452730726750449584839212345278423975646448101879108401730438936482954350377988747540932464390383667312066560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1383493108665887681556237901701575232274558903928063461947483976825638994720308682980198679149542656109851735733313975370215296510785337866819731456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((510291023973878830773024122519960741242404048151583824509471121604610519996181207674962484172247701219747075319969455601946153750232677309048784976475103 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 14506976699124418415755137140146309507575278772452730726750449584839212345278423975646448101879108401730438936482954350377988747540932464390383667312066560) * (1383493108665887681556237901701575232274558903928063461947483976825638994720308682980198679149542656109851735733313975370215296510785337866819731456000000000000000000000 : Int) = (1966593839537401593383444156638139195493019876465854375070535998503702650642856387301929089607757686455347165657474084997579695455554524500942033004182685255639931164591 : Int) * 14506976699124418415755137140146309507575278772452730726750449584839212345278423975646448101879108401730438936482954350377988747540932464390383667312066560 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogP6) / ((1 : Rat) - (q11EdgeS004G009082P00LogY ^ 2))))) + ((q11EdgeS004G009082P00LogUp - q11EdgeS004G009082P00LogDown) / q11EdgeS004G009082P00LogDown)) + ((q11EdgeS004G009082P00LogK : Rat) * L2.hi)) = N3.frac (1966593839537401593383444156638139195493019876465854375070535998503702650642856387301929089607757686455347165657474084997579695455554524500942033004182685255639931164591) (1383493108665887681556237901701575232274558903928063461947483976825638994720308682980198679149542656109851735733313975370215296510785337866819731456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (197641872666555383079462557385939318896365557704009065992497710975091284960044097568599811307077522301407390819044853624316470930112191123831390208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1562922706400 : Int) * 197641872666555383079462557385939318896365557704009065992497710975091284960044097568599811307077522301407390819044853624316470930112191123831390208000000000000000000000 ≤ (280941977076598115002815975566978689944053070540129264520807460932137049480145797961843880344488164129623295063498965344696493468124270604545689618398100973093825711847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121147175277053672328594299009475390013259611595971458384879467427224075571711269365430341805967629092397378730506865628797334964124856127541347313601887208136897462272 rfl
  have hInt114 : (280941977076598115002815975566978689944053070540129264520807460932137049480145797961843880344488164129623295063498965344696493468124270604545689618398100973093825711847 : Int) * 1099511627776 < ((1562922706400 : Int)+1) * 197641872666555383079462557385939318896365557704009065992497710975091284960044097568599811307077522301407390819044853624316470930112191123831390208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76494697389501710750868258376463928883105946108037607607618243547867209388332828203169469501109893209010012088537987995519135965987334996290042894398112791863102537727 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogP6) / ((1 : Rat) - (q11EdgeS004G009082P00LogY ^ 2))))) + ((q11EdgeS004G009082P00LogK : Rat) * L2.lo))) = N3.frac (1562922706400) 1099511627776 := root129_rdn_cert (1562922706400 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1383493108665887681556237901701575232274558903928063461947483976825638994720308682980198679149542656109851735733313975370215296510785337866819731456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1562922706402 : Int)-1) * 1383493108665887681556237901701575232274558903928063461947483976825638994720308682980198679149542656109851735733313975370215296510785337866819731456000000000000000000000 < (1966593839537401593383444156638139195493019876465854375070535998503702650642856387301929089607757686455347165657474084997579695455554524500942033004182685255639931164591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800211049484163183156577568733561993152882254533135338701539256947082386990704190462762103291076480078737693931884821937792749993365967848067432047335399324041783279615 rfl
  have hInt118 : (1966593839537401593383444156638139195493019876465854375070535998503702650642856387301929089607757686455347165657474084997579695455554524500942033004182685255639931164591 : Int) * 1099511627776 ≤ (1562922706402 : Int) * 1383493108665887681556237901701575232274558903928063461947483976825638994720308682980198679149542656109851735733313975370215296510785337866819731456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 583282059181724498399660332968013239121676649394928123245944719878556607729604492517436575858466176031114041801429153432422546517419370018752299408664600675958216720384 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogP6) / ((1 : Rat) - (q11EdgeS004G009082P00LogY ^ 2))))) + ((q11EdgeS004G009082P00LogUp - q11EdgeS004G009082P00LogDown) / q11EdgeS004G009082P00LogDown)) + ((q11EdgeS004G009082P00LogK : Rat) * L2.hi))) = N3.frac (1562922706402) 1099511627776 := root129_rup_cert (1562922706402 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G009082P00LogPositive.lo = N3.frac (48841334575) (34359738368) := rfl
  have hBridge121 : q11EdgeS004G009082P00LogPositive.hi = N3.frac (781461353201) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1562922706400 : Int) * 34359738368 = (48841334575 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogH0)) - ((2 : Rat) * ((q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogP6) / ((1 : Rat) - (q11EdgeS004G009082P00LogY ^ 2))))) + ((q11EdgeS004G009082P00LogK : Rat) * L2.lo))) = q11EdgeS004G009082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1562922706402 : Int) * 549755813888 = (781461353201 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogH0)) + ((2 : Rat) * ((q11EdgeS004G009082P00LogY * q11EdgeS004G009082P00LogP6) / ((1 : Rat) - (q11EdgeS004G009082P00LogY ^ 2))))) + ((q11EdgeS004G009082P00LogUp - q11EdgeS004G009082P00LogDown) / q11EdgeS004G009082P00LogDown)) + ((q11EdgeS004G009082P00LogK : Rat) * L2.hi))) = q11EdgeS004G009082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G009082P00LogValue : QI := ⟨((48841334575 : Rat) / 34359738368), ((781461353201 : Rat) / 549755813888)⟩
theorem q11EdgeS004G009082P00LogValue_exact : logI q11EdgeS004G009082P00LogArgument = q11EdgeS004G009082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G009082P00LogArgument q11EdgeS004G009082P00LogK q11EdgeS004G009082P00LogPositive q11EdgeS004G009082P00LogValue q11EdgeS004G009082P00LogK_exact q11EdgeS004G009082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P00LogArgument = N3.frac (30500559527816933758913838884216970598561) (7361583859325835640989132708864025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7361583859325835640989132708864025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7361583859325835640989132708864024999999 rfl
  have hInt7 : (0 : Int) * 7361583859325835640989132708864025000000 < (30500559527816933758913838884216970598561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30500559527816933758913838884216970598560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G009082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082P00LogPositive.lo = N3.frac (48841334575) (34359738368) := rfl
  have hBridge10 : q11EdgeS004G009082P00LogPositive.hi = N3.frac (781461353201) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G009082P00LogValue.lo = N3.frac (48841334575) (34359738368) := rfl
  have hBridge12 : q11EdgeS004G009082P00LogValue.hi = N3.frac (781461353201) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (48841334575 : Int) * 34359738368 = (48841334575 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS004G009082P00LogPositive.lo = q11EdgeS004G009082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (781461353201 : Int) * 549755813888 = (781461353201 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G009082P00LogPositive.hi = q11EdgeS004G009082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G009082P00AtanMagnitude : Rat := ((165397345929723983919 : Rat) / 56073857431250000000)
def q11EdgeS004G009082P00AtanReduced : Rat := ((56073857431250000000 : Rat) / 165397345929723983919)
def q11EdgeS004G009082P00AtanRatio : Rat := ((58898083795276016081 : Rat) / 717663241150145935676)
def q11EdgeS004G009082P00AtanDown : Rat := ((90236094415 : Rat) / 1099511627776)
def q11EdgeS004G009082P00AtanUp : Rat := ((5639755901 : Rat) / 68719476736)
def q11EdgeS004G009082P00AtanIndex : Nat := 1
theorem q11EdgeS004G009082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G009082P00AtanArgument = q11EdgeS004G009082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G009082P00AtanArgument = N3.frac (165397345929723983919) (56073857431250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt5 : (0 : Int) * 56073857431250000000 ≤ (165397345929723983919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165397345929723983919 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G009082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G009082P00AtanMagnitude = N3.frac (165397345929723983919) (56073857431250000000) := rfl
  have hInt8 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (165397345929723983919 : Int) * 56073857431250000000 = (165397345929723983919 : Int) * 56073857431250000000 := rfl
  have hBridge11 : q11EdgeS004G009082P00AtanArgument = q11EdgeS004G009082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G009082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G009082P00AtanMagnitude = q11EdgeS004G009082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G009082P00AtanMagnitude = N3.frac (165397345929723983919) (56073857431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt5 : (1 : Int) * 56073857431250000000 < (165397345929723983919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109323488498473983918 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G009082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (165397345929723983919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (165397345929723983919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 56073857431250000000 * (165397345929723983919 : Int) = (56073857431250000000 : Int) * 1 * (165397345929723983919 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G009082P00AtanMagnitude) = N3.frac (56073857431250000000) (165397345929723983919) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G009082P00AtanReduced = N3.frac (56073857431250000000) (165397345929723983919) := rfl
  have hInt14 : (165397345929723983919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (165397345929723983919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (56073857431250000000 : Int) * 165397345929723983919 = (56073857431250000000 : Int) * 165397345929723983919 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G009082P00AtanMagnitude) = q11EdgeS004G009082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G009082P00AtanIndex_exact : atIdx q11EdgeS004G009082P00AtanReduced = q11EdgeS004G009082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G009082P00AtanReduced = N3.frac (56073857431250000000) (165397345929723983919) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (165397345929723983919 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165397345929723983918 rfl
  have hInt12 : (1 : Int) * 165397345929723983919 ≤ (56073857431250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 283193513520276016081 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G009082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (165397345929723983919 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165397345929723983918 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (56073857431250000000 : Int) * 8 < (3 : Int) * 165397345929723983919 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47601178339171951756 rfl
  have hBridge25 : q11EdgeS004G009082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G009082P00AtanIndex]
theorem q11EdgeS004G009082P00AtanRatio_exact : (q11EdgeS004G009082P00AtanReduced - (q11EdgeS004G009082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G009082P00AtanReduced * ((q11EdgeS004G009082P00AtanIndex : Rat) / 4)) = q11EdgeS004G009082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G009082P00AtanReduced = N3.frac (56073857431250000000) (165397345929723983919) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G009082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G009082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G009082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G009082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (165397345929723983919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (661589383718895935676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((56073857431250000000 : Int) * 4 - (1 : Int) * 165397345929723983919) * (661589383718895935676 : Int) = (58898083795276016081 : Int) * 165397345929723983919 * 4 := rfl
  have hBridge16 : (q11EdgeS004G009082P00AtanReduced - ((q11EdgeS004G009082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (58898083795276016081) (661589383718895935676) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (165397345929723983919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (165397345929723983919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56073857431250000000 : Int) * (1 : Int) * (165397345929723983919 : Int) = (14018464357812500000 : Int) * 165397345929723983919 * 4 := rfl
  have hBridge22 : (q11EdgeS004G009082P00AtanReduced * ((q11EdgeS004G009082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (14018464357812500000) (165397345929723983919) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (165397345929723983919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165397345929723983919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 165397345929723983919 + (14018464357812500000 : Int) * 1) * (165397345929723983919 : Int) = (179415810287536483919 : Int) * 1 * 165397345929723983919 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G009082P00AtanReduced * ((q11EdgeS004G009082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (179415810287536483919) (165397345929723983919) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (661589383718895935676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (165397345929723983919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (717663241150145935676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (179415810287536483919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (58898083795276016081 : Int) * 165397345929723983919 * (717663241150145935676 : Int) = (58898083795276016081 : Int) * 661589383718895935676 * (179415810287536483919 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G009082P00AtanReduced - ((q11EdgeS004G009082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082P00AtanReduced * ((q11EdgeS004G009082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (58898083795276016081) (717663241150145935676) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G009082P00AtanRatio = N3.frac (58898083795276016081) (717663241150145935676) := rfl
  have hInt35 : (717663241150145935676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (717663241150145935676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (58898083795276016081 : Int) * 717663241150145935676 = (58898083795276016081 : Int) * 717663241150145935676 := rfl
  have hBridge38 : ((q11EdgeS004G009082P00AtanReduced - ((q11EdgeS004G009082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082P00AtanReduced * ((q11EdgeS004G009082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G009082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G009082P00AtanDown_exact : rdn q11EdgeS004G009082P00AtanRatio = q11EdgeS004G009082P00AtanDown := by
  have hBridge1 : q11EdgeS004G009082P00AtanRatio = N3.frac (58898083795276016081) (717663241150145935676) := rfl
  have hInt2 : 0 < (717663241150145935676 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (90236094415 : Int) * 717663241150145935676 ≤ (58898083795276016081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31698537744609416316 rfl
  have hInt4 : (58898083795276016081 : Int) * 1099511627776 < ((90236094415 : Int)+1) * 717663241150145935676 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 685964703405536519359 rfl
  have hBridge5 : (rdn q11EdgeS004G009082P00AtanRatio) = N3.frac (90236094415) 1099511627776 := root129_rdn_cert (90236094415 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082P00AtanDown = N3.frac (90236094415) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (90236094415 : Int) * 1099511627776 = (90236094415 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G009082P00AtanRatio) = q11EdgeS004G009082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G009082P00AtanUp_exact : rup q11EdgeS004G009082P00AtanRatio = q11EdgeS004G009082P00AtanUp := by
  have hBridge1 : q11EdgeS004G009082P00AtanRatio = N3.frac (58898083795276016081) (717663241150145935676) := rfl
  have hInt2 : 0 < (717663241150145935676 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((90236094416 : Int)-1) * 717663241150145935676 < (58898083795276016081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31698537744609416315 rfl
  have hInt4 : (58898083795276016081 : Int) * 1099511627776 ≤ (90236094416 : Int) * 717663241150145935676 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 685964703405536519360 rfl
  have hBridge5 : (rup q11EdgeS004G009082P00AtanRatio) = N3.frac (90236094416) 1099511627776 := root129_rup_cert (90236094416 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082P00AtanUp = N3.frac (5639755901) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (90236094416 : Int) * 68719476736 = (5639755901 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G009082P00AtanRatio) = q11EdgeS004G009082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G009082P00AtanH0 : Rat := ((1785497682554549745372601827282432890233941411764158892938946045668351760879777003558350249470098320470604173285201590226593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G009082P00AtanH1 : Rat := ((491428559294906230911995371293788934136964427169345746248662999686104867567471506721444815140692671 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G009082P00AtanH2 : Rat := ((1218565029506999335801688115575267275075480367486072597448869856902520065893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G009082P00AtanH3 : Rat := ((143934870916735465645426979396811703606782921660799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G009082P00AtanH4 : Rat := ((13224901041143465774037911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G009082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082P00AtanP1 : Rat := ((8142552735272794192225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G009082P00AtanP2 : Rat := ((66301165046698462417061995642061690250450625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G009082P00AtanP3 : Rat := ((539860732802767540636833374738039445146452260601699211189121390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G009082P00AtanP4 : Rat := ((4395844486549549926100598768704977815158711521528212298970688710259353160838015562890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G009082P00AtanP5 : Rat := ((35793395547787869309644482738784270802132594991118322504331508414201937864779605829349430059160101732900390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G009082P00AtanP6 : Rat := ((291449610822341168872516947996326489865540016009581211674201777021701654904629247975843338848776577138359029080337494141933837890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G009082P00AtanH6_exact : hsum (-q11EdgeS004G009082P00AtanDown ^ 2) 6 0 = q11EdgeS004G009082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G009082P00AtanDown = N3.frac (90236094415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90236094415 : Int) * (90236094415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8142552735272794192225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanDown) = N3.frac (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P00AtanDown ^ 2) = (q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanDown) := pow_two q11EdgeS004G009082P00AtanDown
  have hBridge8 : (q11EdgeS004G009082P00AtanDown ^ 2) = N3.frac (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P00AtanDown ^ 2)) = N3.frac (-8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G009082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G009082P00AtanH5_exact : hsum (-q11EdgeS004G009082P00AtanDown ^ 2) 5 1 = q11EdgeS004G009082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G009082P00AtanDown = N3.frac (90236094415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90236094415 : Int) * (90236094415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8142552735272794192225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanDown) = N3.frac (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P00AtanDown ^ 2) = (q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanDown) := pow_two q11EdgeS004G009082P00AtanDown
  have hBridge8 : (q11EdgeS004G009082P00AtanDown ^ 2) = N3.frac (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P00AtanDown ^ 2)) = N3.frac (-8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8142552735272794192225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P00AtanDown ^ 2)) * q11EdgeS004G009082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082P00AtanDown ^ 2)) * q11EdgeS004G009082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082P00AtanDown ^ 2)) * q11EdgeS004G009082P00AtanH6)) = q11EdgeS004G009082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P00AtanDown ^ 2) 5 0 q11EdgeS004G009082P00AtanH6 q11EdgeS004G009082P00AtanH5 q11EdgeS004G009082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7b2483fedafaf15f : q11EdgeS004G009082P00AtanH4 = N3.frac (13224901041143465774037911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G009082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P00AtanH4_exact : hsum (-q11EdgeS004G009082P00AtanDown ^ 2) 4 2 = q11EdgeS004G009082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G009082P00AtanDown = N3.frac (90236094415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90236094415 : Int) * (90236094415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8142552735272794192225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanDown) = N3.frac (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P00AtanDown ^ 2) = (q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanDown) := pow_two q11EdgeS004G009082P00AtanDown
  have hBridge8 : (q11EdgeS004G009082P00AtanDown ^ 2) = N3.frac (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P00AtanDown ^ 2)) = N3.frac (-8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P00AtanH4 = N3.frac (13224901041143465774037911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7b2483fedafaf15f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8142552735272794192225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8142552735272794192225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P00AtanDown ^ 2)) * q11EdgeS004G009082P00AtanH5) = N3.frac (-8142552735272794192225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8142552735272794192225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13224901041143465774037911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082P00AtanDown ^ 2)) * q11EdgeS004G009082P00AtanH5)) = N3.frac (13224901041143465774037911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13224901041143465774037911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13224901041143465774037911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082P00AtanDown ^ 2)) * q11EdgeS004G009082P00AtanH5)) = q11EdgeS004G009082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P00AtanDown ^ 2) 4 1 q11EdgeS004G009082P00AtanH5 q11EdgeS004G009082P00AtanH4 q11EdgeS004G009082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b2821b221e2c2130 : q11EdgeS004G009082P00AtanH3 = N3.frac (143934870916735465645426979396811703606782921660799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G009082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P00AtanH3_exact : hsum (-q11EdgeS004G009082P00AtanDown ^ 2) 3 3 = q11EdgeS004G009082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G009082P00AtanDown = N3.frac (90236094415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90236094415 : Int) * (90236094415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8142552735272794192225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanDown) = N3.frac (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P00AtanDown ^ 2) = (q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanDown) := pow_two q11EdgeS004G009082P00AtanDown
  have hBridge8 : (q11EdgeS004G009082P00AtanDown ^ 2) = N3.frac (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P00AtanDown ^ 2)) = N3.frac (-8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P00AtanH3 = N3.frac (143934870916735465645426979396811703606782921660799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b2821b221e2c2130
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P00AtanH4 = N3.frac (13224901041143465774037911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7b2483fedafaf15f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8142552735272794192225 : Int) * (13224901041143465774037911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-107684454146274750962545577442902191307771441975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P00AtanDown ^ 2)) * q11EdgeS004G009082P00AtanH4) = N3.frac (-107684454146274750962545577442902191307771441975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-107684454146274750962545577442902191307771441975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143934870916735465645426979396811703606782921660799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082P00AtanDown ^ 2)) * q11EdgeS004G009082P00AtanH4)) = N3.frac (143934870916735465645426979396811703606782921660799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143934870916735465645426979396811703606782921660799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143934870916735465645426979396811703606782921660799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082P00AtanDown ^ 2)) * q11EdgeS004G009082P00AtanH4)) = q11EdgeS004G009082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P00AtanDown ^ 2) 3 2 q11EdgeS004G009082P00AtanH4 q11EdgeS004G009082P00AtanH3 q11EdgeS004G009082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7445f99bbb0a9612 : q11EdgeS004G009082P00AtanH2 = N3.frac (1218565029506999335801688115575267275075480367486072597448869856902520065893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G009082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P00AtanH2_exact : hsum (-q11EdgeS004G009082P00AtanDown ^ 2) 2 4 = q11EdgeS004G009082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G009082P00AtanDown = N3.frac (90236094415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90236094415 : Int) * (90236094415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8142552735272794192225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanDown) = N3.frac (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P00AtanDown ^ 2) = (q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanDown) := pow_two q11EdgeS004G009082P00AtanDown
  have hBridge8 : (q11EdgeS004G009082P00AtanDown ^ 2) = N3.frac (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P00AtanDown ^ 2)) = N3.frac (-8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P00AtanH2 = N3.frac (1218565029506999335801688115575267275075480367486072597448869856902520065893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7445f99bbb0a9612
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P00AtanH3 = N3.frac (143934870916735465645426979396811703606782921660799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b2821b221e2c2130
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8142552735272794192225 : Int) * (143934870916735465645426979396811703606782921660799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1171997276884200919907410487915051278593194609746268105880648118653087775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P00AtanDown ^ 2)) * q11EdgeS004G009082P00AtanH3) = N3.frac (-1171997276884200919907410487915051278593194609746268105880648118653087775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1171997276884200919907410487915051278593194609746268105880648118653087775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218565029506999335801688115575267275075480367486072597448869856902520065893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082P00AtanDown ^ 2)) * q11EdgeS004G009082P00AtanH3)) = N3.frac (1218565029506999335801688115575267275075480367486072597448869856902520065893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218565029506999335801688115575267275075480367486072597448869856902520065893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218565029506999335801688115575267275075480367486072597448869856902520065893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082P00AtanDown ^ 2)) * q11EdgeS004G009082P00AtanH3)) = q11EdgeS004G009082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P00AtanDown ^ 2) 2 3 q11EdgeS004G009082P00AtanH3 q11EdgeS004G009082P00AtanH2 q11EdgeS004G009082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5f278bb8ca1b9ec2 : q11EdgeS004G009082P00AtanH1 = N3.frac (491428559294906230911995371293788934136964427169345746248662999686104867567471506721444815140692671) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G009082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P00AtanH1_exact : hsum (-q11EdgeS004G009082P00AtanDown ^ 2) 1 5 = q11EdgeS004G009082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G009082P00AtanDown = N3.frac (90236094415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90236094415 : Int) * (90236094415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8142552735272794192225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanDown) = N3.frac (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P00AtanDown ^ 2) = (q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanDown) := pow_two q11EdgeS004G009082P00AtanDown
  have hBridge8 : (q11EdgeS004G009082P00AtanDown ^ 2) = N3.frac (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P00AtanDown ^ 2)) = N3.frac (-8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P00AtanH1 = N3.frac (491428559294906230911995371293788934136964427169345746248662999686104867567471506721444815140692671) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5f278bb8ca1b9ec2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P00AtanH2 = N3.frac (1218565029506999335801688115575267275075480367486072597448869856902520065893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7445f99bbb0a9612
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8142552735272794192225 : Int) * (1218565029506999335801688115575267275075480367486072597448869856902520065893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1984446002823998121254642831377604336260317495041043609103611720827889087856460333859426941656385 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P00AtanDown ^ 2)) * q11EdgeS004G009082P00AtanH2) = N3.frac (-1984446002823998121254642831377604336260317495041043609103611720827889087856460333859426941656385) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1984446002823998121254642831377604336260317495041043609103611720827889087856460333859426941656385 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491428559294906230911995371293788934136964427169345746248662999686104867567471506721444815140692671 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082P00AtanDown ^ 2)) * q11EdgeS004G009082P00AtanH2)) = N3.frac (491428559294906230911995371293788934136964427169345746248662999686104867567471506721444815140692671) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491428559294906230911995371293788934136964427169345746248662999686104867567471506721444815140692671 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491428559294906230911995371293788934136964427169345746248662999686104867567471506721444815140692671 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082P00AtanDown ^ 2)) * q11EdgeS004G009082P00AtanH2)) = q11EdgeS004G009082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P00AtanDown ^ 2) 1 4 q11EdgeS004G009082P00AtanH2 q11EdgeS004G009082P00AtanH1 q11EdgeS004G009082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d7470ae474482683 : q11EdgeS004G009082P00AtanH0 = N3.frac (1785497682554549745372601827282432890233941411764158892938946045668351760879777003558350249470098320470604173285201590226593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G009082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P00AtanH0_exact : hsum (-q11EdgeS004G009082P00AtanDown ^ 2) 0 6 = q11EdgeS004G009082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G009082P00AtanDown = N3.frac (90236094415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90236094415 : Int) * (90236094415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8142552735272794192225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanDown) = N3.frac (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P00AtanDown ^ 2) = (q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanDown) := pow_two q11EdgeS004G009082P00AtanDown
  have hBridge8 : (q11EdgeS004G009082P00AtanDown ^ 2) = N3.frac (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P00AtanDown ^ 2)) = N3.frac (-8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P00AtanH0 = N3.frac (1785497682554549745372601827282432890233941411764158892938946045668351760879777003558350249470098320470604173285201590226593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d7470ae474482683
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P00AtanH1 = N3.frac (491428559294906230911995371293788934136964427169345746248662999686104867567471506721444815140692671) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5f278bb8ca1b9ec2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8142552735272794192225 : Int) * (491428559294906230911995371293788934136964427169345746248662999686104867567471506721444815140692671 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-4001482959677907258950158915654338676544702666493001452700888414317041177893944319993980353037196714476724891912422682975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P00AtanDown ^ 2)) * q11EdgeS004G009082P00AtanH1) = N3.frac (-4001482959677907258950158915654338676544702666493001452700888414317041177893944319993980353037196714476724891912422682975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-4001482959677907258950158915654338676544702666493001452700888414317041177893944319993980353037196714476724891912422682975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1785497682554549745372601827282432890233941411764158892938946045668351760879777003558350249470098320470604173285201590226593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082P00AtanDown ^ 2)) * q11EdgeS004G009082P00AtanH1)) = N3.frac (1785497682554549745372601827282432890233941411764158892938946045668351760879777003558350249470098320470604173285201590226593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1785497682554549745372601827282432890233941411764158892938946045668351760879777003558350249470098320470604173285201590226593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1785497682554549745372601827282432890233941411764158892938946045668351760879777003558350249470098320470604173285201590226593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082P00AtanDown ^ 2)) * q11EdgeS004G009082P00AtanH1)) = q11EdgeS004G009082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P00AtanDown ^ 2) 0 5 q11EdgeS004G009082P00AtanH1 q11EdgeS004G009082P00AtanH0 q11EdgeS004G009082P00AtanH1_exact hBridge33
theorem q11EdgeS004G009082P00AtanP0_exact : (q11EdgeS004G009082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G009082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G009082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ee445172a7ac5cc2 : q11EdgeS004G009082P00AtanP1 = N3.frac (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G009082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P00AtanP1_exact : (q11EdgeS004G009082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G009082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G009082P00AtanP1 = N3.frac (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ee445172a7ac5cc2
  have hBridge2 : q11EdgeS004G009082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082P00AtanDown = N3.frac (90236094415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (90236094415 : Int) * (90236094415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8142552735272794192225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanDown) = N3.frac (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P00AtanDown ^ 2) = (q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanDown) := pow_two q11EdgeS004G009082P00AtanDown
  have hBridge10 : (q11EdgeS004G009082P00AtanDown ^ 2) = N3.frac (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8142552735272794192225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8142552735272794192225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P00AtanP0 * (q11EdgeS004G009082P00AtanDown ^ 2)) = N3.frac (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8142552735272794192225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8142552735272794192225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P00AtanP0 * (q11EdgeS004G009082P00AtanDown ^ 2)) = q11EdgeS004G009082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P00AtanDown ^ 2) 0 q11EdgeS004G009082P00AtanP0 q11EdgeS004G009082P00AtanP1 q11EdgeS004G009082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ac78c91412733b91 : q11EdgeS004G009082P00AtanP2 = N3.frac (66301165046698462417061995642061690250450625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G009082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P00AtanP2_exact : (q11EdgeS004G009082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G009082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G009082P00AtanP2 = N3.frac (66301165046698462417061995642061690250450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ac78c91412733b91
  have hBridge2 : q11EdgeS004G009082P00AtanP1 = N3.frac (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ee445172a7ac5cc2
  have hBridge3 : q11EdgeS004G009082P00AtanDown = N3.frac (90236094415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (90236094415 : Int) * (90236094415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8142552735272794192225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanDown) = N3.frac (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P00AtanDown ^ 2) = (q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanDown) := pow_two q11EdgeS004G009082P00AtanDown
  have hBridge10 : (q11EdgeS004G009082P00AtanDown ^ 2) = N3.frac (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8142552735272794192225 : Int) * (8142552735272794192225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (66301165046698462417061995642061690250450625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P00AtanP1 * (q11EdgeS004G009082P00AtanDown ^ 2)) = N3.frac (66301165046698462417061995642061690250450625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66301165046698462417061995642061690250450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (66301165046698462417061995642061690250450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P00AtanP1 * (q11EdgeS004G009082P00AtanDown ^ 2)) = q11EdgeS004G009082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P00AtanDown ^ 2) 1 q11EdgeS004G009082P00AtanP1 q11EdgeS004G009082P00AtanP2 q11EdgeS004G009082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d37643be436bde55 : q11EdgeS004G009082P00AtanP3 = N3.frac (539860732802767540636833374738039445146452260601699211189121390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G009082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P00AtanP3_exact : (q11EdgeS004G009082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G009082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G009082P00AtanP3 = N3.frac (539860732802767540636833374738039445146452260601699211189121390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d37643be436bde55
  have hBridge2 : q11EdgeS004G009082P00AtanP2 = N3.frac (66301165046698462417061995642061690250450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ac78c91412733b91
  have hBridge3 : q11EdgeS004G009082P00AtanDown = N3.frac (90236094415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (90236094415 : Int) * (90236094415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8142552735272794192225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanDown) = N3.frac (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P00AtanDown ^ 2) = (q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanDown) := pow_two q11EdgeS004G009082P00AtanDown
  have hBridge10 : (q11EdgeS004G009082P00AtanDown ^ 2) = N3.frac (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66301165046698462417061995642061690250450625 : Int) * (8142552735272794192225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (539860732802767540636833374738039445146452260601699211189121390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P00AtanP2 * (q11EdgeS004G009082P00AtanDown ^ 2)) = N3.frac (539860732802767540636833374738039445146452260601699211189121390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (539860732802767540636833374738039445146452260601699211189121390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (539860732802767540636833374738039445146452260601699211189121390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P00AtanP2 * (q11EdgeS004G009082P00AtanDown ^ 2)) = q11EdgeS004G009082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P00AtanDown ^ 2) 2 q11EdgeS004G009082P00AtanP2 q11EdgeS004G009082P00AtanP3 q11EdgeS004G009082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dbdd0bed33790409 : q11EdgeS004G009082P00AtanP4 = N3.frac (4395844486549549926100598768704977815158711521528212298970688710259353160838015562890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G009082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P00AtanP4_exact : (q11EdgeS004G009082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G009082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G009082P00AtanP4 = N3.frac (4395844486549549926100598768704977815158711521528212298970688710259353160838015562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dbdd0bed33790409
  have hBridge2 : q11EdgeS004G009082P00AtanP3 = N3.frac (539860732802767540636833374738039445146452260601699211189121390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d37643be436bde55
  have hBridge3 : q11EdgeS004G009082P00AtanDown = N3.frac (90236094415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (90236094415 : Int) * (90236094415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8142552735272794192225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanDown) = N3.frac (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P00AtanDown ^ 2) = (q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanDown) := pow_two q11EdgeS004G009082P00AtanDown
  have hBridge10 : (q11EdgeS004G009082P00AtanDown ^ 2) = N3.frac (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (539860732802767540636833374738039445146452260601699211189121390625 : Int) * (8142552735272794192225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4395844486549549926100598768704977815158711521528212298970688710259353160838015562890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P00AtanP3 * (q11EdgeS004G009082P00AtanDown ^ 2)) = N3.frac (4395844486549549926100598768704977815158711521528212298970688710259353160838015562890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4395844486549549926100598768704977815158711521528212298970688710259353160838015562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4395844486549549926100598768704977815158711521528212298970688710259353160838015562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P00AtanP3 * (q11EdgeS004G009082P00AtanDown ^ 2)) = q11EdgeS004G009082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P00AtanDown ^ 2) 3 q11EdgeS004G009082P00AtanP3 q11EdgeS004G009082P00AtanP4 q11EdgeS004G009082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_eee2d694a1835396 : q11EdgeS004G009082P00AtanP5 = N3.frac (35793395547787869309644482738784270802132594991118322504331508414201937864779605829349430059160101732900390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G009082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P00AtanP5_exact : (q11EdgeS004G009082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G009082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G009082P00AtanP5 = N3.frac (35793395547787869309644482738784270802132594991118322504331508414201937864779605829349430059160101732900390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_eee2d694a1835396
  have hBridge2 : q11EdgeS004G009082P00AtanP4 = N3.frac (4395844486549549926100598768704977815158711521528212298970688710259353160838015562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dbdd0bed33790409
  have hBridge3 : q11EdgeS004G009082P00AtanDown = N3.frac (90236094415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (90236094415 : Int) * (90236094415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8142552735272794192225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanDown) = N3.frac (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P00AtanDown ^ 2) = (q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanDown) := pow_two q11EdgeS004G009082P00AtanDown
  have hBridge10 : (q11EdgeS004G009082P00AtanDown ^ 2) = N3.frac (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4395844486549549926100598768704977815158711521528212298970688710259353160838015562890625 : Int) * (8142552735272794192225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (35793395547787869309644482738784270802132594991118322504331508414201937864779605829349430059160101732900390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P00AtanP4 * (q11EdgeS004G009082P00AtanDown ^ 2)) = N3.frac (35793395547787869309644482738784270802132594991118322504331508414201937864779605829349430059160101732900390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35793395547787869309644482738784270802132594991118322504331508414201937864779605829349430059160101732900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (35793395547787869309644482738784270802132594991118322504331508414201937864779605829349430059160101732900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P00AtanP4 * (q11EdgeS004G009082P00AtanDown ^ 2)) = q11EdgeS004G009082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P00AtanDown ^ 2) 4 q11EdgeS004G009082P00AtanP4 q11EdgeS004G009082P00AtanP5 q11EdgeS004G009082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6a37c48cbc14b7df : q11EdgeS004G009082P00AtanP6 = N3.frac (291449610822341168872516947996326489865540016009581211674201777021701654904629247975843338848776577138359029080337494141933837890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G009082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P00AtanP6_exact : (q11EdgeS004G009082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G009082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G009082P00AtanP6 = N3.frac (291449610822341168872516947996326489865540016009581211674201777021701654904629247975843338848776577138359029080337494141933837890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6a37c48cbc14b7df
  have hBridge2 : q11EdgeS004G009082P00AtanP5 = N3.frac (35793395547787869309644482738784270802132594991118322504331508414201937864779605829349430059160101732900390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_eee2d694a1835396
  have hBridge3 : q11EdgeS004G009082P00AtanDown = N3.frac (90236094415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (90236094415 : Int) * (90236094415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8142552735272794192225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanDown) = N3.frac (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P00AtanDown ^ 2) = (q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanDown) := pow_two q11EdgeS004G009082P00AtanDown
  have hBridge10 : (q11EdgeS004G009082P00AtanDown ^ 2) = N3.frac (8142552735272794192225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35793395547787869309644482738784270802132594991118322504331508414201937864779605829349430059160101732900390625 : Int) * (8142552735272794192225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (291449610822341168872516947996326489865540016009581211674201777021701654904629247975843338848776577138359029080337494141933837890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P00AtanP5 * (q11EdgeS004G009082P00AtanDown ^ 2)) = N3.frac (291449610822341168872516947996326489865540016009581211674201777021701654904629247975843338848776577138359029080337494141933837890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (291449610822341168872516947996326489865540016009581211674201777021701654904629247975843338848776577138359029080337494141933837890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (291449610822341168872516947996326489865540016009581211674201777021701654904629247975843338848776577138359029080337494141933837890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P00AtanP5 * (q11EdgeS004G009082P00AtanDown ^ 2)) = q11EdgeS004G009082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P00AtanDown ^ 2) 5 q11EdgeS004G009082P00AtanP5 q11EdgeS004G009082P00AtanP6 q11EdgeS004G009082P00AtanP5_exact hBridge19
def q11EdgeS004G009082P00AtanSeries : QI := ⟨((2532110104134653727405114100134339174721354558298738365120541600762263916383294004826358953490751341701397616007710218986959353487011670250929620404533286144485 : Rat) / (9009 * 2 ^ 520)), ((2532110104162814010889505614526794914715768658196054249747432213098275144745833711013964029081895492628865374534191049738702743588408419150796650861191150433819 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G009082P00AtanShifted : QI := ⟨((4819611632725487172770038210064621618374334024785917366079902969977369893034773000016215929673544045084449410343821517169385928851851683005788745414558831995211099787153284649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4819611632738915042350419830716139678541973778221166769137607397198192354542462679873187495935967386025420736375124863248990007416840105375709219679918382248812879448748941783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G009082P00AtanPositive : QI := ⟨((18341761345721581887622548797149258778387459035710759788750174929474424799642238972735418451763919965461256089622728231161239208042891990031394552298696561894672040283397070377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18341761345735009757276655357767117693822470854092808793713678677177252187871066082430335191455867589064585866308441753620274131951143384100620122224610815913317411707624448471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G009082P00AtanValue : QI := ⟨((1367717619215 : Rat) / 1099511627776), ((1367717619217 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bbe411b8413492b3 : q11EdgeS004G009082P00AtanSeries.lo = N3.frac (2532110104134653727405114100134339174721354558298738365120541600762263916383294004826358953490751341701397616007710218986959353487011670250929620404533286144485) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8790bb0b908464ff : q11EdgeS004G009082P00AtanSeries.hi = N3.frac (2532110104162814010889505614526794914715768658196054249747432213098275144745833711013964029081895492628865374534191049738702743588408419150796650861191150433819) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P00AtanSeries_exact : atser q11EdgeS004G009082P00AtanRatio = q11EdgeS004G009082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G009082P00AtanRatio q11EdgeS004G009082P00AtanDown q11EdgeS004G009082P00AtanUp q11EdgeS004G009082P00AtanH0 q11EdgeS004G009082P00AtanP6 q11EdgeS004G009082P00AtanSeries
    q11EdgeS004G009082P00AtanDown_exact q11EdgeS004G009082P00AtanUp_exact q11EdgeS004G009082P00AtanH0_exact q11EdgeS004G009082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P00AtanDown = N3.frac (90236094415) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G009082P00AtanUp = N3.frac (5639755901) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G009082P00AtanH0 = N3.frac (1785497682554549745372601827282432890233941411764158892938946045668351760879777003558350249470098320470604173285201590226593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d7470ae474482683
  have hBridge7 : q11EdgeS004G009082P00AtanP6 = N3.frac (291449610822341168872516947996326489865540016009581211674201777021701654904629247975843338848776577138359029080337494141933837890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6a37c48cbc14b7df
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (90236094415 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90236094415 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G009082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (90236094415 : Int) * (1785497682554549745372601827282432890233941411764158892938946045668351760879777003558350249470098320470604173285201590226593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (161116337460756049211256307840859137154051268669529033576300612207520291272179061157237084072822595765318365412656471417994987191778095 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanH0) = N3.frac (161116337460756049211256307840859137154051268669529033576300612207520291272179061157237084072822595765318365412656471417994987191778095) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (90236094415 : Int) * (291449610822341168872516947996326489865540016009581211674201777021701654904629247975843338848776577138359029080337494141933837890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (26299274599379783505721898418084162212672409539601181761243371771091048035935872640918647163607040621897495866261064741456051206581741943359375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanP6) = N3.frac (26299274599379783505721898418084162212672409539601181761243371771091048035935872640918647163607040621897495866261064741456051206581741943359375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (26299274599379783505721898418084162212672409539601181761243371771091048035935872640918647163607040621897495866261064741456051206581741943359375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (26299274599379783505721898418084162212672409539601181761243371771091048035935872640918647163607040621897495866261064741456051206581741943359375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanP6) / (13 : Rat)) = N3.frac (26299274599379783505721898418084162212672409539601181761243371771091048035935872640918647163607040621897495866261064741456051206581741943359375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((161116337460756049211256307840859137154051268669529033576300612207520291272179061157237084072822595765318365412656471417994987191778095 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (26299274599379783505721898418084162212672409539601181761243371771091048035935872640918647163607040621897495866261064741456051206581741943359375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2532110104134653727405114100134339174721354558298738365120541600762263916383294004826358953490751341701397616007710218986959353487011670250929620404533286144485 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanH0) - ((q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanP6) / (13 : Rat))) = N3.frac (2532110104134653727405114100134339174721354558298738365120541600762263916383294004826358953490751341701397616007710218986959353487011670250929620404533286144485) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((161116337460756049211256307840859137154051268669529033576300612207520291272179061157237084072822595765318365412656471417994987191778095 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (26299274599379783505721898418084162212672409539601181761243371771091048035935872640918647163607040621897495866261064741456051206581741943359375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2532110104134690178199708840514278105272562022947565129080163488000184999696568737018936760610231654946366375366012168916229991322743328337901942698866782238235 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanH0) + ((q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanP6) / (13 : Rat))) = N3.frac (2532110104134690178199708840514278105272562022947565129080163488000184999696568737018936760610231654946366375366012168916229991322743328337901942698866782238235) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5639755901 : Int) * 1099511627776 - (90236094415 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G009082P00AtanUp - q11EdgeS004G009082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2532110104134690178199708840514278105272562022947565129080163488000184999696568737018936760610231654946366375366012168916229991322743328337901942698866782238235 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2532110104162814010889505614526794914715768658196054249747432213098275144745833711013964029081895492628865374534191049738702743588408419150796650861191150433819 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanH0) + ((q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G009082P00AtanUp - q11EdgeS004G009082P00AtanDown)) = N3.frac (2532110104162814010889505614526794914715768658196054249747432213098275144745833711013964029081895492628865374534191049738702743588408419150796650861191150433819) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G009082P00AtanSeries.lo = N3.frac (2532110104134653727405114100134339174721354558298738365120541600762263916383294004826358953490751341701397616007710218986959353487011670250929620404533286144485) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bbe411b8413492b3
  have hBridge52 : q11EdgeS004G009082P00AtanSeries.hi = N3.frac (2532110104162814010889505614526794914715768658196054249747432213098275144745833711013964029081895492628865374534191049738702743588408419150796650861191150433819) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8790bb0b908464ff
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2532110104134653727405114100134339174721354558298738365120541600762263916383294004826358953490751341701397616007710218986959353487011670250929620404533286144485 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2532110104134653727405114100134339174721354558298738365120541600762263916383294004826358953490751341701397616007710218986959353487011670250929620404533286144485 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanH0) - ((q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanP6) / (13 : Rat))) = q11EdgeS004G009082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2532110104162814010889505614526794914715768658196054249747432213098275144745833711013964029081895492628865374534191049738702743588408419150796650861191150433819 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2532110104162814010889505614526794914715768658196054249747432213098275144745833711013964029081895492628865374534191049738702743588408419150796650861191150433819 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanH0) + ((q11EdgeS004G009082P00AtanDown * q11EdgeS004G009082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G009082P00AtanUp - q11EdgeS004G009082P00AtanDown)) = q11EdgeS004G009082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ed896d8032ea17a4 : q11EdgeS004G009082P00AtanShifted.lo = N3.frac (4819611632725487172770038210064621618374334024785917366079902969977369893034773000016215929673544045084449410343821517169385928851851683005788745414558831995211099787153284649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c7a065bfd47b6b2f : q11EdgeS004G009082P00AtanShifted.hi = N3.frac (4819611632738915042350419830716139678541973778221166769137607397198192354542462679873187495935967386025420736375124863248990007416840105375709219679918382248812879448748941783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P00AtanShifted_exact : atanS q11EdgeS004G009082P00AtanReduced = q11EdgeS004G009082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G009082P00AtanReduced q11EdgeS004G009082P00AtanRatio q11EdgeS004G009082P00AtanIndex q11EdgeS004G009082P00AtanSeries q11EdgeS004G009082P00AtanShifted
    q11EdgeS004G009082P00AtanIndex_exact q11EdgeS004G009082P00AtanRatio_exact q11EdgeS004G009082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G009082P00AtanSeries.lo = N3.frac (2532110104134653727405114100134339174721354558298738365120541600762263916383294004826358953490751341701397616007710218986959353487011670250929620404533286144485) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bbe411b8413492b3
  have hBridge9 : q11EdgeS004G009082P00AtanSeries.hi = N3.frac (2532110104162814010889505614526794914715768658196054249747432213098275144745833711013964029081895492628865374534191049738702743588408419150796650861191150433819) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8790bb0b908464ff
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2532110104134653727405114100134339174721354558298738365120541600762263916383294004826358953490751341701397616007710218986959353487011670250929620404533286144485 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4819611632725487172770038210064621618374334024785917366079902969977369893034773000016215929673544045084449410343821517169385928851851683005788745414558831995211099787153284649 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G009082P00AtanSeries.lo) = N3.frac (4819611632725487172770038210064621618374334024785917366079902969977369893034773000016215929673544045084449410343821517169385928851851683005788745414558831995211099787153284649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2532110104162814010889505614526794914715768658196054249747432213098275144745833711013964029081895492628865374534191049738702743588408419150796650861191150433819 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4819611632738915042350419830716139678541973778221166769137607397198192354542462679873187495935967386025420736375124863248990007416840105375709219679918382248812879448748941783 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G009082P00AtanSeries.hi) = N3.frac (4819611632738915042350419830716139678541973778221166769137607397198192354542462679873187495935967386025420736375124863248990007416840105375709219679918382248812879448748941783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G009082P00AtanShifted.lo = N3.frac (4819611632725487172770038210064621618374334024785917366079902969977369893034773000016215929673544045084449410343821517169385928851851683005788745414558831995211099787153284649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed896d8032ea17a4
  have hBridge21 : q11EdgeS004G009082P00AtanShifted.hi = N3.frac (4819611632738915042350419830716139678541973778221166769137607397198192354542462679873187495935967386025420736375124863248990007416840105375709219679918382248812879448748941783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7a065bfd47b6b2f
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4819611632725487172770038210064621618374334024785917366079902969977369893034773000016215929673544045084449410343821517169385928851851683005788745414558831995211099787153284649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4819611632725487172770038210064621618374334024785917366079902969977369893034773000016215929673544045084449410343821517169385928851851683005788745414558831995211099787153284649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G009082P00AtanSeries.lo) = q11EdgeS004G009082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4819611632738915042350419830716139678541973778221166769137607397198192354542462679873187495935967386025420736375124863248990007416840105375709219679918382248812879448748941783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4819611632738915042350419830716139678541973778221166769137607397198192354542462679873187495935967386025420736375124863248990007416840105375709219679918382248812879448748941783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G009082P00AtanSeries.hi) = q11EdgeS004G009082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G009082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1f8e975c936a6ae0 : q11EdgeS004G009082P00AtanPositive.lo = N3.frac (18341761345721581887622548797149258778387459035710759788750174929474424799642238972735418451763919965461256089622728231161239208042891990031394552298696561894672040283397070377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e4bbefdad30861ae : q11EdgeS004G009082P00AtanPositive.hi = N3.frac (18341761345735009757276655357767117693822470854092808793713678677177252187871066082430335191455867589064585866308441753620274131951143384100620122224610815913317411707624448471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P00AtanPositive_exact : atanP q11EdgeS004G009082P00AtanMagnitude = q11EdgeS004G009082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G009082P00AtanMagnitude q11EdgeS004G009082P00AtanReduced q11EdgeS004G009082P00AtanShifted q11EdgeS004G009082P00AtanPositive
    q11EdgeS004G009082P00AtanReduced_exact q11EdgeS004G009082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P00AtanMagnitude = N3.frac (165397345929723983919) (56073857431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt7 : (1 : Int) * 56073857431250000000 < (165397345929723983919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109323488498473983918 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G009082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G009082P00AtanShifted.lo = N3.frac (4819611632725487172770038210064621618374334024785917366079902969977369893034773000016215929673544045084449410343821517169385928851851683005788745414558831995211099787153284649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed896d8032ea17a4
  have hBridge24 : q11EdgeS004G009082P00AtanShifted.hi = N3.frac (4819611632738915042350419830716139678541973778221166769137607397198192354542462679873187495935967386025420736375124863248990007416840105375709219679918382248812879448748941783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7a065bfd47b6b2f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4819611632738915042350419830716139678541973778221166769137607397198192354542462679873187495935967386025420736375124863248990007416840105375709219679918382248812879448748941783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18341761345721581887622548797149258778387459035710759788750174929474424799642238972735418451763919965461256089622728231161239208042891990031394552298696561894672040283397070377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G009082P00AtanShifted.hi) = N3.frac (18341761345721581887622548797149258778387459035710759788750174929474424799642238972735418451763919965461256089622728231161239208042891990031394552298696561894672040283397070377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4819611632725487172770038210064621618374334024785917366079902969977369893034773000016215929673544045084449410343821517169385928851851683005788745414558831995211099787153284649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18341761345735009757276655357767117693822470854092808793713678677177252187871066082430335191455867589064585866308441753620274131951143384100620122224610815913317411707624448471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G009082P00AtanShifted.lo) = N3.frac (18341761345735009757276655357767117693822470854092808793713678677177252187871066082430335191455867589064585866308441753620274131951143384100620122224610815913317411707624448471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G009082P00AtanPositive.lo = N3.frac (18341761345721581887622548797149258778387459035710759788750174929474424799642238972735418451763919965461256089622728231161239208042891990031394552298696561894672040283397070377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f8e975c936a6ae0
  have hBridge46 : q11EdgeS004G009082P00AtanPositive.hi = N3.frac (18341761345735009757276655357767117693822470854092808793713678677177252187871066082430335191455867589064585866308441753620274131951143384100620122224610815913317411707624448471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4bbefdad30861ae
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18341761345721581887622548797149258778387459035710759788750174929474424799642238972735418451763919965461256089622728231161239208042891990031394552298696561894672040283397070377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18341761345721581887622548797149258778387459035710759788750174929474424799642238972735418451763919965461256089622728231161239208042891990031394552298696561894672040283397070377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G009082P00AtanShifted.hi) = q11EdgeS004G009082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18341761345735009757276655357767117693822470854092808793713678677177252187871066082430335191455867589064585866308441753620274131951143384100620122224610815913317411707624448471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18341761345735009757276655357767117693822470854092808793713678677177252187871066082430335191455867589064585866308441753620274131951143384100620122224610815913317411707624448471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G009082P00AtanShifted.lo) = q11EdgeS004G009082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G009082P00AtanValue_exact : atanI q11EdgeS004G009082P00AtanArgument = q11EdgeS004G009082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G009082P00AtanArgument q11EdgeS004G009082P00AtanMagnitude q11EdgeS004G009082P00AtanPositive q11EdgeS004G009082P00AtanValue
    q11EdgeS004G009082P00AtanMagnitude_exact q11EdgeS004G009082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P00AtanArgument = N3.frac (165397345929723983919) (56073857431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt7 : (0 : Int) * 56073857431250000000 ≤ (165397345929723983919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165397345929723983919 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G009082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082P00AtanPositive.lo = N3.frac (18341761345721581887622548797149258778387459035710759788750174929474424799642238972735418451763919965461256089622728231161239208042891990031394552298696561894672040283397070377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f8e975c936a6ae0
  have hBridge10 : q11EdgeS004G009082P00AtanPositive.hi = N3.frac (18341761345735009757276655357767117693822470854092808793713678677177252187871066082430335191455867589064585866308441753620274131951143384100620122224610815913317411707624448471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4bbefdad30861ae
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1367717619215 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18341761345721581887622548797149258778387459035710759788750174929474424799642238972735418451763919965461256089622728231161239208042891990031394552298696561894672040283397070377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6749434258144746908550917394727670536343883459506378355475637470095140759185660070264344142214523838178240722265666998211839226966976285430060482022740393672957197164899991552 rfl
  have hInt13 : (18341761345721581887622548797149258778387459035710759788750174929474424799642238972735418451763919965461256089622728231161239208042891990031394552298696561894672040283397070377 : Int) * 1099511627776 < ((1367717619215 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7995553735123424144923495594632249844815980636894606988751848497493893926719196462207345988667511437707928346386927341649179905143964467578657870503603798327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G009082P00AtanPositive.lo) = N3.frac (1367717619215) 1099511627776 := root129_rdn_cert (1367717619215 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1367717619217 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18341761345735009757276655357767117693822470854092808793713678677177252187871066082430335191455867589064585866308441753620274131951143384100620122224610815913317411707624448471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6768545085827234402979376811231525726228399468728502120260313851538503021216018749276854439164569859731521096561296122744610065731474349384635290537917990813317128443444330495 rfl
  have hInt17 : (18341761345735009757276655357767117693822470854092808793713678677177252187871066082430335191455867589064585866308441753620274131951143384100620122224610815913317411707624448471 : Int) * 1099511627776 ≤ (1367717619217 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7976442907440936650495036178128394654931464627672483223967172116050531664688837783194835691717465416154647972091298217116409066379466403624083061988426201186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G009082P00AtanPositive.hi) = N3.frac (1367717619217) 1099511627776 := root129_rup_cert (1367717619217 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G009082P00AtanValue.lo = N3.frac (1367717619215) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G009082P00AtanValue.hi = N3.frac (1367717619217) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1367717619215 : Int) * 1099511627776 = (1367717619215 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G009082P00AtanPositive.lo) = q11EdgeS004G009082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1367717619217 : Int) * 1099511627776 = (1367717619217 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G009082P00AtanPositive.hi) = q11EdgeS004G009082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G009082P00 : EV := ⟨⟨((140376592951 : Rat) / 549755813888), ((140376592953 : Rat) / 549755813888)⟩, ⟨((48841334575 : Rat) / 68719476736), ((781461353201 : Rat) / 1099511627776)⟩, ⟨((1367717619215 : Rat) / 1099511627776), ((1367717619217 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G009082P00AtU_exact : edge q11EdgeS004G009082P00U q11EdgeS004G009082Y = q11EdgeS004G009082P00 := by
  refine q11Edge082_exact q11EdgeS004G009082P00U q11EdgeS004G009082Y q11EdgeS004G009082P00LogArgument q11EdgeS004G009082P00AtanArgument q11EdgeS004G009082P00LogValue q11EdgeS004G009082P00AtanValue q11EdgeS004G009082P00
    q11EdgeS004G009082P00LogArgument_exact q11EdgeS004G009082P00AtanArgument_exact q11EdgeS004G009082P00LogValue_exact q11EdgeS004G009082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P00U = N3.frac (165397345929723983919) (85799672839270405000) := rfl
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
  have hInt18 : (0 : Int) * 85799672839270405000 ≤ (165397345929723983919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165397345929723983919 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G009082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17159934567854081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17159934567854080 rfl
  have hInt22 : (0 : Int) * 17159934567854081 ≤ (11214771486250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11214771486250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G009082P00LogValue.lo = N3.frac (48841334575) (34359738368) := rfl
  have hBridge25 : q11EdgeS004G009082P00LogValue.hi = N3.frac (781461353201) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (48841334575 : Int) * (68719476736 : Int) = (48841334575 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P00LogValue.lo) = N3.frac (48841334575) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (781461353201 : Int) * (1099511627776 : Int) = (781461353201 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P00LogValue.hi) = N3.frac (781461353201) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G009082P00AtanValue.lo = N3.frac (1367717619215) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G009082P00AtanValue.hi = N3.frac (1367717619217) (1099511627776) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((48841334575 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-19878142161 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P00LogValue.lo) - (1 : Rat)) = N3.frac (-19878142161) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5896108621634653663610798080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (165397345929723983919 : Int) * (-19878142161 : Int) * (5896108621634653663610798080000 : Int) = (-3287791955443148067833159908959 : Int) * 85799672839270405000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS004G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P00LogValue.lo) - (1 : Rat))) = N3.frac (-3287791955443148067833159908959) (5896108621634653663610798080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11214771486250000 : Int) * (1367717619215 : Int) * (1179221724326930732722159616 : Int) = (958665034825882319268359375 : Int) * 17159934567854081 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G009082Y * q11EdgeS004G009082P00AtanValue.lo) = N3.frac (958665034825882319268359375) (1179221724326930732722159616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5896108621634653663610798080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5896108621634653663610798080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3287791955443148067833159908959 : Int) * 1179221724326930732722159616 + (958665034825882319268359375 : Int) * 5896108621634653663610798080000) * (5896108621634653663610798080000 : Int) = (1505533218686263528508636966041 : Int) * 5896108621634653663610798080000 * 1179221724326930732722159616 := rfl
  have hBridge57 : ((q11EdgeS004G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P00AtanValue.lo)) = N3.frac (1505533218686263528508636966041) (5896108621634653663610798080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((781461353201 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-318050274575 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P00LogValue.hi) - (1 : Rat)) = N3.frac (-318050274575) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3773509517846178344710910771200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (165397345929723983919 : Int) * (-318050274575 : Int) * (3773509517846178344710910771200 : Int) = (-2104186851476998869576033382377 : Int) * 85799672839270405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P00LogValue.hi) - (1 : Rat))) = N3.frac (-2104186851476998869576033382377) (3773509517846178344710910771200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11214771486250000 : Int) * (1367717619217 : Int) * (1179221724326930732722159616 : Int) = (958665034827284165704140625 : Int) * 17159934567854081 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G009082Y * q11EdgeS004G009082P00AtanValue.hi) = N3.frac (958665034827284165704140625) (1179221724326930732722159616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3773509517846178344710910771200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3773509517846178344710910771200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2104186851476998869576033382377 : Int) * 1179221724326930732722159616 + (958665034827284165704140625 : Int) * 3773509517846178344710910771200) * (3773509517846178344710910771200 : Int) = (963541259970310460677216617623 : Int) * 3773509517846178344710910771200 * 1179221724326930732722159616 := rfl
  have hBridge77 : ((q11EdgeS004G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P00AtanValue.hi)) = N3.frac (963541259970310460677216617623) (3773509517846178344710910771200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5896108621634653663610798080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (280753185902 : Int) * 5896108621634653663610798080000 ≤ (1505533218686263528508636966041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 395293336725046277961276194816 rfl
  have hInt80 : (1505533218686263528508636966041 : Int) * 1099511627776 < ((280753185902 : Int)+1) * 5896108621634653663610798080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5500815284909607385649521885183 rfl
  have hBridge81 : (rdn ((q11EdgeS004G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P00AtanValue.lo))) = N3.frac (280753185902) 1099511627776 := root129_rdn_cert (280753185902 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3773509517846178344710910771200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((280753185906 : Int)-1) * 3773509517846178344710910771200 < (963541259970310460677216617623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1139020044879377331041177960447 rfl
  have hInt84 : (963541259970310460677216617623 : Int) * 1099511627776 ≤ (280753185906 : Int) * 3773509517846178344710910771200 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2634489472966801013669732810752 rfl
  have hBridge85 : (rup ((q11EdgeS004G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P00AtanValue.hi))) = N3.frac (280753185906) 1099511627776 := root129_rup_cert (280753185906 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G009082P00.g.lo = N3.frac (140376592951) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (280753185902 : Int) * 549755813888 = (140376592951 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P00AtanValue.lo))) = q11EdgeS004G009082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G009082P00.g.hi = N3.frac (140376592953) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (280753185906 : Int) * 549755813888 = (140376592953 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G009082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P00AtanValue.hi))) = q11EdgeS004G009082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G009082P00.l.lo = N3.frac (48841334575) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (48841334575 : Int) * 68719476736 = (48841334575 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P00LogValue.lo) = q11EdgeS004G009082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G009082P00.l.hi = N3.frac (781461353201) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (781461353201 : Int) * 1099511627776 = (781461353201 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P00LogValue.hi) = q11EdgeS004G009082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G009082P00.a.lo = N3.frac (1367717619215) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1367717619215 : Int) * 1099511627776 = (1367717619215 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G009082P00AtanValue.lo = q11EdgeS004G009082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G009082P00.a.hi = N3.frac (1367717619217) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1367717619217 : Int) * 1099511627776 = (1367717619217 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G009082P00AtanValue.hi = q11EdgeS004G009082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G009082P00_exact : edge (q11EdgeS004G009082X - pinnedEdge 0) q11EdgeS004G009082Y = q11EdgeS004G009082P00 := by
  rw [q11EdgeS004G009082P00U_exact]
  exact q11EdgeS004G009082P00AtU_exact

end Li2Lean.P0.Q11Data
end
