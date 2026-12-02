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
def q11EdgeS004G009082P08U : Rat := ((79597673090453578919 : Rat) / 85799672839270405000)
def q11EdgeS004G009082P08LogArgument : Rat := ((9480067048634868649606923413255761208561 : Rat) / 7361583859325835640989132708864025000000)
def q11EdgeS004G009082P08AtanArgument : Rat := ((79597673090453578919 : Rat) / 56073857431250000000)
theorem q11EdgeS004G009082P08U_exact : q11EdgeS004G009082X - pinnedEdge 8 = q11EdgeS004G009082P08U := by
  have hBridge1 : q11EdgeS004G009082X = N3.frac (186847264139541585169) (85799672839270405000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186847264139541585169 : Int) * 32 - (40 : Int) * 85799672839270405000) * (85799672839270405000 : Int) = (79597673090453578919 : Int) * 85799672839270405000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G009082X - pinnedEdge 8) = N3.frac (79597673090453578919) (85799672839270405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G009082P08U = N3.frac (79597673090453578919) (85799672839270405000) := rfl
  have hInt9 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (79597673090453578919 : Int) * 85799672839270405000 = (79597673090453578919 : Int) * 85799672839270405000 := rfl
  have hBridge12 : (q11EdgeS004G009082X - pinnedEdge 8) = q11EdgeS004G009082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G009082P08LogArgument_exact : q11EdgeS004G009082P08U ^ 2 + q11EdgeS004G009082Y ^ 2 = q11EdgeS004G009082P08LogArgument := by
  have hBridge1 : q11EdgeS004G009082P08U = N3.frac (79597673090453578919) (85799672839270405000) := rfl
  have hInt2 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79597673090453578919 : Int) * (79597673090453578919 : Int) * (7361583859325835640989132708864025000000 : Int) = (6335789561414717801130360913255761208561 : Int) * 85799672839270405000 * 85799672839270405000 := rfl
  have hBridge6 : (q11EdgeS004G009082P08U * q11EdgeS004G009082P08U) = N3.frac (6335789561414717801130360913255761208561) (7361583859325835640989132708864025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P08U ^ 2) = (q11EdgeS004G009082P08U * q11EdgeS004G009082P08U) := pow_two q11EdgeS004G009082P08U
  have hBridge8 : (q11EdgeS004G009082P08U ^ 2) = N3.frac (6335789561414717801130360913255761208561) (7361583859325835640989132708864025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((6335789561414717801130360913255761208561 : Int) * 294463354373033425639565308354561 + (125771099488806033939062500000000 : Int) * 7361583859325835640989132708864025000000) * (7361583859325835640989132708864025000000 : Int) = (9480067048634868649606923413255761208561 : Int) * 7361583859325835640989132708864025000000 * 294463354373033425639565308354561 := rfl
  have hBridge21 : ((q11EdgeS004G009082P08U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = N3.frac (9480067048634868649606923413255761208561) (7361583859325835640989132708864025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G009082P08LogArgument = N3.frac (9480067048634868649606923413255761208561) (7361583859325835640989132708864025000000) := rfl
  have hInt23 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9480067048634868649606923413255761208561 : Int) * 7361583859325835640989132708864025000000 = (9480067048634868649606923413255761208561 : Int) * 7361583859325835640989132708864025000000 := rfl
  have hBridge26 : ((q11EdgeS004G009082P08U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = q11EdgeS004G009082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G009082P08AtanArgument_exact : q11EdgeS004G009082P08U / q11EdgeS004G009082Y = q11EdgeS004G009082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G009082P08U = N3.frac (79597673090453578919) (85799672839270405000) := rfl
  have hBridge2 : q11EdgeS004G009082Y = N3.frac (11214771486250000) (17159934567854081) := rfl
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11214771486250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79597673090453578919 : Int) * 17159934567854081 * (56073857431250000000 : Int) = (79597673090453578919 : Int) * 85799672839270405000 * (11214771486250000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G009082P08U / q11EdgeS004G009082Y) = N3.frac (79597673090453578919) (56073857431250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G009082P08AtanArgument = N3.frac (79597673090453578919) (56073857431250000000) := rfl
  have hInt10 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79597673090453578919 : Int) * 56073857431250000000 = (79597673090453578919 : Int) * 56073857431250000000 := rfl
  have hBridge13 : (q11EdgeS004G009082P08U / q11EdgeS004G009082Y) = q11EdgeS004G009082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G009082P08LogK : Int := 0
def q11EdgeS004G009082P08LogDown : Rat := ((44247627919 : Rat) / 34359738368)
def q11EdgeS004G009082P08LogUp : Rat := ((1415924093409 : Rat) / 1099511627776)
def q11EdgeS004G009082P08LogY : Rat := ((9887889551 : Rat) / 78607366287)
theorem q11EdgeS004G009082P08LogK_exact : logRed q11EdgeS004G009082P08LogArgument = q11EdgeS004G009082P08LogK := by
  have hBridge1 : q11EdgeS004G009082P08LogArgument = N3.frac (9480067048634868649606923413255761208561) (7361583859325835640989132708864025000000) := rfl
  have hInt2 : (7361583859325835640989132708864025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3407466275664296441389451865974300590959 : Int) * 9480067048634868649606923413255761208561 + (4388051454217617567569386449655381049374 : Int) * 7361583859325835640989132708864025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G009082P08LogArgument.num = (9480067048634868649606923413255761208561 : Int) ∧ q11EdgeS004G009082P08LogArgument.den = (7361583859325835640989132708864025000000 : Nat) := N3.canonical hInt2 (-3407466275664296441389451865974300590959) (4388051454217617567569386449655381049374) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 9480067048634868649606923413255761208561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9480067048634868649606923413255761208561 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9480067048634868649606923413255761208561 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7361583859325835640989132708864025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7361583859325835640989132708864025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7361583859325835640989132708864025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9480067048634868649606923413255761208561 : Int) * 1 * (7361583859325835640989132708864025000000 : Int) = (9480067048634868649606923413255761208561 : Int) * 7361583859325835640989132708864025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G009082P08LogArgument / pow2z (0 : Int)) = N3.frac (9480067048634868649606923413255761208561) (7361583859325835640989132708864025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (7361583859325835640989132708864025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7361583859325835640989132708864024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (9480067048634868649606923413255761208561 : Int) * 3 ≤ (4 : Int) * 7361583859325835640989132708864025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1006134291398736615135760595688816374317 rfl
  have hBridge42 : (q11EdgeS004G009082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (7361583859325835640989132708864025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7361583859325835640989132708864024999999 rfl
  have hInt45 : (2 : Int) * 7361583859325835640989132708864025000000 ≤ (9480067048634868649606923413255761208561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13717033427252934666842504822039233625683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G009082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 132 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G009082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G009082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9480067048634868649606923413255761208561 : Int) - (Nat.log2 7361583859325835640989132708864025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G009082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G009082P08LogDown_exact : rdn (q11EdgeS004G009082P08LogArgument / pow2z q11EdgeS004G009082P08LogK) = q11EdgeS004G009082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G009082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G009082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G009082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P08LogArgument = N3.frac (9480067048634868649606923413255761208561) (7361583859325835640989132708864025000000) := rfl
  have hInt10 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9480067048634868649606923413255761208561 : Int) * 1 * (7361583859325835640989132708864025000000 : Int) = (9480067048634868649606923413255761208561 : Int) * 7361583859325835640989132708864025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P08LogArgument / pow2z q11EdgeS004G009082P08LogK) = N3.frac (9480067048634868649606923413255761208561) (7361583859325835640989132708864025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7361583859325835640989132708864025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1415924093408 : Int) * 7361583859325835640989132708864025000000 ≤ (9480067048634868649606923413255761208561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7244951561707049489714138564014936590336 rfl
  have hInt18 : (9480067048634868649606923413255761208561 : Int) * 1099511627776 < ((1415924093408 : Int)+1) * 7361583859325835640989132708864025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116632297618786151274994144849088409663 rfl
  have hBridge19 : (rdn (q11EdgeS004G009082P08LogArgument / pow2z q11EdgeS004G009082P08LogK)) = N3.frac (1415924093408) 1099511627776 := root129_rdn_cert (1415924093408 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G009082P08LogDown = N3.frac (44247627919) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1415924093408 : Int) * 34359738368 = (44247627919 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G009082P08LogArgument / pow2z q11EdgeS004G009082P08LogK)) = q11EdgeS004G009082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G009082P08LogUp_exact : rup (q11EdgeS004G009082P08LogArgument / pow2z q11EdgeS004G009082P08LogK) = q11EdgeS004G009082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G009082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G009082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G009082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P08LogArgument = N3.frac (9480067048634868649606923413255761208561) (7361583859325835640989132708864025000000) := rfl
  have hInt10 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9480067048634868649606923413255761208561 : Int) * 1 * (7361583859325835640989132708864025000000 : Int) = (9480067048634868649606923413255761208561 : Int) * 7361583859325835640989132708864025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P08LogArgument / pow2z q11EdgeS004G009082P08LogK) = N3.frac (9480067048634868649606923413255761208561) (7361583859325835640989132708864025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7361583859325835640989132708864025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1415924093409 : Int)-1) * 7361583859325835640989132708864025000000 < (9480067048634868649606923413255761208561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7244951561707049489714138564014936590335 rfl
  have hInt18 : (9480067048634868649606923413255761208561 : Int) * 1099511627776 ≤ (1415924093409 : Int) * 7361583859325835640989132708864025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116632297618786151274994144849088409664 rfl
  have hBridge19 : (rup (q11EdgeS004G009082P08LogArgument / pow2z q11EdgeS004G009082P08LogK)) = N3.frac (1415924093409) 1099511627776 := root129_rup_cert (1415924093409 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G009082P08LogUp = N3.frac (1415924093409) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1415924093409 : Int) * 1099511627776 = (1415924093409 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G009082P08LogArgument / pow2z q11EdgeS004G009082P08LogK)) = q11EdgeS004G009082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G009082P08LogY_exact : logCoordinate q11EdgeS004G009082P08LogDown = q11EdgeS004G009082P08LogY := by
  have hBridge1 : q11EdgeS004G009082P08LogDown = N3.frac (44247627919) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((44247627919 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (9887889551 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS004G009082P08LogDown - (1 : Rat)) = N3.frac (9887889551) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((44247627919 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (78607366287 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS004G009082P08LogDown + (1 : Rat)) = N3.frac (78607366287) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9887889551 : Int) * 34359738368 * (78607366287 : Int) = (9887889551 : Int) * 34359738368 * (78607366287 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G009082P08LogDown - (1 : Rat)) / (q11EdgeS004G009082P08LogDown + (1 : Rat))) = N3.frac (9887889551) (78607366287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G009082P08LogDown = ((q11EdgeS004G009082P08LogDown - (1 : Rat)) / (q11EdgeS004G009082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G009082P08LogDown = N3.frac (9887889551) (78607366287) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G009082P08LogY = N3.frac (9887889551) (78607366287) := rfl
  have hInt23 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9887889551 : Int) * 78607366287 = (9887889551 : Int) * 78607366287 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G009082P08LogDown = q11EdgeS004G009082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G009082P08LogH0 : Rat := ((1162193284326866134474893989748448682426323263465700670773358439082896205530717699995722025959295507706650630276 : Rat) / 1156037523876733704789237766551783839700417374869649178769233751448310540727463084126983570866799770589829498955)
def q11EdgeS004G009082P08LogH1 : Rat := ((62961417595668451637685587561933821676052198011880468835939832751161388917809500284197721 : Rat) / 187087787837601237999817583208027292774309319978079176405965630695312078379558371035553195)
def q11EdgeS004G009082P08LogH2 : Rat := ((6124776989601704121423700154085333041654515280432637273188130177056 : Rat) / 30277425805859464316899814866146140258613114898271347255260877414155)
def q11EdgeS004G009082P08LogH3 : Rat := ((141744038972241111438717171217818125833886845 : Rat) / 979991825254860491651266099556399373879866799)
def q11EdgeS004G009082P08LogH4 : Rat := ((2550008578456274098684 : Rat) / 22656766126788141943353)
def q11EdgeS004G009082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082P08LogP1 : Rat := ((97770359772774981601 : Rat) / 6179118034578584166369)
def q11EdgeS004G009082P08LogP2 : Rat := ((9559043250097856351877501706425888523201 : Rat) / 38181499685254304869529848034664910670644161)
def q11EdgeS004G009082P08LogP3 : Rat := ((934591097645583672371027849632049090796453706145729836624801 : Rat) / 235927993292411410261556998956982911106076219986529978612422421409)
def q11EdgeS004G009082P08LogP4 : Rat := ((91375307857241388699778090892950516057658205536906803646632777196006328715286401 : Rat) / 1457826918215074581816760388633978904734877818011006569397134784638795415944610683393921)
def q11EdgeS004G009082P08LogP5 : Rat := ((8933796723550563171001272054025106026775248161699440781003627282098916228012883257222965500220508001 : Rat) / 9008084601636886011344709869234679270392862661321941652747275985311510706967244811379092760001037173427242849)
def q11EdgeS004G009082P08LogP6 : Rat := ((873460519798376914549833296042398239547726412916760986777459442105072456361997077448474859892611761207703190915648289601 : Rat) / 55662018018984123392121928489200744894279813841144983532414921075896715671802425372456141663261755686809385355716220248462781545281)
theorem q11EdgeS004G009082P08LogH6_exact : hsum (q11EdgeS004G009082P08LogY ^ 2) 6 0 = q11EdgeS004G009082P08LogH6 := by
  have hBridge1 : q11EdgeS004G009082P08LogY = N3.frac (9887889551) (78607366287) := rfl
  have hInt2 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9887889551 : Int) * (9887889551 : Int) * (6179118034578584166369 : Int) = (97770359772774981601 : Int) * 78607366287 * 78607366287 := rfl
  have hBridge6 : (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogY) = N3.frac (97770359772774981601) (6179118034578584166369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P08LogY ^ 2) = (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogY) := pow_two q11EdgeS004G009082P08LogY
  have hBridge8 : (q11EdgeS004G009082P08LogY ^ 2) = N3.frac (97770359772774981601) (6179118034578584166369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G009082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G009082P08LogH5_exact : hsum (q11EdgeS004G009082P08LogY ^ 2) 5 1 = q11EdgeS004G009082P08LogH5 := by
  have hBridge1 : q11EdgeS004G009082P08LogY = N3.frac (9887889551) (78607366287) := rfl
  have hInt2 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9887889551 : Int) * (9887889551 : Int) * (6179118034578584166369 : Int) = (97770359772774981601 : Int) * 78607366287 * 78607366287 := rfl
  have hBridge6 : (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogY) = N3.frac (97770359772774981601) (6179118034578584166369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P08LogY ^ 2) = (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogY) := pow_two q11EdgeS004G009082P08LogY
  have hBridge8 : (q11EdgeS004G009082P08LogY ^ 2) = N3.frac (97770359772774981601) (6179118034578584166369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97770359772774981601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6179118034578584166369 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G009082P08LogY ^ 2) * q11EdgeS004G009082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082P08LogY ^ 2) * q11EdgeS004G009082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082P08LogY ^ 2) * q11EdgeS004G009082P08LogH6)) = q11EdgeS004G009082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P08LogY ^ 2) 5 0 q11EdgeS004G009082P08LogH6 q11EdgeS004G009082P08LogH5 q11EdgeS004G009082P08LogH6_exact hBridge32
theorem q11EdgeS004G009082P08LogH4_exact : hsum (q11EdgeS004G009082P08LogY ^ 2) 4 2 = q11EdgeS004G009082P08LogH4 := by
  have hBridge1 : q11EdgeS004G009082P08LogY = N3.frac (9887889551) (78607366287) := rfl
  have hInt2 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9887889551 : Int) * (9887889551 : Int) * (6179118034578584166369 : Int) = (97770359772774981601 : Int) * 78607366287 * 78607366287 := rfl
  have hBridge6 : (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogY) = N3.frac (97770359772774981601) (6179118034578584166369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P08LogY ^ 2) = (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogY) := pow_two q11EdgeS004G009082P08LogY
  have hBridge8 : (q11EdgeS004G009082P08LogY ^ 2) = N3.frac (97770359772774981601) (6179118034578584166369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P08LogH4 = N3.frac (2550008578456274098684) (22656766126788141943353) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67970298380364425830059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97770359772774981601 : Int) * (1 : Int) * (67970298380364425830059 : Int) = (97770359772774981601 : Int) * 6179118034578584166369 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G009082P08LogY ^ 2) * q11EdgeS004G009082P08LogH5) = N3.frac (97770359772774981601) (67970298380364425830059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67970298380364425830059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22656766126788141943353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67970298380364425830059 + (97770359772774981601 : Int) * 9) * (22656766126788141943353 : Int) = (2550008578456274098684 : Int) * 9 * 67970298380364425830059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082P08LogY ^ 2) * q11EdgeS004G009082P08LogH5)) = N3.frac (2550008578456274098684) (22656766126788141943353) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22656766126788141943353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22656766126788141943353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2550008578456274098684 : Int) * 22656766126788141943353 = (2550008578456274098684 : Int) * 22656766126788141943353 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082P08LogY ^ 2) * q11EdgeS004G009082P08LogH5)) = q11EdgeS004G009082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P08LogY ^ 2) 4 1 q11EdgeS004G009082P08LogH5 q11EdgeS004G009082P08LogH4 q11EdgeS004G009082P08LogH5_exact hBridge32
theorem q11EdgeS004G009082P08LogH3_exact : hsum (q11EdgeS004G009082P08LogY ^ 2) 3 3 = q11EdgeS004G009082P08LogH3 := by
  have hBridge1 : q11EdgeS004G009082P08LogY = N3.frac (9887889551) (78607366287) := rfl
  have hInt2 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9887889551 : Int) * (9887889551 : Int) * (6179118034578584166369 : Int) = (97770359772774981601 : Int) * 78607366287 * 78607366287 := rfl
  have hBridge6 : (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogY) = N3.frac (97770359772774981601) (6179118034578584166369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P08LogY ^ 2) = (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogY) := pow_two q11EdgeS004G009082P08LogY
  have hBridge8 : (q11EdgeS004G009082P08LogY ^ 2) = N3.frac (97770359772774981601) (6179118034578584166369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P08LogH3 = N3.frac (141744038972241111438717171217818125833886845) (979991825254860491651266099556399373879866799) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P08LogH4 = N3.frac (2550008578456274098684) (22656766126788141943353) := rfl
  have hInt19 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22656766126788141943353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (139998832179265784521609442793771339125695257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97770359772774981601 : Int) * (2550008578456274098684 : Int) * (139998832179265784521609442793771339125695257 : Int) = (249315256139332416729675489149540958313084 : Int) * 6179118034578584166369 * 22656766126788141943353 := rfl
  have hBridge23 : ((q11EdgeS004G009082P08LogY ^ 2) * q11EdgeS004G009082P08LogH4) = N3.frac (249315256139332416729675489149540958313084) (139998832179265784521609442793771339125695257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (139998832179265784521609442793771339125695257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (979991825254860491651266099556399373879866799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 139998832179265784521609442793771339125695257 + (249315256139332416729675489149540958313084 : Int) * 7) * (979991825254860491651266099556399373879866799 : Int) = (141744038972241111438717171217818125833886845 : Int) * 7 * 139998832179265784521609442793771339125695257 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082P08LogY ^ 2) * q11EdgeS004G009082P08LogH4)) = N3.frac (141744038972241111438717171217818125833886845) (979991825254860491651266099556399373879866799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (979991825254860491651266099556399373879866799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (979991825254860491651266099556399373879866799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (141744038972241111438717171217818125833886845 : Int) * 979991825254860491651266099556399373879866799 = (141744038972241111438717171217818125833886845 : Int) * 979991825254860491651266099556399373879866799 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082P08LogY ^ 2) * q11EdgeS004G009082P08LogH4)) = q11EdgeS004G009082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P08LogY ^ 2) 3 2 q11EdgeS004G009082P08LogH4 q11EdgeS004G009082P08LogH3 q11EdgeS004G009082P08LogH4_exact hBridge32
theorem q11EdgeS004G009082P08LogH2_exact : hsum (q11EdgeS004G009082P08LogY ^ 2) 2 4 = q11EdgeS004G009082P08LogH2 := by
  have hBridge1 : q11EdgeS004G009082P08LogY = N3.frac (9887889551) (78607366287) := rfl
  have hInt2 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9887889551 : Int) * (9887889551 : Int) * (6179118034578584166369 : Int) = (97770359772774981601 : Int) * 78607366287 * 78607366287 := rfl
  have hBridge6 : (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogY) = N3.frac (97770359772774981601) (6179118034578584166369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P08LogY ^ 2) = (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogY) := pow_two q11EdgeS004G009082P08LogY
  have hBridge8 : (q11EdgeS004G009082P08LogY ^ 2) = N3.frac (97770359772774981601) (6179118034578584166369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P08LogH2 = N3.frac (6124776989601704121423700154085333041654515280432637273188130177056) (30277425805859464316899814866146140258613114898271347255260877414155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P08LogH3 = N3.frac (141744038972241111438717171217818125833886845) (979991825254860491651266099556399373879866799) := rfl
  have hInt19 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (979991825254860491651266099556399373879866799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6055485161171892863379962973229228051722622979654269451052175482831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97770359772774981601 : Int) * (141744038972241111438717171217818125833886845 : Int) * (6055485161171892863379962973229228051722622979654269451052175482831 : Int) = (13858365685962251608747436171220997986378460155673564427190938845 : Int) * 6179118034578584166369 * 979991825254860491651266099556399373879866799 := rfl
  have hBridge23 : ((q11EdgeS004G009082P08LogY ^ 2) * q11EdgeS004G009082P08LogH3) = N3.frac (13858365685962251608747436171220997986378460155673564427190938845) (6055485161171892863379962973229228051722622979654269451052175482831) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6055485161171892863379962973229228051722622979654269451052175482831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30277425805859464316899814866146140258613114898271347255260877414155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6055485161171892863379962973229228051722622979654269451052175482831 + (13858365685962251608747436171220997986378460155673564427190938845 : Int) * 5) * (30277425805859464316899814866146140258613114898271347255260877414155 : Int) = (6124776989601704121423700154085333041654515280432637273188130177056 : Int) * 5 * 6055485161171892863379962973229228051722622979654269451052175482831 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082P08LogY ^ 2) * q11EdgeS004G009082P08LogH3)) = N3.frac (6124776989601704121423700154085333041654515280432637273188130177056) (30277425805859464316899814866146140258613114898271347255260877414155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30277425805859464316899814866146140258613114898271347255260877414155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30277425805859464316899814866146140258613114898271347255260877414155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6124776989601704121423700154085333041654515280432637273188130177056 : Int) * 30277425805859464316899814866146140258613114898271347255260877414155 = (6124776989601704121423700154085333041654515280432637273188130177056 : Int) * 30277425805859464316899814866146140258613114898271347255260877414155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082P08LogY ^ 2) * q11EdgeS004G009082P08LogH3)) = q11EdgeS004G009082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P08LogY ^ 2) 2 3 q11EdgeS004G009082P08LogH3 q11EdgeS004G009082P08LogH2 q11EdgeS004G009082P08LogH3_exact hBridge32
theorem q11EdgeS004G009082P08LogH1_exact : hsum (q11EdgeS004G009082P08LogY ^ 2) 1 5 = q11EdgeS004G009082P08LogH1 := by
  have hBridge1 : q11EdgeS004G009082P08LogY = N3.frac (9887889551) (78607366287) := rfl
  have hInt2 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9887889551 : Int) * (9887889551 : Int) * (6179118034578584166369 : Int) = (97770359772774981601 : Int) * 78607366287 * 78607366287 := rfl
  have hBridge6 : (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogY) = N3.frac (97770359772774981601) (6179118034578584166369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P08LogY ^ 2) = (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogY) := pow_two q11EdgeS004G009082P08LogY
  have hBridge8 : (q11EdgeS004G009082P08LogY ^ 2) = N3.frac (97770359772774981601) (6179118034578584166369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P08LogH1 = N3.frac (62961417595668451637685587561933821676052198011880468835939832751161388917809500284197721) (187087787837601237999817583208027292774309319978079176405965630695312078379558371035553195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P08LogH2 = N3.frac (6124776989601704121423700154085333041654515280432637273188130177056) (30277425805859464316899814866146140258613114898271347255260877414155) := rfl
  have hInt19 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30277425805859464316899814866146140258613114898271347255260877414155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (187087787837601237999817583208027292774309319978079176405965630695312078379558371035553195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97770359772774981601 : Int) * (6124776989601704121423700154085333041654515280432637273188130177056 : Int) * (187087787837601237999817583208027292774309319978079176405965630695312078379558371035553195 : Int) = (598821649801372304413059825924724084615758019187410033951289186057362791290043272346656 : Int) * 6179118034578584166369 * 30277425805859464316899814866146140258613114898271347255260877414155 := rfl
  have hBridge23 : ((q11EdgeS004G009082P08LogY ^ 2) * q11EdgeS004G009082P08LogH2) = N3.frac (598821649801372304413059825924724084615758019187410033951289186057362791290043272346656) (187087787837601237999817583208027292774309319978079176405965630695312078379558371035553195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (187087787837601237999817583208027292774309319978079176405965630695312078379558371035553195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (187087787837601237999817583208027292774309319978079176405965630695312078379558371035553195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 187087787837601237999817583208027292774309319978079176405965630695312078379558371035553195 + (598821649801372304413059825924724084615758019187410033951289186057362791290043272346656 : Int) * 3) * (187087787837601237999817583208027292774309319978079176405965630695312078379558371035553195 : Int) = (62961417595668451637685587561933821676052198011880468835939832751161388917809500284197721 : Int) * 3 * 187087787837601237999817583208027292774309319978079176405965630695312078379558371035553195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082P08LogY ^ 2) * q11EdgeS004G009082P08LogH2)) = N3.frac (62961417595668451637685587561933821676052198011880468835939832751161388917809500284197721) (187087787837601237999817583208027292774309319978079176405965630695312078379558371035553195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (187087787837601237999817583208027292774309319978079176405965630695312078379558371035553195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (187087787837601237999817583208027292774309319978079176405965630695312078379558371035553195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62961417595668451637685587561933821676052198011880468835939832751161388917809500284197721 : Int) * 187087787837601237999817583208027292774309319978079176405965630695312078379558371035553195 = (62961417595668451637685587561933821676052198011880468835939832751161388917809500284197721 : Int) * 187087787837601237999817583208027292774309319978079176405965630695312078379558371035553195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082P08LogY ^ 2) * q11EdgeS004G009082P08LogH2)) = q11EdgeS004G009082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P08LogY ^ 2) 1 4 q11EdgeS004G009082P08LogH2 q11EdgeS004G009082P08LogH1 q11EdgeS004G009082P08LogH2_exact hBridge32
theorem q11EdgeS004G009082P08LogH0_exact : hsum (q11EdgeS004G009082P08LogY ^ 2) 0 6 = q11EdgeS004G009082P08LogH0 := by
  have hBridge1 : q11EdgeS004G009082P08LogY = N3.frac (9887889551) (78607366287) := rfl
  have hInt2 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9887889551 : Int) * (9887889551 : Int) * (6179118034578584166369 : Int) = (97770359772774981601 : Int) * 78607366287 * 78607366287 := rfl
  have hBridge6 : (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogY) = N3.frac (97770359772774981601) (6179118034578584166369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P08LogY ^ 2) = (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogY) := pow_two q11EdgeS004G009082P08LogY
  have hBridge8 : (q11EdgeS004G009082P08LogY ^ 2) = N3.frac (97770359772774981601) (6179118034578584166369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P08LogH0 = N3.frac (1162193284326866134474893989748448682426323263465700670773358439082896205530717699995722025959295507706650630276) (1156037523876733704789237766551783839700417374869649178769233751448310540727463084126983570866799770589829498955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P08LogH1 = N3.frac (62961417595668451637685587561933821676052198011880468835939832751161388917809500284197721) (187087787837601237999817583208027292774309319978079176405965630695312078379558371035553195) := rfl
  have hInt19 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (187087787837601237999817583208027292774309319978079176405965630695312078379558371035553195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1156037523876733704789237766551783839700417374869649178769233751448310540727463084126983570866799770589829498955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97770359772774981601 : Int) * (62961417595668451637685587561933821676052198011880468835939832751161388917809500284197721 : Int) * (1156037523876733704789237766551783839700417374869649178769233751448310540727463084126983570866799770589829498955 : Int) = (6155760450132429685656223196664842725905888596051492004124687634585664803254615868738455092495737116821131321 : Int) * 6179118034578584166369 * 187087787837601237999817583208027292774309319978079176405965630695312078379558371035553195 := rfl
  have hBridge23 : ((q11EdgeS004G009082P08LogY ^ 2) * q11EdgeS004G009082P08LogH1) = N3.frac (6155760450132429685656223196664842725905888596051492004124687634585664803254615868738455092495737116821131321) (1156037523876733704789237766551783839700417374869649178769233751448310540727463084126983570866799770589829498955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1156037523876733704789237766551783839700417374869649178769233751448310540727463084126983570866799770589829498955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1156037523876733704789237766551783839700417374869649178769233751448310540727463084126983570866799770589829498955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1156037523876733704789237766551783839700417374869649178769233751448310540727463084126983570866799770589829498955 + (6155760450132429685656223196664842725905888596051492004124687634585664803254615868738455092495737116821131321 : Int) * 1) * (1156037523876733704789237766551783839700417374869649178769233751448310540727463084126983570866799770589829498955 : Int) = (1162193284326866134474893989748448682426323263465700670773358439082896205530717699995722025959295507706650630276 : Int) * 1 * 1156037523876733704789237766551783839700417374869649178769233751448310540727463084126983570866799770589829498955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082P08LogY ^ 2) * q11EdgeS004G009082P08LogH1)) = N3.frac (1162193284326866134474893989748448682426323263465700670773358439082896205530717699995722025959295507706650630276) (1156037523876733704789237766551783839700417374869649178769233751448310540727463084126983570866799770589829498955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1156037523876733704789237766551783839700417374869649178769233751448310540727463084126983570866799770589829498955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1156037523876733704789237766551783839700417374869649178769233751448310540727463084126983570866799770589829498955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1162193284326866134474893989748448682426323263465700670773358439082896205530717699995722025959295507706650630276 : Int) * 1156037523876733704789237766551783839700417374869649178769233751448310540727463084126983570866799770589829498955 = (1162193284326866134474893989748448682426323263465700670773358439082896205530717699995722025959295507706650630276 : Int) * 1156037523876733704789237766551783839700417374869649178769233751448310540727463084126983570866799770589829498955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082P08LogY ^ 2) * q11EdgeS004G009082P08LogH1)) = q11EdgeS004G009082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P08LogY ^ 2) 0 5 q11EdgeS004G009082P08LogH1 q11EdgeS004G009082P08LogH0 q11EdgeS004G009082P08LogH1_exact hBridge32
theorem q11EdgeS004G009082P08LogP0_exact : (q11EdgeS004G009082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G009082P08LogP0 := by
  have hBridge1 : q11EdgeS004G009082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G009082P08LogP1_exact : (q11EdgeS004G009082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G009082P08LogP1 := by
  have hBridge1 : q11EdgeS004G009082P08LogP1 = N3.frac (97770359772774981601) (6179118034578584166369) := rfl
  have hBridge2 : q11EdgeS004G009082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082P08LogY = N3.frac (9887889551) (78607366287) := rfl
  have hInt4 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9887889551 : Int) * (9887889551 : Int) * (6179118034578584166369 : Int) = (97770359772774981601 : Int) * 78607366287 * 78607366287 := rfl
  have hBridge8 : (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogY) = N3.frac (97770359772774981601) (6179118034578584166369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P08LogY ^ 2) = (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogY) := pow_two q11EdgeS004G009082P08LogY
  have hBridge10 : (q11EdgeS004G009082P08LogY ^ 2) = N3.frac (97770359772774981601) (6179118034578584166369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (97770359772774981601 : Int) * (6179118034578584166369 : Int) = (97770359772774981601 : Int) * 1 * 6179118034578584166369 := rfl
  have hBridge15 : (q11EdgeS004G009082P08LogP0 * (q11EdgeS004G009082P08LogY ^ 2)) = N3.frac (97770359772774981601) (6179118034578584166369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97770359772774981601 : Int) * 6179118034578584166369 = (97770359772774981601 : Int) * 6179118034578584166369 := rfl
  have hBridge19 : (q11EdgeS004G009082P08LogP0 * (q11EdgeS004G009082P08LogY ^ 2)) = q11EdgeS004G009082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P08LogY ^ 2) 0 q11EdgeS004G009082P08LogP0 q11EdgeS004G009082P08LogP1 q11EdgeS004G009082P08LogP0_exact hBridge19
theorem q11EdgeS004G009082P08LogP2_exact : (q11EdgeS004G009082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G009082P08LogP2 := by
  have hBridge1 : q11EdgeS004G009082P08LogP2 = N3.frac (9559043250097856351877501706425888523201) (38181499685254304869529848034664910670644161) := rfl
  have hBridge2 : q11EdgeS004G009082P08LogP1 = N3.frac (97770359772774981601) (6179118034578584166369) := rfl
  have hBridge3 : q11EdgeS004G009082P08LogY = N3.frac (9887889551) (78607366287) := rfl
  have hInt4 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9887889551 : Int) * (9887889551 : Int) * (6179118034578584166369 : Int) = (97770359772774981601 : Int) * 78607366287 * 78607366287 := rfl
  have hBridge8 : (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogY) = N3.frac (97770359772774981601) (6179118034578584166369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P08LogY ^ 2) = (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogY) := pow_two q11EdgeS004G009082P08LogY
  have hBridge10 : (q11EdgeS004G009082P08LogY ^ 2) = N3.frac (97770359772774981601) (6179118034578584166369) := hBridge9.trans hBridge8
  have hInt11 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38181499685254304869529848034664910670644161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97770359772774981601 : Int) * (97770359772774981601 : Int) * (38181499685254304869529848034664910670644161 : Int) = (9559043250097856351877501706425888523201 : Int) * 6179118034578584166369 * 6179118034578584166369 := rfl
  have hBridge15 : (q11EdgeS004G009082P08LogP1 * (q11EdgeS004G009082P08LogY ^ 2)) = N3.frac (9559043250097856351877501706425888523201) (38181499685254304869529848034664910670644161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38181499685254304869529848034664910670644161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38181499685254304869529848034664910670644161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9559043250097856351877501706425888523201 : Int) * 38181499685254304869529848034664910670644161 = (9559043250097856351877501706425888523201 : Int) * 38181499685254304869529848034664910670644161 := rfl
  have hBridge19 : (q11EdgeS004G009082P08LogP1 * (q11EdgeS004G009082P08LogY ^ 2)) = q11EdgeS004G009082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P08LogY ^ 2) 1 q11EdgeS004G009082P08LogP1 q11EdgeS004G009082P08LogP2 q11EdgeS004G009082P08LogP1_exact hBridge19
theorem q11EdgeS004G009082P08LogP3_exact : (q11EdgeS004G009082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G009082P08LogP3 := by
  have hBridge1 : q11EdgeS004G009082P08LogP3 = N3.frac (934591097645583672371027849632049090796453706145729836624801) (235927993292411410261556998956982911106076219986529978612422421409) := rfl
  have hBridge2 : q11EdgeS004G009082P08LogP2 = N3.frac (9559043250097856351877501706425888523201) (38181499685254304869529848034664910670644161) := rfl
  have hBridge3 : q11EdgeS004G009082P08LogY = N3.frac (9887889551) (78607366287) := rfl
  have hInt4 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9887889551 : Int) * (9887889551 : Int) * (6179118034578584166369 : Int) = (97770359772774981601 : Int) * 78607366287 * 78607366287 := rfl
  have hBridge8 : (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogY) = N3.frac (97770359772774981601) (6179118034578584166369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P08LogY ^ 2) = (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogY) := pow_two q11EdgeS004G009082P08LogY
  have hBridge10 : (q11EdgeS004G009082P08LogY ^ 2) = N3.frac (97770359772774981601) (6179118034578584166369) := hBridge9.trans hBridge8
  have hInt11 : (38181499685254304869529848034664910670644161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (235927993292411410261556998956982911106076219986529978612422421409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9559043250097856351877501706425888523201 : Int) * (97770359772774981601 : Int) * (235927993292411410261556998956982911106076219986529978612422421409 : Int) = (934591097645583672371027849632049090796453706145729836624801 : Int) * 38181499685254304869529848034664910670644161 * 6179118034578584166369 := rfl
  have hBridge15 : (q11EdgeS004G009082P08LogP2 * (q11EdgeS004G009082P08LogY ^ 2)) = N3.frac (934591097645583672371027849632049090796453706145729836624801) (235927993292411410261556998956982911106076219986529978612422421409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (235927993292411410261556998956982911106076219986529978612422421409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (235927993292411410261556998956982911106076219986529978612422421409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (934591097645583672371027849632049090796453706145729836624801 : Int) * 235927993292411410261556998956982911106076219986529978612422421409 = (934591097645583672371027849632049090796453706145729836624801 : Int) * 235927993292411410261556998956982911106076219986529978612422421409 := rfl
  have hBridge19 : (q11EdgeS004G009082P08LogP2 * (q11EdgeS004G009082P08LogY ^ 2)) = q11EdgeS004G009082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P08LogY ^ 2) 2 q11EdgeS004G009082P08LogP2 q11EdgeS004G009082P08LogP3 q11EdgeS004G009082P08LogP2_exact hBridge19
theorem q11EdgeS004G009082P08LogP4_exact : (q11EdgeS004G009082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G009082P08LogP4 := by
  have hBridge1 : q11EdgeS004G009082P08LogP4 = N3.frac (91375307857241388699778090892950516057658205536906803646632777196006328715286401) (1457826918215074581816760388633978904734877818011006569397134784638795415944610683393921) := rfl
  have hBridge2 : q11EdgeS004G009082P08LogP3 = N3.frac (934591097645583672371027849632049090796453706145729836624801) (235927993292411410261556998956982911106076219986529978612422421409) := rfl
  have hBridge3 : q11EdgeS004G009082P08LogY = N3.frac (9887889551) (78607366287) := rfl
  have hInt4 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9887889551 : Int) * (9887889551 : Int) * (6179118034578584166369 : Int) = (97770359772774981601 : Int) * 78607366287 * 78607366287 := rfl
  have hBridge8 : (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogY) = N3.frac (97770359772774981601) (6179118034578584166369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P08LogY ^ 2) = (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogY) := pow_two q11EdgeS004G009082P08LogY
  have hBridge10 : (q11EdgeS004G009082P08LogY ^ 2) = N3.frac (97770359772774981601) (6179118034578584166369) := hBridge9.trans hBridge8
  have hInt11 : (235927993292411410261556998956982911106076219986529978612422421409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1457826918215074581816760388633978904734877818011006569397134784638795415944610683393921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (934591097645583672371027849632049090796453706145729836624801 : Int) * (97770359772774981601 : Int) * (1457826918215074581816760388633978904734877818011006569397134784638795415944610683393921 : Int) = (91375307857241388699778090892950516057658205536906803646632777196006328715286401 : Int) * 235927993292411410261556998956982911106076219986529978612422421409 * 6179118034578584166369 := rfl
  have hBridge15 : (q11EdgeS004G009082P08LogP3 * (q11EdgeS004G009082P08LogY ^ 2)) = N3.frac (91375307857241388699778090892950516057658205536906803646632777196006328715286401) (1457826918215074581816760388633978904734877818011006569397134784638795415944610683393921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1457826918215074581816760388633978904734877818011006569397134784638795415944610683393921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1457826918215074581816760388633978904734877818011006569397134784638795415944610683393921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91375307857241388699778090892950516057658205536906803646632777196006328715286401 : Int) * 1457826918215074581816760388633978904734877818011006569397134784638795415944610683393921 = (91375307857241388699778090892950516057658205536906803646632777196006328715286401 : Int) * 1457826918215074581816760388633978904734877818011006569397134784638795415944610683393921 := rfl
  have hBridge19 : (q11EdgeS004G009082P08LogP3 * (q11EdgeS004G009082P08LogY ^ 2)) = q11EdgeS004G009082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P08LogY ^ 2) 3 q11EdgeS004G009082P08LogP3 q11EdgeS004G009082P08LogP4 q11EdgeS004G009082P08LogP3_exact hBridge19
theorem q11EdgeS004G009082P08LogP5_exact : (q11EdgeS004G009082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G009082P08LogP5 := by
  have hBridge1 : q11EdgeS004G009082P08LogP5 = N3.frac (8933796723550563171001272054025106026775248161699440781003627282098916228012883257222965500220508001) (9008084601636886011344709869234679270392862661321941652747275985311510706967244811379092760001037173427242849) := rfl
  have hBridge2 : q11EdgeS004G009082P08LogP4 = N3.frac (91375307857241388699778090892950516057658205536906803646632777196006328715286401) (1457826918215074581816760388633978904734877818011006569397134784638795415944610683393921) := rfl
  have hBridge3 : q11EdgeS004G009082P08LogY = N3.frac (9887889551) (78607366287) := rfl
  have hInt4 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9887889551 : Int) * (9887889551 : Int) * (6179118034578584166369 : Int) = (97770359772774981601 : Int) * 78607366287 * 78607366287 := rfl
  have hBridge8 : (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogY) = N3.frac (97770359772774981601) (6179118034578584166369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P08LogY ^ 2) = (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogY) := pow_two q11EdgeS004G009082P08LogY
  have hBridge10 : (q11EdgeS004G009082P08LogY ^ 2) = N3.frac (97770359772774981601) (6179118034578584166369) := hBridge9.trans hBridge8
  have hInt11 : (1457826918215074581816760388633978904734877818011006569397134784638795415944610683393921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9008084601636886011344709869234679270392862661321941652747275985311510706967244811379092760001037173427242849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91375307857241388699778090892950516057658205536906803646632777196006328715286401 : Int) * (97770359772774981601 : Int) * (9008084601636886011344709869234679270392862661321941652747275985311510706967244811379092760001037173427242849 : Int) = (8933796723550563171001272054025106026775248161699440781003627282098916228012883257222965500220508001 : Int) * 1457826918215074581816760388633978904734877818011006569397134784638795415944610683393921 * 6179118034578584166369 := rfl
  have hBridge15 : (q11EdgeS004G009082P08LogP4 * (q11EdgeS004G009082P08LogY ^ 2)) = N3.frac (8933796723550563171001272054025106026775248161699440781003627282098916228012883257222965500220508001) (9008084601636886011344709869234679270392862661321941652747275985311510706967244811379092760001037173427242849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9008084601636886011344709869234679270392862661321941652747275985311510706967244811379092760001037173427242849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9008084601636886011344709869234679270392862661321941652747275985311510706967244811379092760001037173427242849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8933796723550563171001272054025106026775248161699440781003627282098916228012883257222965500220508001 : Int) * 9008084601636886011344709869234679270392862661321941652747275985311510706967244811379092760001037173427242849 = (8933796723550563171001272054025106026775248161699440781003627282098916228012883257222965500220508001 : Int) * 9008084601636886011344709869234679270392862661321941652747275985311510706967244811379092760001037173427242849 := rfl
  have hBridge19 : (q11EdgeS004G009082P08LogP4 * (q11EdgeS004G009082P08LogY ^ 2)) = q11EdgeS004G009082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P08LogY ^ 2) 4 q11EdgeS004G009082P08LogP4 q11EdgeS004G009082P08LogP5 q11EdgeS004G009082P08LogP4_exact hBridge19
theorem q11EdgeS004G009082P08LogP6_exact : (q11EdgeS004G009082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G009082P08LogP6 := by
  have hBridge1 : q11EdgeS004G009082P08LogP6 = N3.frac (873460519798376914549833296042398239547726412916760986777459442105072456361997077448474859892611761207703190915648289601) (55662018018984123392121928489200744894279813841144983532414921075896715671802425372456141663261755686809385355716220248462781545281) := rfl
  have hBridge2 : q11EdgeS004G009082P08LogP5 = N3.frac (8933796723550563171001272054025106026775248161699440781003627282098916228012883257222965500220508001) (9008084601636886011344709869234679270392862661321941652747275985311510706967244811379092760001037173427242849) := rfl
  have hBridge3 : q11EdgeS004G009082P08LogY = N3.frac (9887889551) (78607366287) := rfl
  have hInt4 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9887889551 : Int) * (9887889551 : Int) * (6179118034578584166369 : Int) = (97770359772774981601 : Int) * 78607366287 * 78607366287 := rfl
  have hBridge8 : (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogY) = N3.frac (97770359772774981601) (6179118034578584166369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P08LogY ^ 2) = (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogY) := pow_two q11EdgeS004G009082P08LogY
  have hBridge10 : (q11EdgeS004G009082P08LogY ^ 2) = N3.frac (97770359772774981601) (6179118034578584166369) := hBridge9.trans hBridge8
  have hInt11 : (9008084601636886011344709869234679270392862661321941652747275985311510706967244811379092760001037173427242849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55662018018984123392121928489200744894279813841144983532414921075896715671802425372456141663261755686809385355716220248462781545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8933796723550563171001272054025106026775248161699440781003627282098916228012883257222965500220508001 : Int) * (97770359772774981601 : Int) * (55662018018984123392121928489200744894279813841144983532414921075896715671802425372456141663261755686809385355716220248462781545281 : Int) = (873460519798376914549833296042398239547726412916760986777459442105072456361997077448474859892611761207703190915648289601 : Int) * 9008084601636886011344709869234679270392862661321941652747275985311510706967244811379092760001037173427242849 * 6179118034578584166369 := rfl
  have hBridge15 : (q11EdgeS004G009082P08LogP5 * (q11EdgeS004G009082P08LogY ^ 2)) = N3.frac (873460519798376914549833296042398239547726412916760986777459442105072456361997077448474859892611761207703190915648289601) (55662018018984123392121928489200744894279813841144983532414921075896715671802425372456141663261755686809385355716220248462781545281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55662018018984123392121928489200744894279813841144983532414921075896715671802425372456141663261755686809385355716220248462781545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (55662018018984123392121928489200744894279813841144983532414921075896715671802425372456141663261755686809385355716220248462781545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (873460519798376914549833296042398239547726412916760986777459442105072456361997077448474859892611761207703190915648289601 : Int) * 55662018018984123392121928489200744894279813841144983532414921075896715671802425372456141663261755686809385355716220248462781545281 = (873460519798376914549833296042398239547726412916760986777459442105072456361997077448474859892611761207703190915648289601 : Int) * 55662018018984123392121928489200744894279813841144983532414921075896715671802425372456141663261755686809385355716220248462781545281 := rfl
  have hBridge19 : (q11EdgeS004G009082P08LogP5 * (q11EdgeS004G009082P08LogY ^ 2)) = q11EdgeS004G009082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P08LogY ^ 2) 5 q11EdgeS004G009082P08LogP5 q11EdgeS004G009082P08LogP6 q11EdgeS004G009082P08LogP5_exact hBridge19
def q11EdgeS004G009082P08LogPositive : QI := ⟨((278084391825 : Rat) / 1099511627776), ((278084391835 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G009082P08LogPositive_exact : logPos q11EdgeS004G009082P08LogArgument q11EdgeS004G009082P08LogK = q11EdgeS004G009082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G009082P08LogArgument q11EdgeS004G009082P08LogK q11EdgeS004G009082P08LogDown q11EdgeS004G009082P08LogUp q11EdgeS004G009082P08LogY q11EdgeS004G009082P08LogH0 q11EdgeS004G009082P08LogP6 q11EdgeS004G009082P08LogPositive
    q11EdgeS004G009082P08LogDown_exact q11EdgeS004G009082P08LogUp_exact q11EdgeS004G009082P08LogY_exact q11EdgeS004G009082P08LogH0_exact q11EdgeS004G009082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P08LogDown = N3.frac (44247627919) (34359738368) := rfl
  have hBridge5 : q11EdgeS004G009082P08LogUp = N3.frac (1415924093409) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G009082P08LogY = N3.frac (9887889551) (78607366287) := rfl
  have hBridge7 : q11EdgeS004G009082P08LogH0 = N3.frac (1162193284326866134474893989748448682426323263465700670773358439082896205530717699995722025959295507706650630276) (1156037523876733704789237766551783839700417374869649178769233751448310540727463084126983570866799770589829498955) := rfl
  have hBridge8 : q11EdgeS004G009082P08LogP6 = N3.frac (873460519798376914549833296042398239547726412916760986777459442105072456361997077448474859892611761207703190915648289601) (55662018018984123392121928489200744894279813841144983532414921075896715671802425372456141663261755686809385355716220248462781545281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (44247627919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44247627918 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G009082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (78607366287 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78607366286 rfl
  have hInt15 : (0 : Int) * 78607366287 ≤ (9887889551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9887889551 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G009082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1156037523876733704789237766551783839700417374869649178769233751448310540727463084126983570866799770589829498955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (90873065080894914569526139250869869240578000933157501874701901346420463422286722094240493175557751654242297461233368730085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9887889551 : Int) * (1162193284326866134474893989748448682426323263465700670773358439082896205530717699995722025959295507706650630276 : Int) * (90873065080894914569526139250869869240578000933157501874701901346420463422286722094240493175557751654242297461233368730085 : Int) = (11491638832337991719650065153066386845422959124170721709433581998985439413484731955318452565183468801973830740313624646076 : Int) * 78607366287 * 1156037523876733704789237766551783839700417374869649178769233751448310540727463084126983570866799770589829498955 := rfl
  have hBridge21 : (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogH0) = N3.frac (11491638832337991719650065153066386845422959124170721709433581998985439413484731955318452565183468801973830740313624646076) (90873065080894914569526139250869869240578000933157501874701901346420463422286722094240493175557751654242297461233368730085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (90873065080894914569526139250869869240578000933157501874701901346420463422286722094240493175557751654242297461233368730085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (90873065080894914569526139250869869240578000933157501874701901346420463422286722094240493175557751654242297461233368730085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (11491638832337991719650065153066386845422959124170721709433581998985439413484731955318452565183468801973830740313624646076 : Int) * (90873065080894914569526139250869869240578000933157501874701901346420463422286722094240493175557751654242297461233368730085 : Int) = (22983277664675983439300130306132773690845918248341443418867163997970878826969463910636905130366937603947661480627249292152 : Int) * 1 * 90873065080894914569526139250869869240578000933157501874701901346420463422286722094240493175557751654242297461233368730085 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogH0)) = N3.frac (22983277664675983439300130306132773690845918248341443418867163997970878826969463910636905130366937603947661480627249292152) (90873065080894914569526139250869869240578000933157501874701901346420463422286722094240493175557751654242297461233368730085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (55662018018984123392121928489200744894279813841144983532414921075896715671802425372456141663261755686809385355716220248462781545281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4375444638691879107122133362915423477777898417681056152005122838677209255793666528747642328566778240431730609006118714298080017616767443341647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9887889551 : Int) * (873460519798376914549833296042398239547726412916760986777459442105072456361997077448474859892611761207703190915648289601 : Int) * (4375444638691879107122133362915423477777898417681056152005122838677209255793666528747642328566778240431730609006118714298080017616767443341647 : Int) = (8636681146925399720136916516729519205804758964086352393921290379917035385359694375595312308018344815745355522164196845136749859151 : Int) * 78607366287 * 55662018018984123392121928489200744894279813841144983532414921075896715671802425372456141663261755686809385355716220248462781545281 := rfl
  have hBridge31 : (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogP6) = N3.frac (8636681146925399720136916516729519205804758964086352393921290379917035385359694375595312308018344815745355522164196845136749859151) (4375444638691879107122133362915423477777898417681056152005122838677209255793666528747642328566778240431730609006118714298080017616767443341647) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (78607366287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (9887889551 : Int) * (9887889551 : Int) * (6179118034578584166369 : Int) = (97770359772774981601 : Int) * 78607366287 * 78607366287 := rfl
  have hBridge36 : (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogY) = N3.frac (97770359772774981601) (6179118034578584166369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G009082P08LogY ^ 2) = (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogY) := pow_two q11EdgeS004G009082P08LogY
  have hBridge38 : (q11EdgeS004G009082P08LogY ^ 2) = N3.frac (97770359772774981601) (6179118034578584166369) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6179118034578584166369 - (97770359772774981601 : Int) * 1) * (6179118034578584166369 : Int) = (6081347674805809184768 : Int) * 1 * 6179118034578584166369 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G009082P08LogY ^ 2)) = N3.frac (6081347674805809184768) (6179118034578584166369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4375444638691879107122133362915423477777898417681056152005122838677209255793666528747642328566778240431730609006118714298080017616767443341647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6179118034578584166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4306213270380602034124845485428242434093634295776873675572196132796585903372239524837606172645988925837349407240225775770388822175154316509184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6081347674805809184768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (8636681146925399720136916516729519205804758964086352393921290379917035385359694375595312308018344815745355522164196845136749859151 : Int) * 6179118034578584166369 * (4306213270380602034124845485428242434093634295776873675572196132796585903372239524837606172645988925837349407240225775770388822175154316509184 : Int) = (8636681146925399720136916516729519205804758964086352393921290379917035385359694375595312308018344815745355522164196845136749859151 : Int) * 4375444638691879107122133362915423477777898417681056152005122838677209255793666528747642328566778240431730609006118714298080017616767443341647 * (6081347674805809184768 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogP6) / ((1 : Rat) - (q11EdgeS004G009082P08LogY ^ 2))) = N3.frac (8636681146925399720136916516729519205804758964086352393921290379917035385359694375595312308018344815745355522164196845136749859151) (4306213270380602034124845485428242434093634295776873675572196132796585903372239524837606172645988925837349407240225775770388822175154316509184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4306213270380602034124845485428242434093634295776873675572196132796585903372239524837606172645988925837349407240225775770388822175154316509184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2153106635190301017062422742714121217046817147888436837786098066398292951686119762418803086322994462918674703620112887885194411087577158254592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (8636681146925399720136916516729519205804758964086352393921290379917035385359694375595312308018344815745355522164196845136749859151 : Int) * (2153106635190301017062422742714121217046817147888436837786098066398292951686119762418803086322994462918674703620112887885194411087577158254592 : Int) = (8636681146925399720136916516729519205804758964086352393921290379917035385359694375595312308018344815745355522164196845136749859151 : Int) * 1 * 4306213270380602034124845485428242434093634295776873675572196132796585903372239524837606172645988925837349407240225775770388822175154316509184 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogP6) / ((1 : Rat) - (q11EdgeS004G009082P08LogY ^ 2)))) = N3.frac (8636681146925399720136916516729519205804758964086352393921290379917035385359694375595312308018344815745355522164196845136749859151) (2153106635190301017062422742714121217046817147888436837786098066398292951686119762418803086322994462918674703620112887885194411087577158254592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G009082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G009082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G009082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G009082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1415924093409 : Int) * 34359738368 - (44247627919 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge70 : (q11EdgeS004G009082P08LogUp - q11EdgeS004G009082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1415924093408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (44247627919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 34359738368 * (1415924093408 : Int) = (1 : Int) * 1099511627776 * (44247627919 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G009082P08LogUp - q11EdgeS004G009082P08LogDown) / q11EdgeS004G009082P08LogDown) = N3.frac (1) (1415924093408) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (90873065080894914569526139250869869240578000933157501874701901346420463422286722094240493175557751654242297461233368730085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2153106635190301017062422742714121217046817147888436837786098066398292951686119762418803086322994462918674703620112887885194411087577158254592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (75358732231660535597184795994994242596638600176095289322513432323940253309014191684658108021304806202153614626703951075981804388065200538910720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((22983277664675983439300130306132773690845918248341443418867163997970878826969463910636905130366937603947661480627249292152 : Int) * 2153106635190301017062422742714121217046817147888436837786098066398292951686119762418803086322994462918674703620112887885194411087577158254592 - (8636681146925399720136916516729519205804758964086352393921290379917035385359694375595312308018344815745355522164196845136749859151 : Int) * 90873065080894914569526139250869869240578000933157501874701901346420463422286722094240493175557751654242297461233368730085) * (75358732231660535597184795994994242596638600176095289322513432323940253309014191684658108021304806202153614626703951075981804388065200538910720 : Int) = (19059450297719567990382998015866374926612908737414912410046999745781276588350495301841064703987250136177419265215690770373024642035210324976179 : Int) * 90873065080894914569526139250869869240578000933157501874701901346420463422286722094240493175557751654242297461233368730085 * 2153106635190301017062422742714121217046817147888436837786098066398292951686119762418803086322994462918674703620112887885194411087577158254592 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogP6) / ((1 : Rat) - (q11EdgeS004G009082P08LogY ^ 2))))) = N3.frac (19059450297719567990382998015866374926612908737414912410046999745781276588350495301841064703987250136177419265215690770373024642035210324976179) (75358732231660535597184795994994242596638600176095289322513432323940253309014191684658108021304806202153614626703951075981804388065200538910720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G009082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (75358732231660535597184795994994242596638600176095289322513432323940253309014191684658108021304806202153614626703951075981804388065200538910720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (75358732231660535597184795994994242596638600176095289322513432323940253309014191684658108021304806202153614626703951075981804388065200538910720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((19059450297719567990382998015866374926612908737414912410046999745781276588350495301841064703987250136177419265215690770373024642035210324976179 : Int) * 1 + (0 : Int) * 75358732231660535597184795994994242596638600176095289322513432323940253309014191684658108021304806202153614626703951075981804388065200538910720) * (75358732231660535597184795994994242596638600176095289322513432323940253309014191684658108021304806202153614626703951075981804388065200538910720 : Int) = (19059450297719567990382998015866374926612908737414912410046999745781276588350495301841064703987250136177419265215690770373024642035210324976179 : Int) * 75358732231660535597184795994994242596638600176095289322513432323940253309014191684658108021304806202153614626703951075981804388065200538910720 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogP6) / ((1 : Rat) - (q11EdgeS004G009082P08LogY ^ 2))))) + ((q11EdgeS004G009082P08LogK : Rat) * L2.lo)) = N3.frac (19059450297719567990382998015866374926612908737414912410046999745781276588350495301841064703987250136177419265215690770373024642035210324976179) (75358732231660535597184795994994242596638600176095289322513432323940253309014191684658108021304806202153614626703951075981804388065200538910720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (90873065080894914569526139250869869240578000933157501874701901346420463422286722094240493175557751654242297461233368730085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2153106635190301017062422742714121217046817147888436837786098066398292951686119762418803086322994462918674703620112887885194411087577158254592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (75358732231660535597184795994994242596638600176095289322513432323940253309014191684658108021304806202153614626703951075981804388065200538910720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((22983277664675983439300130306132773690845918248341443418867163997970878826969463910636905130366937603947661480627249292152 : Int) * 2153106635190301017062422742714121217046817147888436837786098066398292951686119762418803086322994462918674703620112887885194411087577158254592 + (8636681146925399720136916516729519205804758964086352393921290379917035385359694375595312308018344815745355522164196845136749859151 : Int) * 90873065080894914569526139250869869240578000933157501874701901346420463422286722094240493175557751654242297461233368730085) * (75358732231660535597184795994994242596638600176095289322513432323940253309014191684658108021304806202153614626703951075981804388065200538910720 : Int) = (19059450298324135670667775996275959082783975081821245537533044413355766914944687778816243310278921997738703402317865656924518421194782815116749 : Int) * 90873065080894914569526139250869869240578000933157501874701901346420463422286722094240493175557751654242297461233368730085 * 2153106635190301017062422742714121217046817147888436837786098066398292951686119762418803086322994462918674703620112887885194411087577158254592 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogP6) / ((1 : Rat) - (q11EdgeS004G009082P08LogY ^ 2))))) = N3.frac (19059450298324135670667775996275959082783975081821245537533044413355766914944687778816243310278921997738703402317865656924518421194782815116749) (75358732231660535597184795994994242596638600176095289322513432323940253309014191684658108021304806202153614626703951075981804388065200538910720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (75358732231660535597184795994994242596638600176095289322513432323940253309014191684658108021304806202153614626703951075981804388065200538910720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1415924093408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (75358732231660535597184795994994242596638600176095289322513432323940253309014191684658108021304806202153614626703951075981804388065200538910720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((19059450298324135670667775996275959082783975081821245537533044413355766914944687778816243310278921997738703402317865656924518421194782815116749 : Int) * 1415924093408 + (1 : Int) * 75358732231660535597184795994994242596638600176095289322513432323940253309014191684658108021304806202153614626703951075981804388065200538910720) * (75358732231660535597184795994994242596638600176095289322513432323940253309014191684658108021304806202153614626703951075981804388065200538910720 : Int) = (19059450298377357967387283712524435721824833449267619928916449270524253736221764268415864088769349754304330456397083007004868577538367923248589 : Int) * 75358732231660535597184795994994242596638600176095289322513432323940253309014191684658108021304806202153614626703951075981804388065200538910720 * 1415924093408 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogP6) / ((1 : Rat) - (q11EdgeS004G009082P08LogY ^ 2))))) + ((q11EdgeS004G009082P08LogUp - q11EdgeS004G009082P08LogDown) / q11EdgeS004G009082P08LogDown)) = N3.frac (19059450298377357967387283712524435721824833449267619928916449270524253736221764268415864088769349754304330456397083007004868577538367923248589) (75358732231660535597184795994994242596638600176095289322513432323940253309014191684658108021304806202153614626703951075981804388065200538910720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G009082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (75358732231660535597184795994994242596638600176095289322513432323940253309014191684658108021304806202153614626703951075981804388065200538910720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (75358732231660535597184795994994242596638600176095289322513432323940253309014191684658108021304806202153614626703951075981804388065200538910720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((19059450298377357967387283712524435721824833449267619928916449270524253736221764268415864088769349754304330456397083007004868577538367923248589 : Int) * 1 + (0 : Int) * 75358732231660535597184795994994242596638600176095289322513432323940253309014191684658108021304806202153614626703951075981804388065200538910720) * (75358732231660535597184795994994242596638600176095289322513432323940253309014191684658108021304806202153614626703951075981804388065200538910720 : Int) = (19059450298377357967387283712524435721824833449267619928916449270524253736221764268415864088769349754304330456397083007004868577538367923248589 : Int) * 75358732231660535597184795994994242596638600176095289322513432323940253309014191684658108021304806202153614626703951075981804388065200538910720 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogP6) / ((1 : Rat) - (q11EdgeS004G009082P08LogY ^ 2))))) + ((q11EdgeS004G009082P08LogUp - q11EdgeS004G009082P08LogDown) / q11EdgeS004G009082P08LogDown)) + ((q11EdgeS004G009082P08LogK : Rat) * L2.hi)) = N3.frac (19059450298377357967387283712524435721824833449267619928916449270524253736221764268415864088769349754304330456397083007004868577538367923248589) (75358732231660535597184795994994242596638600176095289322513432323940253309014191684658108021304806202153614626703951075981804388065200538910720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (75358732231660535597184795994994242596638600176095289322513432323940253309014191684658108021304806202153614626703951075981804388065200538910720 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (278084391825 : Int) * 75358732231660535597184795994994242596638600176095289322513432323940253309014191684658108021304806202153614626703951075981804388065200538910720 ≤ (19059450297719567990382998015866374926612908737414912410046999745781276588350495301841064703987250136177419265215690770373024642035210324976179 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17064970476618085695546473601717908840406863768675758952807881446877683220987350162259819103135993939733375380149320863466237611430701541883904 rfl
  have hInt114 : (19059450297719567990382998015866374926612908737414912410046999745781276588350495301841064703987250136177419265215690770373024642035210324976179 : Int) * 1099511627776 < ((278084391825 : Int)+1) * 75358732231660535597184795994994242596638600176095289322513432323940253309014191684658108021304806202153614626703951075981804388065200538910720 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58293761755042449901638322393276333756231736407419530369705550877062570088026841522398288918168812262420239246554630212515566776634498997026815 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogP6) / ((1 : Rat) - (q11EdgeS004G009082P08LogY ^ 2))))) + ((q11EdgeS004G009082P08LogK : Rat) * L2.lo))) = N3.frac (278084391825) 1099511627776 := root129_rdn_cert (278084391825 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (75358732231660535597184795994994242596638600176095289322513432323940253309014191684658108021304806202153614626703951075981804388065200538910720 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((278084391835 : Int)-1) * 75358732231660535597184795994994242596638600176095289322513432323940253309014191684658108021304806202153614626703951075981804388065200538910720 < (19059450298377357967387283712524435721824833449267619928916449270524253736221764268415864088769349754304330456397083007004868577538367923248589 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62084108742393039781541897861802052285789667008800837237407382411724198181230631822746561105100858087194558320821862341100766583204101262147583 rfl
  have hInt118 : (19059450298377357967387283712524435721824833449267619928916449270524253736221764268415864088769349754304330456397083007004868577538367923248589 : Int) * 1099511627776 ≤ (278084391835 : Int) * 75358732231660535597184795994994242596638600176095289322513432323940253309014191684658108021304806202153614626703951075981804388065200538910720 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13274623489267495815642898133192190310848933167294452085106049912216055127783559861911546916203948114959056305882088734881037804861099276763136 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogP6) / ((1 : Rat) - (q11EdgeS004G009082P08LogY ^ 2))))) + ((q11EdgeS004G009082P08LogUp - q11EdgeS004G009082P08LogDown) / q11EdgeS004G009082P08LogDown)) + ((q11EdgeS004G009082P08LogK : Rat) * L2.hi))) = N3.frac (278084391835) 1099511627776 := root129_rup_cert (278084391835 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G009082P08LogPositive.lo = N3.frac (278084391825) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G009082P08LogPositive.hi = N3.frac (278084391835) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (278084391825 : Int) * 1099511627776 = (278084391825 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogP6) / ((1 : Rat) - (q11EdgeS004G009082P08LogY ^ 2))))) + ((q11EdgeS004G009082P08LogK : Rat) * L2.lo))) = q11EdgeS004G009082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (278084391835 : Int) * 1099511627776 = (278084391835 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G009082P08LogY * q11EdgeS004G009082P08LogP6) / ((1 : Rat) - (q11EdgeS004G009082P08LogY ^ 2))))) + ((q11EdgeS004G009082P08LogUp - q11EdgeS004G009082P08LogDown) / q11EdgeS004G009082P08LogDown)) + ((q11EdgeS004G009082P08LogK : Rat) * L2.hi))) = q11EdgeS004G009082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G009082P08LogValue : QI := ⟨((278084391825 : Rat) / 1099511627776), ((278084391835 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G009082P08LogValue_exact : logI q11EdgeS004G009082P08LogArgument = q11EdgeS004G009082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G009082P08LogArgument q11EdgeS004G009082P08LogK q11EdgeS004G009082P08LogPositive q11EdgeS004G009082P08LogValue q11EdgeS004G009082P08LogK_exact q11EdgeS004G009082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P08LogArgument = N3.frac (9480067048634868649606923413255761208561) (7361583859325835640989132708864025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7361583859325835640989132708864025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7361583859325835640989132708864024999999 rfl
  have hInt7 : (0 : Int) * 7361583859325835640989132708864025000000 < (9480067048634868649606923413255761208561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9480067048634868649606923413255761208560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G009082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082P08LogPositive.lo = N3.frac (278084391825) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G009082P08LogPositive.hi = N3.frac (278084391835) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G009082P08LogValue.lo = N3.frac (278084391825) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G009082P08LogValue.hi = N3.frac (278084391835) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (278084391825 : Int) * 1099511627776 = (278084391825 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G009082P08LogPositive.lo = q11EdgeS004G009082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (278084391835 : Int) * 1099511627776 = (278084391835 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G009082P08LogPositive.hi = q11EdgeS004G009082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G009082P08AtanMagnitude : Rat := ((79597673090453578919 : Rat) / 56073857431250000000)
def q11EdgeS004G009082P08AtanReduced : Rat := ((56073857431250000000 : Rat) / 79597673090453578919)
def q11EdgeS004G009082P08AtanRatio : Rat := ((-14497589546360736757 : Rat) / 486612264655564315676)
def q11EdgeS004G009082P08AtanDown : Rat := ((-32757637731 : Rat) / 1099511627776)
def q11EdgeS004G009082P08AtanUp : Rat := ((-16378818865 : Rat) / 549755813888)
def q11EdgeS004G009082P08AtanIndex : Nat := 3
theorem q11EdgeS004G009082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G009082P08AtanArgument = q11EdgeS004G009082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G009082P08AtanArgument = N3.frac (79597673090453578919) (56073857431250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt5 : (0 : Int) * 56073857431250000000 ≤ (79597673090453578919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79597673090453578919 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G009082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G009082P08AtanMagnitude = N3.frac (79597673090453578919) (56073857431250000000) := rfl
  have hInt8 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79597673090453578919 : Int) * 56073857431250000000 = (79597673090453578919 : Int) * 56073857431250000000 := rfl
  have hBridge11 : q11EdgeS004G009082P08AtanArgument = q11EdgeS004G009082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G009082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G009082P08AtanMagnitude = q11EdgeS004G009082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G009082P08AtanMagnitude = N3.frac (79597673090453578919) (56073857431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt5 : (1 : Int) * 56073857431250000000 < (79597673090453578919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23523815659203578918 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G009082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79597673090453578919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79597673090453578919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 56073857431250000000 * (79597673090453578919 : Int) = (56073857431250000000 : Int) * 1 * (79597673090453578919 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G009082P08AtanMagnitude) = N3.frac (56073857431250000000) (79597673090453578919) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G009082P08AtanReduced = N3.frac (56073857431250000000) (79597673090453578919) := rfl
  have hInt14 : (79597673090453578919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79597673090453578919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (56073857431250000000 : Int) * 79597673090453578919 = (56073857431250000000 : Int) * 79597673090453578919 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G009082P08AtanMagnitude) = q11EdgeS004G009082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G009082P08AtanIndex_exact : atIdx q11EdgeS004G009082P08AtanReduced = q11EdgeS004G009082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G009082P08AtanReduced = N3.frac (56073857431250000000) (79597673090453578919) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (79597673090453578919 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79597673090453578918 rfl
  have hInt12 : (1 : Int) * 79597673090453578919 ≤ (56073857431250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 368993186359546421081 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G009082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (79597673090453578919 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79597673090453578918 rfl
  have hInt24 : (3 : Int) * 79597673090453578919 ≤ (56073857431250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 209797840178639263243 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G009082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (79597673090453578919 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79597673090453578918 rfl
  have hInt36 : (5 : Int) * 79597673090453578919 ≤ (56073857431250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50602493997732105405 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G009082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G009082P08AtanIndex]
theorem q11EdgeS004G009082P08AtanRatio_exact : (q11EdgeS004G009082P08AtanReduced - (q11EdgeS004G009082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G009082P08AtanReduced * ((q11EdgeS004G009082P08AtanIndex : Rat) / 4)) = q11EdgeS004G009082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G009082P08AtanReduced = N3.frac (56073857431250000000) (79597673090453578919) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G009082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G009082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G009082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G009082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (79597673090453578919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (318390692361814315676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((56073857431250000000 : Int) * 4 - (3 : Int) * 79597673090453578919) * (318390692361814315676 : Int) = (-14497589546360736757 : Int) * 79597673090453578919 * 4 := rfl
  have hBridge16 : (q11EdgeS004G009082P08AtanReduced - ((q11EdgeS004G009082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-14497589546360736757) (318390692361814315676) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (79597673090453578919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (79597673090453578919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56073857431250000000 : Int) * (3 : Int) * (79597673090453578919 : Int) = (42055393073437500000 : Int) * 79597673090453578919 * 4 := rfl
  have hBridge22 : (q11EdgeS004G009082P08AtanReduced * ((q11EdgeS004G009082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (42055393073437500000) (79597673090453578919) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (79597673090453578919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79597673090453578919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 79597673090453578919 + (42055393073437500000 : Int) * 1) * (79597673090453578919 : Int) = (121653066163891078919 : Int) * 1 * 79597673090453578919 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G009082P08AtanReduced * ((q11EdgeS004G009082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (121653066163891078919) (79597673090453578919) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (318390692361814315676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (79597673090453578919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (486612264655564315676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (121653066163891078919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-14497589546360736757 : Int) * 79597673090453578919 * (486612264655564315676 : Int) = (-14497589546360736757 : Int) * 318390692361814315676 * (121653066163891078919 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G009082P08AtanReduced - ((q11EdgeS004G009082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082P08AtanReduced * ((q11EdgeS004G009082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-14497589546360736757) (486612264655564315676) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G009082P08AtanRatio = N3.frac (-14497589546360736757) (486612264655564315676) := rfl
  have hInt35 : (486612264655564315676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (486612264655564315676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-14497589546360736757 : Int) * 486612264655564315676 = (-14497589546360736757 : Int) * 486612264655564315676 := rfl
  have hBridge38 : ((q11EdgeS004G009082P08AtanReduced - ((q11EdgeS004G009082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082P08AtanReduced * ((q11EdgeS004G009082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G009082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G009082P08AtanDown_exact : rdn q11EdgeS004G009082P08AtanRatio = q11EdgeS004G009082P08AtanDown := by
  have hBridge1 : q11EdgeS004G009082P08AtanRatio = N3.frac (-14497589546360736757) (486612264655564315676) := rfl
  have hInt2 : 0 < (486612264655564315676 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-32757637731 : Int) * 486612264655564315676 ≤ (-14497589546360736757 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101056257701627008724 rfl
  have hInt4 : (-14497589546360736757 : Int) * 1099511627776 < ((-32757637731 : Int)+1) * 486612264655564315676 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 385556006953937306951 rfl
  have hBridge5 : (rdn q11EdgeS004G009082P08AtanRatio) = N3.frac (-32757637731) 1099511627776 := root129_rdn_cert (-32757637731 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082P08AtanDown = N3.frac (-32757637731) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-32757637731 : Int) * 1099511627776 = (-32757637731 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G009082P08AtanRatio) = q11EdgeS004G009082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G009082P08AtanUp_exact : rup q11EdgeS004G009082P08AtanRatio = q11EdgeS004G009082P08AtanUp := by
  have hBridge1 : q11EdgeS004G009082P08AtanRatio = N3.frac (-14497589546360736757) (486612264655564315676) := rfl
  have hInt2 : 0 < (486612264655564315676 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-32757637730 : Int)-1) * 486612264655564315676 < (-14497589546360736757 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101056257701627008723 rfl
  have hInt4 : (-14497589546360736757 : Int) * 1099511627776 ≤ (-32757637730 : Int) * 486612264655564315676 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 385556006953937306952 rfl
  have hBridge5 : (rup q11EdgeS004G009082P08AtanRatio) = N3.frac (-32757637730) 1099511627776 := root129_rup_cert (-32757637730 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082P08AtanUp = N3.frac (-16378818865) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-32757637730 : Int) * 549755813888 = (-16378818865 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G009082P08AtanRatio) = q11EdgeS004G009082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G009082P08AtanH0 : Rat := ((141981744774294981443015322188974891834520050637475198954050451460372994842567180324686497585870579910383843429341710798451 : Rat) / (55 * 2 ^ 400))
def q11EdgeS004G009082P08AtanH1 : Rat := ((117416760664783892321166716429362353008499459066596605067910297238231330836339700783616681590771567 : Rat) / (165 * 2 ^ 320))
def q11EdgeS004G009082P08AtanH2 : Rat := ((19423003989040586421560036831822366736550348352523539775110993241477137411 : Rat) / (55 * 2 ^ 240))
def q11EdgeS004G009082P08AtanH3 : Rat := ((16065427347687876290877237762624386520371541749175 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G009082P08AtanH4 : Rat := ((13288526450293482008312687 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G009082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082P08AtanP1 : Rat := ((1073062829715434828361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G009082P08AtanP2 : Rat := ((1151463836516896283284215180169933529946321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G009082P08AtanP3 : Rat := ((1235593042727811564282909608785774895191622516212034018178409881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G009082P08AtanP4 : Rat := ((1325868966806209650596351946888841217998829474106384806482021431305577176089141435041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G009082P08AtanP5 : Rat := ((1422740705352951259132199964931580542332795978918354276112424762595075010990474423583589166803411065997801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G009082P08AtanP6 : Rat := ((1526690167237371573959907337365226923916139857030264785268129403763007585127378240454640767146306691417843443870493801638434161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G009082P08AtanH6_exact : hsum (-q11EdgeS004G009082P08AtanDown ^ 2) 6 0 = q11EdgeS004G009082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G009082P08AtanDown = N3.frac (-32757637731) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32757637731 : Int) * (-32757637731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1073062829715434828361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanDown) = N3.frac (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P08AtanDown ^ 2) = (q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanDown) := pow_two q11EdgeS004G009082P08AtanDown
  have hBridge8 : (q11EdgeS004G009082P08AtanDown ^ 2) = N3.frac (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P08AtanDown ^ 2)) = N3.frac (-1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G009082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G009082P08AtanH5_exact : hsum (-q11EdgeS004G009082P08AtanDown ^ 2) 5 1 = q11EdgeS004G009082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G009082P08AtanDown = N3.frac (-32757637731) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32757637731 : Int) * (-32757637731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1073062829715434828361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanDown) = N3.frac (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P08AtanDown ^ 2) = (q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanDown) := pow_two q11EdgeS004G009082P08AtanDown
  have hBridge8 : (q11EdgeS004G009082P08AtanDown ^ 2) = N3.frac (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P08AtanDown ^ 2)) = N3.frac (-1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1073062829715434828361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P08AtanDown ^ 2)) * q11EdgeS004G009082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082P08AtanDown ^ 2)) * q11EdgeS004G009082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082P08AtanDown ^ 2)) * q11EdgeS004G009082P08AtanH6)) = q11EdgeS004G009082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P08AtanDown ^ 2) 5 0 q11EdgeS004G009082P08AtanH6 q11EdgeS004G009082P08AtanH5 q11EdgeS004G009082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6020dc1427e2ec76 : q11EdgeS004G009082P08AtanH4 = N3.frac (13288526450293482008312687) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G009082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P08AtanH4_exact : hsum (-q11EdgeS004G009082P08AtanDown ^ 2) 4 2 = q11EdgeS004G009082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G009082P08AtanDown = N3.frac (-32757637731) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32757637731 : Int) * (-32757637731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1073062829715434828361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanDown) = N3.frac (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P08AtanDown ^ 2) = (q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanDown) := pow_two q11EdgeS004G009082P08AtanDown
  have hBridge8 : (q11EdgeS004G009082P08AtanDown ^ 2) = N3.frac (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P08AtanDown ^ 2)) = N3.frac (-1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P08AtanH4 = N3.frac (13288526450293482008312687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6020dc1427e2ec76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1073062829715434828361 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1073062829715434828361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P08AtanDown ^ 2)) * q11EdgeS004G009082P08AtanH5) = N3.frac (-1073062829715434828361) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1073062829715434828361 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13288526450293482008312687 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082P08AtanDown ^ 2)) * q11EdgeS004G009082P08AtanH5)) = N3.frac (13288526450293482008312687) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13288526450293482008312687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13288526450293482008312687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082P08AtanDown ^ 2)) * q11EdgeS004G009082P08AtanH5)) = q11EdgeS004G009082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P08AtanDown ^ 2) 4 1 q11EdgeS004G009082P08AtanH5 q11EdgeS004G009082P08AtanH4 q11EdgeS004G009082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_217bdcbf1f5f0dd7 : q11EdgeS004G009082P08AtanH3 = N3.frac (16065427347687876290877237762624386520371541749175) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G009082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P08AtanH3_exact : hsum (-q11EdgeS004G009082P08AtanDown ^ 2) 3 3 = q11EdgeS004G009082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G009082P08AtanDown = N3.frac (-32757637731) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32757637731 : Int) * (-32757637731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1073062829715434828361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanDown) = N3.frac (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P08AtanDown ^ 2) = (q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanDown) := pow_two q11EdgeS004G009082P08AtanDown
  have hBridge8 : (q11EdgeS004G009082P08AtanDown ^ 2) = N3.frac (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P08AtanDown ^ 2)) = N3.frac (-1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P08AtanH3 = N3.frac (16065427347687876290877237762624386520371541749175) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_217bdcbf1f5f0dd7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P08AtanH4 = N3.frac (13288526450293482008312687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6020dc1427e2ec76
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1073062829715434828361 : Int) * (13288526450293482008312687 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1584380421722258480470771036389527977673746223 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P08AtanDown ^ 2)) * q11EdgeS004G009082P08AtanH4) = N3.frac (-1584380421722258480470771036389527977673746223) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1584380421722258480470771036389527977673746223 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16065427347687876290877237762624386520371541749175 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082P08AtanDown ^ 2)) * q11EdgeS004G009082P08AtanH4)) = N3.frac (16065427347687876290877237762624386520371541749175) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16065427347687876290877237762624386520371541749175 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16065427347687876290877237762624386520371541749175 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082P08AtanDown ^ 2)) * q11EdgeS004G009082P08AtanH4)) = q11EdgeS004G009082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P08AtanDown ^ 2) 3 2 q11EdgeS004G009082P08AtanH4 q11EdgeS004G009082P08AtanH3 q11EdgeS004G009082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4f1401b2f84ded9c : q11EdgeS004G009082P08AtanH2 = N3.frac (19423003989040586421560036831822366736550348352523539775110993241477137411) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G009082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P08AtanH2_exact : hsum (-q11EdgeS004G009082P08AtanDown ^ 2) 2 4 = q11EdgeS004G009082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G009082P08AtanDown = N3.frac (-32757637731) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32757637731 : Int) * (-32757637731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1073062829715434828361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanDown) = N3.frac (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P08AtanDown ^ 2) = (q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanDown) := pow_two q11EdgeS004G009082P08AtanDown
  have hBridge8 : (q11EdgeS004G009082P08AtanDown ^ 2) = N3.frac (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P08AtanDown ^ 2)) = N3.frac (-1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P08AtanH2 = N3.frac (19423003989040586421560036831822366736550348352523539775110993241477137411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4f1401b2f84ded9c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P08AtanH3 = N3.frac (16065427347687876290877237762624386520371541749175) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_217bdcbf1f5f0dd7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1073062829715434828361 : Int) * (16065427347687876290877237762624386520371541749175 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-2462744704328240771247135269947387510394902621653752845334994548336025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P08AtanDown ^ 2)) * q11EdgeS004G009082P08AtanH3) = N3.frac (-2462744704328240771247135269947387510394902621653752845334994548336025) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-2462744704328240771247135269947387510394902621653752845334994548336025 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19423003989040586421560036831822366736550348352523539775110993241477137411 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082P08AtanDown ^ 2)) * q11EdgeS004G009082P08AtanH3)) = N3.frac (19423003989040586421560036831822366736550348352523539775110993241477137411) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19423003989040586421560036831822366736550348352523539775110993241477137411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19423003989040586421560036831822366736550348352523539775110993241477137411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082P08AtanDown ^ 2)) * q11EdgeS004G009082P08AtanH3)) = q11EdgeS004G009082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P08AtanDown ^ 2) 2 3 q11EdgeS004G009082P08AtanH3 q11EdgeS004G009082P08AtanH2 q11EdgeS004G009082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b8429c13a4e07dbe : q11EdgeS004G009082P08AtanH1 = N3.frac (117416760664783892321166716429362353008499459066596605067910297238231330836339700783616681590771567) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G009082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P08AtanH1_exact : hsum (-q11EdgeS004G009082P08AtanDown ^ 2) 1 5 = q11EdgeS004G009082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G009082P08AtanDown = N3.frac (-32757637731) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32757637731 : Int) * (-32757637731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1073062829715434828361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanDown) = N3.frac (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P08AtanDown ^ 2) = (q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanDown) := pow_two q11EdgeS004G009082P08AtanDown
  have hBridge8 : (q11EdgeS004G009082P08AtanDown ^ 2) = N3.frac (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P08AtanDown ^ 2)) = N3.frac (-1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P08AtanH1 = N3.frac (117416760664783892321166716429362353008499459066596605067910297238231330836339700783616681590771567) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b8429c13a4e07dbe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P08AtanH2 = N3.frac (19423003989040586421560036831822366736550348352523539775110993241477137411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4f1401b2f84ded9c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-1073062829715434828361 : Int) * (19423003989040586421560036831822366736550348352523539775110993241477137411 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-20842103622054070186492469987671098216429887673099093058997063996918027198509822548744396913371 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P08AtanDown ^ 2)) * q11EdgeS004G009082P08AtanH2) = N3.frac (-20842103622054070186492469987671098216429887673099093058997063996918027198509822548744396913371) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-20842103622054070186492469987671098216429887673099093058997063996918027198509822548744396913371 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117416760664783892321166716429362353008499459066596605067910297238231330836339700783616681590771567 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082P08AtanDown ^ 2)) * q11EdgeS004G009082P08AtanH2)) = N3.frac (117416760664783892321166716429362353008499459066596605067910297238231330836339700783616681590771567) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117416760664783892321166716429362353008499459066596605067910297238231330836339700783616681590771567 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117416760664783892321166716429362353008499459066596605067910297238231330836339700783616681590771567 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082P08AtanDown ^ 2)) * q11EdgeS004G009082P08AtanH2)) = q11EdgeS004G009082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P08AtanDown ^ 2) 1 4 q11EdgeS004G009082P08AtanH2 q11EdgeS004G009082P08AtanH1 q11EdgeS004G009082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_385fee62f00579b2 : q11EdgeS004G009082P08AtanH0 = N3.frac (141981744774294981443015322188974891834520050637475198954050451460372994842567180324686497585870579910383843429341710798451) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G009082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P08AtanH0_exact : hsum (-q11EdgeS004G009082P08AtanDown ^ 2) 0 6 = q11EdgeS004G009082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G009082P08AtanDown = N3.frac (-32757637731) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32757637731 : Int) * (-32757637731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1073062829715434828361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanDown) = N3.frac (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P08AtanDown ^ 2) = (q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanDown) := pow_two q11EdgeS004G009082P08AtanDown
  have hBridge8 : (q11EdgeS004G009082P08AtanDown ^ 2) = N3.frac (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P08AtanDown ^ 2)) = N3.frac (-1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P08AtanH0 = N3.frac (141981744774294981443015322188974891834520050637475198954050451460372994842567180324686497585870579910383843429341710798451) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_385fee62f00579b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P08AtanH1 = N3.frac (117416760664783892321166716429362353008499459066596605067910297238231330836339700783616681590771567) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b8429c13a4e07dbe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-1073062829715434828361 : Int) * (117416760664783892321166716429362353008499459066596605067910297238231330836339700783616681590771567 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-41998520484990988060232271190761253613767968132094251635813149362624368359085379943996844537000818590831029159401337229 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P08AtanDown ^ 2)) * q11EdgeS004G009082P08AtanH1) = N3.frac (-41998520484990988060232271190761253613767968132094251635813149362624368359085379943996844537000818590831029159401337229) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-41998520484990988060232271190761253613767968132094251635813149362624368359085379943996844537000818590831029159401337229 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141981744774294981443015322188974891834520050637475198954050451460372994842567180324686497585870579910383843429341710798451 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082P08AtanDown ^ 2)) * q11EdgeS004G009082P08AtanH1)) = N3.frac (141981744774294981443015322188974891834520050637475198954050451460372994842567180324686497585870579910383843429341710798451) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141981744774294981443015322188974891834520050637475198954050451460372994842567180324686497585870579910383843429341710798451 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141981744774294981443015322188974891834520050637475198954050451460372994842567180324686497585870579910383843429341710798451 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082P08AtanDown ^ 2)) * q11EdgeS004G009082P08AtanH1)) = q11EdgeS004G009082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P08AtanDown ^ 2) 0 5 q11EdgeS004G009082P08AtanH1 q11EdgeS004G009082P08AtanH0 q11EdgeS004G009082P08AtanH1_exact hBridge33
theorem q11EdgeS004G009082P08AtanP0_exact : (q11EdgeS004G009082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G009082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G009082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8ccec0df2de53d14 : q11EdgeS004G009082P08AtanP1 = N3.frac (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G009082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P08AtanP1_exact : (q11EdgeS004G009082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G009082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G009082P08AtanP1 = N3.frac (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8ccec0df2de53d14
  have hBridge2 : q11EdgeS004G009082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082P08AtanDown = N3.frac (-32757637731) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32757637731 : Int) * (-32757637731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1073062829715434828361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanDown) = N3.frac (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P08AtanDown ^ 2) = (q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanDown) := pow_two q11EdgeS004G009082P08AtanDown
  have hBridge10 : (q11EdgeS004G009082P08AtanDown ^ 2) = N3.frac (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1073062829715434828361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1073062829715434828361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P08AtanP0 * (q11EdgeS004G009082P08AtanDown ^ 2)) = N3.frac (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1073062829715434828361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1073062829715434828361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P08AtanP0 * (q11EdgeS004G009082P08AtanDown ^ 2)) = q11EdgeS004G009082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P08AtanDown ^ 2) 0 q11EdgeS004G009082P08AtanP0 q11EdgeS004G009082P08AtanP1 q11EdgeS004G009082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c738d5a7cb89a831 : q11EdgeS004G009082P08AtanP2 = N3.frac (1151463836516896283284215180169933529946321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G009082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P08AtanP2_exact : (q11EdgeS004G009082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G009082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G009082P08AtanP2 = N3.frac (1151463836516896283284215180169933529946321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c738d5a7cb89a831
  have hBridge2 : q11EdgeS004G009082P08AtanP1 = N3.frac (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8ccec0df2de53d14
  have hBridge3 : q11EdgeS004G009082P08AtanDown = N3.frac (-32757637731) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32757637731 : Int) * (-32757637731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1073062829715434828361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanDown) = N3.frac (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P08AtanDown ^ 2) = (q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanDown) := pow_two q11EdgeS004G009082P08AtanDown
  have hBridge10 : (q11EdgeS004G009082P08AtanDown ^ 2) = N3.frac (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1073062829715434828361 : Int) * (1073062829715434828361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1151463836516896283284215180169933529946321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P08AtanP1 * (q11EdgeS004G009082P08AtanDown ^ 2)) = N3.frac (1151463836516896283284215180169933529946321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1151463836516896283284215180169933529946321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1151463836516896283284215180169933529946321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P08AtanP1 * (q11EdgeS004G009082P08AtanDown ^ 2)) = q11EdgeS004G009082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P08AtanDown ^ 2) 1 q11EdgeS004G009082P08AtanP1 q11EdgeS004G009082P08AtanP2 q11EdgeS004G009082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a540c50c9fcf102c : q11EdgeS004G009082P08AtanP3 = N3.frac (1235593042727811564282909608785774895191622516212034018178409881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G009082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P08AtanP3_exact : (q11EdgeS004G009082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G009082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G009082P08AtanP3 = N3.frac (1235593042727811564282909608785774895191622516212034018178409881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a540c50c9fcf102c
  have hBridge2 : q11EdgeS004G009082P08AtanP2 = N3.frac (1151463836516896283284215180169933529946321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c738d5a7cb89a831
  have hBridge3 : q11EdgeS004G009082P08AtanDown = N3.frac (-32757637731) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32757637731 : Int) * (-32757637731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1073062829715434828361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanDown) = N3.frac (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P08AtanDown ^ 2) = (q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanDown) := pow_two q11EdgeS004G009082P08AtanDown
  have hBridge10 : (q11EdgeS004G009082P08AtanDown ^ 2) = N3.frac (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1151463836516896283284215180169933529946321 : Int) * (1073062829715434828361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1235593042727811564282909608785774895191622516212034018178409881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P08AtanP2 * (q11EdgeS004G009082P08AtanDown ^ 2)) = N3.frac (1235593042727811564282909608785774895191622516212034018178409881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1235593042727811564282909608785774895191622516212034018178409881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1235593042727811564282909608785774895191622516212034018178409881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P08AtanP2 * (q11EdgeS004G009082P08AtanDown ^ 2)) = q11EdgeS004G009082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P08AtanDown ^ 2) 2 q11EdgeS004G009082P08AtanP2 q11EdgeS004G009082P08AtanP3 q11EdgeS004G009082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7d13870d23dbb996 : q11EdgeS004G009082P08AtanP4 = N3.frac (1325868966806209650596351946888841217998829474106384806482021431305577176089141435041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G009082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P08AtanP4_exact : (q11EdgeS004G009082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G009082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G009082P08AtanP4 = N3.frac (1325868966806209650596351946888841217998829474106384806482021431305577176089141435041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7d13870d23dbb996
  have hBridge2 : q11EdgeS004G009082P08AtanP3 = N3.frac (1235593042727811564282909608785774895191622516212034018178409881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a540c50c9fcf102c
  have hBridge3 : q11EdgeS004G009082P08AtanDown = N3.frac (-32757637731) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32757637731 : Int) * (-32757637731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1073062829715434828361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanDown) = N3.frac (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P08AtanDown ^ 2) = (q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanDown) := pow_two q11EdgeS004G009082P08AtanDown
  have hBridge10 : (q11EdgeS004G009082P08AtanDown ^ 2) = N3.frac (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1235593042727811564282909608785774895191622516212034018178409881 : Int) * (1073062829715434828361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1325868966806209650596351946888841217998829474106384806482021431305577176089141435041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P08AtanP3 * (q11EdgeS004G009082P08AtanDown ^ 2)) = N3.frac (1325868966806209650596351946888841217998829474106384806482021431305577176089141435041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1325868966806209650596351946888841217998829474106384806482021431305577176089141435041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1325868966806209650596351946888841217998829474106384806482021431305577176089141435041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P08AtanP3 * (q11EdgeS004G009082P08AtanDown ^ 2)) = q11EdgeS004G009082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P08AtanDown ^ 2) 3 q11EdgeS004G009082P08AtanP3 q11EdgeS004G009082P08AtanP4 q11EdgeS004G009082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a7d58c1b2f481867 : q11EdgeS004G009082P08AtanP5 = N3.frac (1422740705352951259132199964931580542332795978918354276112424762595075010990474423583589166803411065997801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G009082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P08AtanP5_exact : (q11EdgeS004G009082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G009082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G009082P08AtanP5 = N3.frac (1422740705352951259132199964931580542332795978918354276112424762595075010990474423583589166803411065997801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a7d58c1b2f481867
  have hBridge2 : q11EdgeS004G009082P08AtanP4 = N3.frac (1325868966806209650596351946888841217998829474106384806482021431305577176089141435041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7d13870d23dbb996
  have hBridge3 : q11EdgeS004G009082P08AtanDown = N3.frac (-32757637731) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32757637731 : Int) * (-32757637731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1073062829715434828361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanDown) = N3.frac (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P08AtanDown ^ 2) = (q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanDown) := pow_two q11EdgeS004G009082P08AtanDown
  have hBridge10 : (q11EdgeS004G009082P08AtanDown ^ 2) = N3.frac (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1325868966806209650596351946888841217998829474106384806482021431305577176089141435041 : Int) * (1073062829715434828361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1422740705352951259132199964931580542332795978918354276112424762595075010990474423583589166803411065997801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P08AtanP4 * (q11EdgeS004G009082P08AtanDown ^ 2)) = N3.frac (1422740705352951259132199964931580542332795978918354276112424762595075010990474423583589166803411065997801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1422740705352951259132199964931580542332795978918354276112424762595075010990474423583589166803411065997801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1422740705352951259132199964931580542332795978918354276112424762595075010990474423583589166803411065997801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P08AtanP4 * (q11EdgeS004G009082P08AtanDown ^ 2)) = q11EdgeS004G009082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P08AtanDown ^ 2) 4 q11EdgeS004G009082P08AtanP4 q11EdgeS004G009082P08AtanP5 q11EdgeS004G009082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_26fa33a305a4a8ee : q11EdgeS004G009082P08AtanP6 = N3.frac (1526690167237371573959907337365226923916139857030264785268129403763007585127378240454640767146306691417843443870493801638434161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G009082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P08AtanP6_exact : (q11EdgeS004G009082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G009082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G009082P08AtanP6 = N3.frac (1526690167237371573959907337365226923916139857030264785268129403763007585127378240454640767146306691417843443870493801638434161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_26fa33a305a4a8ee
  have hBridge2 : q11EdgeS004G009082P08AtanP5 = N3.frac (1422740705352951259132199964931580542332795978918354276112424762595075010990474423583589166803411065997801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a7d58c1b2f481867
  have hBridge3 : q11EdgeS004G009082P08AtanDown = N3.frac (-32757637731) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32757637731 : Int) * (-32757637731 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1073062829715434828361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanDown) = N3.frac (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P08AtanDown ^ 2) = (q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanDown) := pow_two q11EdgeS004G009082P08AtanDown
  have hBridge10 : (q11EdgeS004G009082P08AtanDown ^ 2) = N3.frac (1073062829715434828361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1422740705352951259132199964931580542332795978918354276112424762595075010990474423583589166803411065997801 : Int) * (1073062829715434828361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1526690167237371573959907337365226923916139857030264785268129403763007585127378240454640767146306691417843443870493801638434161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P08AtanP5 * (q11EdgeS004G009082P08AtanDown ^ 2)) = N3.frac (1526690167237371573959907337365226923916139857030264785268129403763007585127378240454640767146306691417843443870493801638434161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1526690167237371573959907337365226923916139857030264785268129403763007585127378240454640767146306691417843443870493801638434161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1526690167237371573959907337365226923916139857030264785268129403763007585127378240454640767146306691417843443870493801638434161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P08AtanP5 * (q11EdgeS004G009082P08AtanDown ^ 2)) = q11EdgeS004G009082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P08AtanDown ^ 2) 5 q11EdgeS004G009082P08AtanP5 q11EdgeS004G009082P08AtanP6 q11EdgeS004G009082P08AtanP5_exact hBridge19
def q11EdgeS004G009082P08AtanSeries : QI := ⟨((-5622697738740218328831492742327671123469544647379697850911759491007402911213753832447690163431198405992130714018189798037978136708219470421440534202886431241 : Rat) / (55 * 2 ^ 520)), ((-5622697738568522158140945171383023388024324274076503460978434922428762339413574713125315410340977109710655085706592352216334506972497714239325212808377228791 : Rat) / (55 * 2 ^ 520))⟩
def q11EdgeS004G009082P08AtanShifted : QI := ⟨((11049145429085593231568255507839042065210069906409652632341689800679304237720231830367167547073403528413487811902251694041203315734192524252098669274445476917261804869219911 : Rat) / (5245208740234375 * 2 ^ 520)), ((11049145429101967454407547033355384180860935713492585362387793663378105418613035677150803372290999280911622998901552407206822143391795547759992820586749154490927975540492729 : Rat) / (5245208740234375 * 2 ^ 520))⟩
def q11EdgeS004G009082P08AtanPositive : QI := ⟨((17230919257662986062042964111779412469846552459806470263848814794097617602369506023226004866658802125055015372280197402817877753384434116961745606737567016624438226818659911 : Rat) / (5245208740234375 * 2 ^ 520)), ((17230919257679360284972273879012898486922780983552161970580876313062603064973100382632284371277526427812440486818460480305145964855545042422393232604882542507070931998640569 : Rat) / (5245208740234375 * 2 ^ 520))⟩
def q11EdgeS004G009082P08AtanValue : QI := ⟨((526159912693 : Rat) / 549755813888), ((263079956347 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_cf4f4b89be296180 : q11EdgeS004G009082P08AtanSeries.lo = N3.frac (-5622697738740218328831492742327671123469544647379697850911759491007402911213753832447690163431198405992130714018189798037978136708219470421440534202886431241) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cd33af46a90e4cde : q11EdgeS004G009082P08AtanSeries.hi = N3.frac (-5622697738568522158140945171383023388024324274076503460978434922428762339413574713125315410340977109710655085706592352216334506972497714239325212808377228791) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P08AtanSeries_exact : atser q11EdgeS004G009082P08AtanRatio = q11EdgeS004G009082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G009082P08AtanRatio q11EdgeS004G009082P08AtanDown q11EdgeS004G009082P08AtanUp q11EdgeS004G009082P08AtanH0 q11EdgeS004G009082P08AtanP6 q11EdgeS004G009082P08AtanSeries
    q11EdgeS004G009082P08AtanDown_exact q11EdgeS004G009082P08AtanUp_exact q11EdgeS004G009082P08AtanH0_exact q11EdgeS004G009082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P08AtanDown = N3.frac (-32757637731) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G009082P08AtanUp = N3.frac (-16378818865) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G009082P08AtanH0 = N3.frac (141981744774294981443015322188974891834520050637475198954050451460372994842567180324686497585870579910383843429341710798451) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_385fee62f00579b2
  have hBridge7 : q11EdgeS004G009082P08AtanP6 = N3.frac (1526690167237371573959907337365226923916139857030264785268129403763007585127378240454640767146306691417843443870493801638434161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_26fa33a305a4a8ee
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-32757637731 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32757637730 rfl
  have hBridge11 : q11EdgeS004G009082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (-32757637731 : Int) * (141981744774294981443015322188974891834520050637475198954050451460372994842567180324686497585870579910383843429341710798451 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (-4650986559731657363041663544548685428970117819038188179833934804035898467188347071106231244065154520955240388213800458143428613954681 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanH0) = N3.frac (-4650986559731657363041663544548685428970117819038188179833934804035898467188347071106231244065154520955240388213800458143428613954681) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G009082P08AtanDown) = N3.frac (32757637731) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-32757637731) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (32757637731 : Int) * (1526690167237371573959907337365226923916139857030264785268129403763007585127378240454640767146306691417843443870493801638434161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (50010763425841623104415917675738903610252409260527547338819888708497630652607799890625330987922641272086922283583068434152800492132928691 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G009082P08AtanDown) * q11EdgeS004G009082P08AtanP6) = N3.frac (50010763425841623104415917675738903610252409260527547338819888708497630652607799890625330987922641272086922283583068434152800492132928691) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (50010763425841623104415917675738903610252409260527547338819888708497630652607799890625330987922641272086922283583068434152800492132928691 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3846981801987817161878147513518377200788646866194426718370760669884433127123676914663486999070972405545147867967928341088676960933302207 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G009082P08AtanDown) * q11EdgeS004G009082P08AtanP6) / (13 : Rat)) = N3.frac (3846981801987817161878147513518377200788646866194426718370760669884433127123676914663486999070972405545147867967928341088676960933302207) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt33 : ((-4650986559731657363041663544548685428970117819038188179833934804035898467188347071106231244065154520955240388213800458143428613954681 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (3846981801987817161878147513518377200788646866194426718370760669884433127123676914663486999070972405545147867967928341088676960933302207 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (-5622697738740218328831492742327671123469544647379697850911759491007402911213753832447690163431198405992130714018189798037978136708219470421440534202886431241 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanH0) - (((-q11EdgeS004G009082P08AtanDown) * q11EdgeS004G009082P08AtanP6) / (13 : Rat))) = N3.frac (-5622697738740218328831492742327671123469544647379697850911759491007402911213753832447690163431198405992130714018189798037978136708219470421440534202886431241) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt38 : ((-4650986559731657363041663544548685428970117819038188179833934804035898467188347071106231244065154520955240388213800458143428613954681 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (3846981801987817161878147513518377200788646866194426718370760669884433127123676914663486999070972405545147867967928341088676960933302207 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (-5622697738740218328408324744109011235662948420892676358825008335726015972192970158760402519447593945379147144120382833428011871231747352901686068500223188471 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanH0) + (((-q11EdgeS004G009082P08AtanDown) * q11EdgeS004G009082P08AtanP6) / (13 : Rat))) = N3.frac (-5622697738740218328408324744109011235662948420892676358825008335726015972192970158760402519447593945379147144120382833428011871231747352901686068500223188471) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-16378818865 : Int) * 1099511627776 - (-32757637731 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G009082P08AtanUp - q11EdgeS004G009082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt48 : ((-5622697738740218328408324744109011235662948420892676358825008335726015972192970158760402519447593945379147144120382833428011871231747352901686068500223188471 : Int) * 1099511627776 + (1 : Int) * ((55 * 2 ^ 520 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (-5622697738568522158140945171383023388024324274076503460978434922428762339413574713125315410340977109710655085706592352216334506972497714239325212808377228791 : Int) * ((55 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanH0) + (((-q11EdgeS004G009082P08AtanDown) * q11EdgeS004G009082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G009082P08AtanUp - q11EdgeS004G009082P08AtanDown)) = N3.frac (-5622697738568522158140945171383023388024324274076503460978434922428762339413574713125315410340977109710655085706592352216334506972497714239325212808377228791) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G009082P08AtanSeries.lo = N3.frac (-5622697738740218328831492742327671123469544647379697850911759491007402911213753832447690163431198405992130714018189798037978136708219470421440534202886431241) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf4f4b89be296180
  have hBridge53 : q11EdgeS004G009082P08AtanSeries.hi = N3.frac (-5622697738568522158140945171383023388024324274076503460978434922428762339413574713125315410340977109710655085706592352216334506972497714239325212808377228791) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd33af46a90e4cde
  have hInt54 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt55 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt56 : (-5622697738740218328831492742327671123469544647379697850911759491007402911213753832447690163431198405992130714018189798037978136708219470421440534202886431241 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (-5622697738740218328831492742327671123469544647379697850911759491007402911213753832447690163431198405992130714018189798037978136708219470421440534202886431241 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanH0) - (((-q11EdgeS004G009082P08AtanDown) * q11EdgeS004G009082P08AtanP6) / (13 : Rat))) = q11EdgeS004G009082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt59 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt60 : (-5622697738568522158140945171383023388024324274076503460978434922428762339413574713125315410340977109710655085706592352216334506972497714239325212808377228791 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (-5622697738568522158140945171383023388024324274076503460978434922428762339413574713125315410340977109710655085706592352216334506972497714239325212808377228791 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G009082P08AtanDown * q11EdgeS004G009082P08AtanH0) + (((-q11EdgeS004G009082P08AtanDown) * q11EdgeS004G009082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G009082P08AtanUp - q11EdgeS004G009082P08AtanDown)) = q11EdgeS004G009082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d0ff517d76ae4b86 : q11EdgeS004G009082P08AtanShifted.lo = N3.frac (11049145429085593231568255507839042065210069906409652632341689800679304237720231830367167547073403528413487811902251694041203315734192524252098669274445476917261804869219911) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a90e72a5c2fde542 : q11EdgeS004G009082P08AtanShifted.hi = N3.frac (11049145429101967454407547033355384180860935713492585362387793663378105418613035677150803372290999280911622998901552407206822143391795547759992820586749154490927975540492729) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P08AtanShifted_exact : atanS q11EdgeS004G009082P08AtanReduced = q11EdgeS004G009082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G009082P08AtanReduced q11EdgeS004G009082P08AtanRatio q11EdgeS004G009082P08AtanIndex q11EdgeS004G009082P08AtanSeries q11EdgeS004G009082P08AtanShifted
    q11EdgeS004G009082P08AtanIndex_exact q11EdgeS004G009082P08AtanRatio_exact q11EdgeS004G009082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G009082P08AtanSeries.lo = N3.frac (-5622697738740218328831492742327671123469544647379697850911759491007402911213753832447690163431198405992130714018189798037978136708219470421440534202886431241) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf4f4b89be296180
  have hBridge9 : q11EdgeS004G009082P08AtanSeries.hi = N3.frac (-5622697738568522158140945171383023388024324274076503460978434922428762339413574713125315410340977109710655085706592352216334506972497714239325212808377228791) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd33af46a90e4cde
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt12 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt13 : ((643501108793284386802 : Int) * ((55 * 2 ^ 520 : Nat) : Int) + (-5622697738740218328831492742327671123469544647379697850911759491007402911213753832447690163431198405992130714018189798037978136708219470421440534202886431241 : Int) * 1000000000000000000000) * (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) = (11049145429085593231568255507839042065210069906409652632341689800679304237720231830367167547073403528413487811902251694041203315734192524252098669274445476917261804869219911 : Int) * 1000000000000000000000 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G009082P08AtanSeries.lo) = N3.frac (11049145429085593231568255507839042065210069906409652632341689800679304237720231830367167547073403528413487811902251694041203315734192524252098669274445476917261804869219911) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt17 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt18 : ((643501108793284386803 : Int) * ((55 * 2 ^ 520 : Nat) : Int) + (-5622697738568522158140945171383023388024324274076503460978434922428762339413574713125315410340977109710655085706592352216334506972497714239325212808377228791 : Int) * 1000000000000000000000) * (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) = (11049145429101967454407547033355384180860935713492585362387793663378105418613035677150803372290999280911622998901552407206822143391795547759992820586749154490927975540492729 : Int) * 1000000000000000000000 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G009082P08AtanSeries.hi) = N3.frac (11049145429101967454407547033355384180860935713492585362387793663378105418613035677150803372290999280911622998901552407206822143391795547759992820586749154490927975540492729) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G009082P08AtanShifted.lo = N3.frac (11049145429085593231568255507839042065210069906409652632341689800679304237720231830367167547073403528413487811902251694041203315734192524252098669274445476917261804869219911) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0ff517d76ae4b86
  have hBridge21 : q11EdgeS004G009082P08AtanShifted.hi = N3.frac (11049145429101967454407547033355384180860935713492585362387793663378105418613035677150803372290999280911622998901552407206822143391795547759992820586749154490927975540492729) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a90e72a5c2fde542
  have hInt22 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt23 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt24 : (11049145429085593231568255507839042065210069906409652632341689800679304237720231830367167547073403528413487811902251694041203315734192524252098669274445476917261804869219911 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) = (11049145429085593231568255507839042065210069906409652632341689800679304237720231830367167547073403528413487811902251694041203315734192524252098669274445476917261804869219911 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G009082P08AtanSeries.lo) = q11EdgeS004G009082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt27 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt28 : (11049145429101967454407547033355384180860935713492585362387793663378105418613035677150803372290999280911622998901552407206822143391795547759992820586749154490927975540492729 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) = (11049145429101967454407547033355384180860935713492585362387793663378105418613035677150803372290999280911622998901552407206822143391795547759992820586749154490927975540492729 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G009082P08AtanSeries.hi) = q11EdgeS004G009082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G009082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e2202ea9f57b83c1 : q11EdgeS004G009082P08AtanPositive.lo = N3.frac (17230919257662986062042964111779412469846552459806470263848814794097617602369506023226004866658802125055015372280197402817877753384434116961745606737567016624438226818659911) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_53bda53b57e4387e : q11EdgeS004G009082P08AtanPositive.hi = N3.frac (17230919257679360284972273879012898486922780983552161970580876313062603064973100382632284371277526427812440486818460480305145964855545042422393232604882542507070931998640569) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P08AtanPositive_exact : atanP q11EdgeS004G009082P08AtanMagnitude = q11EdgeS004G009082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G009082P08AtanMagnitude q11EdgeS004G009082P08AtanReduced q11EdgeS004G009082P08AtanShifted q11EdgeS004G009082P08AtanPositive
    q11EdgeS004G009082P08AtanReduced_exact q11EdgeS004G009082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P08AtanMagnitude = N3.frac (79597673090453578919) (56073857431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt7 : (1 : Int) * 56073857431250000000 < (79597673090453578919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23523815659203578918 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G009082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G009082P08AtanShifted.lo = N3.frac (11049145429085593231568255507839042065210069906409652632341689800679304237720231830367167547073403528413487811902251694041203315734192524252098669274445476917261804869219911) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d0ff517d76ae4b86
  have hBridge24 : q11EdgeS004G009082P08AtanShifted.hi = N3.frac (11049145429101967454407547033355384180860935713492585362387793663378105418613035677150803372290999280911622998901552407206822143391795547759992820586749154490927975540492729) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a90e72a5c2fde542
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt32 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt33 : ((157079632679489661923 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) - (11049145429101967454407547033355384180860935713492585362387793663378105418613035677150803372290999280911622998901552407206822143391795547759992820586749154490927975540492729 : Int) * 100000000000000000000) * (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) = (17230919257662986062042964111779412469846552459806470263848814794097617602369506023226004866658802125055015372280197402817877753384434116961745606737567016624438226818659911 : Int) * 100000000000000000000 * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G009082P08AtanShifted.hi) = N3.frac (17230919257662986062042964111779412469846552459806470263848814794097617602369506023226004866658802125055015372280197402817877753384434116961745606737567016624438226818659911) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt42 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt43 : ((314159265358979323847 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) - (11049145429085593231568255507839042065210069906409652632341689800679304237720231830367167547073403528413487811902251694041203315734192524252098669274445476917261804869219911 : Int) * 200000000000000000000) * (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) = (17230919257679360284972273879012898486922780983552161970580876313062603064973100382632284371277526427812440486818460480305145964855545042422393232604882542507070931998640569 : Int) * 200000000000000000000 * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G009082P08AtanShifted.lo) = N3.frac (17230919257679360284972273879012898486922780983552161970580876313062603064973100382632284371277526427812440486818460480305145964855545042422393232604882542507070931998640569) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G009082P08AtanPositive.lo = N3.frac (17230919257662986062042964111779412469846552459806470263848814794097617602369506023226004866658802125055015372280197402817877753384434116961745606737567016624438226818659911) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2202ea9f57b83c1
  have hBridge46 : q11EdgeS004G009082P08AtanPositive.hi = N3.frac (17230919257679360284972273879012898486922780983552161970580876313062603064973100382632284371277526427812440486818460480305145964855545042422393232604882542507070931998640569) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53bda53b57e4387e
  have hInt47 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt48 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt49 : (17230919257662986062042964111779412469846552459806470263848814794097617602369506023226004866658802125055015372280197402817877753384434116961745606737567016624438226818659911 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) = (17230919257662986062042964111779412469846552459806470263848814794097617602369506023226004866658802125055015372280197402817877753384434116961745606737567016624438226818659911 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G009082P08AtanShifted.hi) = q11EdgeS004G009082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt52 : (((5245208740234375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt53 : (17230919257679360284972273879012898486922780983552161970580876313062603064973100382632284371277526427812440486818460480305145964855545042422393232604882542507070931998640569 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) = (17230919257679360284972273879012898486922780983552161970580876313062603064973100382632284371277526427812440486818460480305145964855545042422393232604882542507070931998640569 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G009082P08AtanShifted.lo) = q11EdgeS004G009082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G009082P08AtanValue_exact : atanI q11EdgeS004G009082P08AtanArgument = q11EdgeS004G009082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G009082P08AtanArgument q11EdgeS004G009082P08AtanMagnitude q11EdgeS004G009082P08AtanPositive q11EdgeS004G009082P08AtanValue
    q11EdgeS004G009082P08AtanMagnitude_exact q11EdgeS004G009082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P08AtanArgument = N3.frac (79597673090453578919) (56073857431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt7 : (0 : Int) * 56073857431250000000 ≤ (79597673090453578919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79597673090453578919 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G009082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082P08AtanPositive.lo = N3.frac (17230919257662986062042964111779412469846552459806470263848814794097617602369506023226004866658802125055015372280197402817877753384434116961745606737567016624438226818659911) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2202ea9f57b83c1
  have hBridge10 : q11EdgeS004G009082P08AtanPositive.hi = N3.frac (17230919257679360284972273879012898486922780983552161970580876313062603064973100382632284371277526427812440486818460480305145964855545042422393232604882542507070931998640569) (((5245208740234375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53bda53b57e4387e
  have hInt11 : 0 < ((5245208740234375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt12 : (1052319825386 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) ≤ (17230919257662986062042964111779412469846552459806470263848814794097617602369506023226004866658802125055015372280197402817877753384434116961745606737567016624438226818659911 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1933136587161496536708021531694251979418520461969442009456683606453670183200759243423768000768682699476440932343384770524596310681489122243566240778879630943856714565287936 rfl
  have hInt13 : (17230919257662986062042964111779412469846552459806470263848814794097617602369506023226004866658802125055015372280197402817877753384434116961745606737567016624438226818659911 : Int) * 1099511627776 < ((1052319825386 : Int)+1) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16070511756267283748364521800857543357773010791267414332701418918075065697024950808434217507023790164853435830358195620026098600320880539549740660962688369056143285434712063 rfl
  have hBridge14 : (rdn q11EdgeS004G009082P08AtanPositive.lo) = N3.frac (1052319825386) 1099511627776 := root129_rdn_cert (1052319825386 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((5245208740234375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 5245208740234375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5245208740234374)
  have hInt16 : ((1052319825388 : Int)-1) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) < (17230919257679360284972273879012898486922780983552161970580876313062603064973100382632284371277526427812440486818460480305145964855545042422393232604882542507070931998640569 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1933136750305201402661357089561413060813946344765163872660841817379343442185404230926250866363342791535443133387295490075270651973593208972196997648256431718697040340844543 rfl
  have hInt17 : (17230919257679360284972273879012898486922780983552161970580876313062603064973100382632284371277526427812440486818460480305145964855545042422393232604882542507070931998640569 : Int) * 1099511627776 ≤ (1052319825388 : Int) * ((5245208740234375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16070511593123578882411186242990382276377584908471692469497260707149392438040305820931734641429130072794433629314284900475424259028776452821109904093311568281302959659155456 rfl
  have hBridge18 : (rup q11EdgeS004G009082P08AtanPositive.hi) = N3.frac (1052319825388) 1099511627776 := root129_rup_cert (1052319825388 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G009082P08AtanValue.lo = N3.frac (526159912693) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G009082P08AtanValue.hi = N3.frac (263079956347) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1052319825386 : Int) * 549755813888 = (526159912693 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G009082P08AtanPositive.lo) = q11EdgeS004G009082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1052319825388 : Int) * 274877906944 = (263079956347 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G009082P08AtanPositive.hi) = q11EdgeS004G009082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G009082P08 : EV := ⟨⟨((-203304970903 : Rat) / 1099511627776), ((-203304970897 : Rat) / 1099511627776)⟩, ⟨((278084391825 : Rat) / 2199023255552), ((278084391835 : Rat) / 2199023255552)⟩, ⟨((526159912693 : Rat) / 549755813888), ((263079956347 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G009082P08AtU_exact : edge q11EdgeS004G009082P08U q11EdgeS004G009082Y = q11EdgeS004G009082P08 := by
  refine q11Edge082_exact q11EdgeS004G009082P08U q11EdgeS004G009082Y q11EdgeS004G009082P08LogArgument q11EdgeS004G009082P08AtanArgument q11EdgeS004G009082P08LogValue q11EdgeS004G009082P08AtanValue q11EdgeS004G009082P08
    q11EdgeS004G009082P08LogArgument_exact q11EdgeS004G009082P08AtanArgument_exact q11EdgeS004G009082P08LogValue_exact q11EdgeS004G009082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P08U = N3.frac (79597673090453578919) (85799672839270405000) := rfl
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
  have hInt18 : (0 : Int) * 85799672839270405000 ≤ (79597673090453578919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79597673090453578919 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G009082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17159934567854081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17159934567854080 rfl
  have hInt22 : (0 : Int) * 17159934567854081 ≤ (11214771486250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11214771486250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G009082P08LogValue.lo = N3.frac (278084391825) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G009082P08LogValue.hi = N3.frac (278084391835) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (278084391825 : Int) * (2199023255552 : Int) = (278084391825 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P08LogValue.lo) = N3.frac (278084391825) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (278084391835 : Int) * (2199023255552 : Int) = (278084391835 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P08LogValue.hi) = N3.frac (278084391835) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G009082P08AtanValue.lo = N3.frac (526159912693) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G009082P08AtanValue.hi = N3.frac (263079956347) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((278084391825 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1920938863727 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1920938863727) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (188675475892308917235545538560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (79597673090453578919 : Int) * (-1920938863727 : Int) * (188675475892308917235545538560000 : Int) = (-152902263701689102379704380971113 : Int) * 85799672839270405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P08LogValue.lo) - (1 : Rat))) = N3.frac (-152902263701689102379704380971113) (188675475892308917235545538560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (589610862163465366361079808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11214771486250000 : Int) * (526159912693 : Int) * (589610862163465366361079808 : Int) = (368797699129827865623203125 : Int) * 17159934567854081 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G009082Y * q11EdgeS004G009082P08AtanValue.lo) = N3.frac (368797699129827865623203125) (589610862163465366361079808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (188675475892308917235545538560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (589610862163465366361079808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (188675475892308917235545538560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-152902263701689102379704380971113 : Int) * 589610862163465366361079808 + (368797699129827865623203125 : Int) * 188675475892308917235545538560000) * (188675475892308917235545538560000 : Int) = (-34886999980144185380279380971113 : Int) * 188675475892308917235545538560000 * 589610862163465366361079808 := rfl
  have hBridge57 : ((q11EdgeS004G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P08AtanValue.lo)) = N3.frac (-34886999980144185380279380971113) (188675475892308917235545538560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((278084391835 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1920938863717 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1920938863717) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (188675475892308917235545538560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (79597673090453578919 : Int) * (-1920938863717 : Int) * (188675475892308917235545538560000 : Int) = (-152902263700893125648799845181923 : Int) * 85799672839270405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P08LogValue.hi) - (1 : Rat))) = N3.frac (-152902263700893125648799845181923) (188675475892308917235545538560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (294805431081732683180539904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11214771486250000 : Int) * (263079956347 : Int) * (294805431081732683180539904 : Int) = (184398849565264394420546875 : Int) * 17159934567854081 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G009082Y * q11EdgeS004G009082P08AtanValue.hi) = N3.frac (184398849565264394420546875) (294805431081732683180539904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (188675475892308917235545538560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (294805431081732683180539904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (188675475892308917235545538560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-152902263700893125648799845181923 : Int) * 294805431081732683180539904 + (184398849565264394420546875 : Int) * 188675475892308917235545538560000) * (188675475892308917235545538560000 : Int) = (-34886999979123913219649845181923 : Int) * 188675475892308917235545538560000 * 294805431081732683180539904 := rfl
  have hBridge77 : ((q11EdgeS004G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P08AtanValue.hi)) = N3.frac (-34886999979123913219649845181923) (188675475892308917235545538560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (188675475892308917235545538560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-203304970903 : Int) * 188675475892308917235545538560000 ≤ (-34886999980144185380279380971113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5929433407537173074170255245312 rfl
  have hInt80 : (-34886999980144185380279380971113 : Int) * 1099511627776 < ((-203304970903 : Int)+1) * 188675475892308917235545538560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182746042484771744161375283314687 rfl
  have hBridge81 : (rdn ((q11EdgeS004G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P08AtanValue.lo))) = N3.frac (-203304970903) 1099511627776 := root129_rdn_cert (-203304970903 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (188675475892308917235545538560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-203304970897 : Int)-1) * 188675475892308917235545538560000 < (-34886999979123913219649845181923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184353158054310023371988246986751 rfl
  have hInt84 : (-34886999979123913219649845181923 : Int) * 1099511627776 ≤ (-203304970897 : Int) * 188675475892308917235545538560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4322317837998893863557291573248 rfl
  have hBridge85 : (rup ((q11EdgeS004G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P08AtanValue.hi))) = N3.frac (-203304970897) 1099511627776 := root129_rup_cert (-203304970897 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G009082P08.g.lo = N3.frac (-203304970903) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-203304970903 : Int) * 1099511627776 = (-203304970903 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P08AtanValue.lo))) = q11EdgeS004G009082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G009082P08.g.hi = N3.frac (-203304970897) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-203304970897 : Int) * 1099511627776 = (-203304970897 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G009082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P08AtanValue.hi))) = q11EdgeS004G009082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G009082P08.l.lo = N3.frac (278084391825) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (278084391825 : Int) * 2199023255552 = (278084391825 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P08LogValue.lo) = q11EdgeS004G009082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G009082P08.l.hi = N3.frac (278084391835) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (278084391835 : Int) * 2199023255552 = (278084391835 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P08LogValue.hi) = q11EdgeS004G009082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G009082P08.a.lo = N3.frac (526159912693) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (526159912693 : Int) * 549755813888 = (526159912693 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G009082P08AtanValue.lo = q11EdgeS004G009082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G009082P08.a.hi = N3.frac (263079956347) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (263079956347 : Int) * 274877906944 = (263079956347 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G009082P08AtanValue.hi = q11EdgeS004G009082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G009082P08_exact : edge (q11EdgeS004G009082X - pinnedEdge 8) q11EdgeS004G009082Y = q11EdgeS004G009082P08 := by
  rw [q11EdgeS004G009082P08U_exact]
  exact q11EdgeS004G009082P08AtU_exact

end Li2Lean.P0.Q11Data
end
