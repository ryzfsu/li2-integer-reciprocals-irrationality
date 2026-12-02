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
def q11EdgeS004G009082E0U : Rat := ((186847264139541585169 : Rat) / 85799672839270405000)
def q11EdgeS004G009082E0LogArgument : Rat := ((38056177603651773674049671723477280758561 : Rat) / 7361583859325835640989132708864025000000)
def q11EdgeS004G009082E0AtanArgument : Rat := ((186847264139541585169 : Rat) / 56073857431250000000)
theorem q11EdgeS004G009082E0U_exact : q11EdgeS004G009082X = q11EdgeS004G009082E0U := by
  have hBridge1 : q11EdgeS004G009082X = N3.frac (186847264139541585169) (85799672839270405000) := rfl
  have hBridge2 : q11EdgeS004G009082E0U = N3.frac (186847264139541585169) (85799672839270405000) := rfl
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186847264139541585169 : Int) * 85799672839270405000 = (186847264139541585169 : Int) * 85799672839270405000 := rfl
  have hBridge6 : q11EdgeS004G009082X = q11EdgeS004G009082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G009082E0LogArgument_exact : q11EdgeS004G009082E0U ^ 2 + q11EdgeS004G009082Y ^ 2 = q11EdgeS004G009082E0LogArgument := by
  have hBridge1 : q11EdgeS004G009082E0U = N3.frac (186847264139541585169) (85799672839270405000) := rfl
  have hInt2 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186847264139541585169 : Int) * (186847264139541585169 : Int) * (7361583859325835640989132708864025000000 : Int) = (34911900116431622825573109223477280758561 : Int) * 85799672839270405000 * 85799672839270405000 := rfl
  have hBridge6 : (q11EdgeS004G009082E0U * q11EdgeS004G009082E0U) = N3.frac (34911900116431622825573109223477280758561) (7361583859325835640989132708864025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082E0U ^ 2) = (q11EdgeS004G009082E0U * q11EdgeS004G009082E0U) := pow_two q11EdgeS004G009082E0U
  have hBridge8 : (q11EdgeS004G009082E0U ^ 2) = N3.frac (34911900116431622825573109223477280758561) (7361583859325835640989132708864025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((34911900116431622825573109223477280758561 : Int) * 294463354373033425639565308354561 + (125771099488806033939062500000000 : Int) * 7361583859325835640989132708864025000000) * (7361583859325835640989132708864025000000 : Int) = (38056177603651773674049671723477280758561 : Int) * 7361583859325835640989132708864025000000 * 294463354373033425639565308354561 := rfl
  have hBridge21 : ((q11EdgeS004G009082E0U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = N3.frac (38056177603651773674049671723477280758561) (7361583859325835640989132708864025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G009082E0LogArgument = N3.frac (38056177603651773674049671723477280758561) (7361583859325835640989132708864025000000) := rfl
  have hInt23 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38056177603651773674049671723477280758561 : Int) * 7361583859325835640989132708864025000000 = (38056177603651773674049671723477280758561 : Int) * 7361583859325835640989132708864025000000 := rfl
  have hBridge26 : ((q11EdgeS004G009082E0U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = q11EdgeS004G009082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G009082E0AtanArgument_exact : q11EdgeS004G009082E0U / q11EdgeS004G009082Y = q11EdgeS004G009082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G009082E0U = N3.frac (186847264139541585169) (85799672839270405000) := rfl
  have hBridge2 : q11EdgeS004G009082Y = N3.frac (11214771486250000) (17159934567854081) := rfl
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11214771486250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186847264139541585169 : Int) * 17159934567854081 * (56073857431250000000 : Int) = (186847264139541585169 : Int) * 85799672839270405000 * (11214771486250000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G009082E0U / q11EdgeS004G009082Y) = N3.frac (186847264139541585169) (56073857431250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G009082E0AtanArgument = N3.frac (186847264139541585169) (56073857431250000000) := rfl
  have hInt10 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (186847264139541585169 : Int) * 56073857431250000000 = (186847264139541585169 : Int) * 56073857431250000000 := rfl
  have hBridge13 : (q11EdgeS004G009082E0U / q11EdgeS004G009082Y) = q11EdgeS004G009082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G009082E0LogK : Int := 2
def q11EdgeS004G009082E0LogDown : Rat := ((1420998883647 : Rat) / 1099511627776)
def q11EdgeS004G009082E0LogUp : Rat := ((22203107557 : Rat) / 17179869184)
def q11EdgeS004G009082E0LogY : Rat := ((321487255871 : Rat) / 2520510511423)
theorem q11EdgeS004G009082E0LogK_exact : logRed q11EdgeS004G009082E0LogArgument = q11EdgeS004G009082E0LogK := by
  have hBridge1 : q11EdgeS004G009082E0LogArgument = N3.frac (38056177603651773674049671723477280758561) (7361583859325835640989132708864025000000) := rfl
  have hInt2 : (7361583859325835640989132708864025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1264296439251035003951119209451689140959 : Int) * 38056177603651773674049671723477280758561 + (6535861134672745299633502396445230128879 : Int) * 7361583859325835640989132708864025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G009082E0LogArgument.num = (38056177603651773674049671723477280758561 : Int) ∧ q11EdgeS004G009082E0LogArgument.den = (7361583859325835640989132708864025000000 : Nat) := N3.canonical hInt2 (-1264296439251035003951119209451689140959) (6535861134672745299633502396445230128879) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 38056177603651773674049671723477280758561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (38056177603651773674049671723477280758561 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 38056177603651773674049671723477280758561 = 134 := N3.log2 hInt5 hInt6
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
  have hInt21 : (38056177603651773674049671723477280758561 : Int) * 1 * (29446335437303342563956530835456100000000 : Int) = (38056177603651773674049671723477280758561 : Int) * 7361583859325835640989132708864025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G009082E0LogArgument / pow2z (2 : Int)) = N3.frac (38056177603651773674049671723477280758561) (29446335437303342563956530835456100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (38056177603651773674049671723477280758561 : Int) * 3 ≤ (4 : Int) * 29446335437303342563956530835456100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3616808938258049233677108171392557724317 rfl
  have hBridge42 : (q11EdgeS004G009082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (29446335437303342563956530835456100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29446335437303342563956530835456099999999 rfl
  have hInt45 : (2 : Int) * 29446335437303342563956530835456100000000 ≤ (38056177603651773674049671723477280758561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55275861936348635894235953499519642275683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G009082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G009082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G009082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 38056177603651773674049671723477280758561 : Int) - (Nat.log2 7361583859325835640989132708864025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G009082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G009082E0LogDown_exact : rdn (q11EdgeS004G009082E0LogArgument / pow2z q11EdgeS004G009082E0LogK) = q11EdgeS004G009082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G009082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G009082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G009082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082E0LogArgument = N3.frac (38056177603651773674049671723477280758561) (7361583859325835640989132708864025000000) := rfl
  have hInt10 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29446335437303342563956530835456100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38056177603651773674049671723477280758561 : Int) * 1 * (29446335437303342563956530835456100000000 : Int) = (38056177603651773674049671723477280758561 : Int) * 7361583859325835640989132708864025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082E0LogArgument / pow2z q11EdgeS004G009082E0LogK) = N3.frac (38056177603651773674049671723477280758561) (29446335437303342563956530835456100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (29446335437303342563956530835456100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1420998883647 : Int) * 29446335437303342563956530835456100000000 ≤ (38056177603651773674049671723477280758561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20571290740049589940893975723172457390336 rfl
  have hInt18 : (38056177603651773674049671723477280758561 : Int) * 1099511627776 < ((1420998883647 : Int)+1) * 29446335437303342563956530835456100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8875044697253752623062555112283642609663 rfl
  have hBridge19 : (rdn (q11EdgeS004G009082E0LogArgument / pow2z q11EdgeS004G009082E0LogK)) = N3.frac (1420998883647) 1099511627776 := root129_rdn_cert (1420998883647 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G009082E0LogDown = N3.frac (1420998883647) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1420998883647 : Int) * 1099511627776 = (1420998883647 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G009082E0LogArgument / pow2z q11EdgeS004G009082E0LogK)) = q11EdgeS004G009082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G009082E0LogUp_exact : rup (q11EdgeS004G009082E0LogArgument / pow2z q11EdgeS004G009082E0LogK) = q11EdgeS004G009082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G009082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G009082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G009082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082E0LogArgument = N3.frac (38056177603651773674049671723477280758561) (7361583859325835640989132708864025000000) := rfl
  have hInt10 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29446335437303342563956530835456100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38056177603651773674049671723477280758561 : Int) * 1 * (29446335437303342563956530835456100000000 : Int) = (38056177603651773674049671723477280758561 : Int) * 7361583859325835640989132708864025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082E0LogArgument / pow2z q11EdgeS004G009082E0LogK) = N3.frac (38056177603651773674049671723477280758561) (29446335437303342563956530835456100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (29446335437303342563956530835456100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1420998883648 : Int)-1) * 29446335437303342563956530835456100000000 < (38056177603651773674049671723477280758561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20571290740049589940893975723172457390335 rfl
  have hInt18 : (38056177603651773674049671723477280758561 : Int) * 1099511627776 ≤ (1420998883648 : Int) * 29446335437303342563956530835456100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8875044697253752623062555112283642609664 rfl
  have hBridge19 : (rup (q11EdgeS004G009082E0LogArgument / pow2z q11EdgeS004G009082E0LogK)) = N3.frac (1420998883648) 1099511627776 := root129_rup_cert (1420998883648 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G009082E0LogUp = N3.frac (22203107557) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1420998883648 : Int) * 17179869184 = (22203107557 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G009082E0LogArgument / pow2z q11EdgeS004G009082E0LogK)) = q11EdgeS004G009082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G009082E0LogY_exact : logCoordinate q11EdgeS004G009082E0LogDown = q11EdgeS004G009082E0LogY := by
  have hBridge1 : q11EdgeS004G009082E0LogDown = N3.frac (1420998883647) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1420998883647 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (321487255871 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G009082E0LogDown - (1 : Rat)) = N3.frac (321487255871) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1420998883647 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2520510511423 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G009082E0LogDown + (1 : Rat)) = N3.frac (2520510511423) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (321487255871 : Int) * 1099511627776 * (2520510511423 : Int) = (321487255871 : Int) * 1099511627776 * (2520510511423 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G009082E0LogDown - (1 : Rat)) / (q11EdgeS004G009082E0LogDown + (1 : Rat))) = N3.frac (321487255871) (2520510511423) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G009082E0LogDown = ((q11EdgeS004G009082E0LogDown - (1 : Rat)) / (q11EdgeS004G009082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G009082E0LogDown = N3.frac (321487255871) (2520510511423) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G009082E0LogY = N3.frac (321487255871) (2520510511423) := rfl
  have hInt23 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (321487255871 : Int) * 2520510511423 = (321487255871 : Int) * 2520510511423 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G009082E0LogDown = q11EdgeS004G009082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G009082E0LogH0 : Rat := ((36054565121201362130286506197783335804870571128330629740258561574435354371631631223112098898183355829617228019266659946241971052 : Rat) / 35858190353648588028137759393483944440703381387750224703049024930248631151115592335807431575752953018735835069290215018882923785)
def q11EdgeS004G009082E0LogH1 : Rat := ((1900019948385917928181598596853213581741889168827926191714637157039587386646618272802627004451246255587 : Rat) / 5644316292420455052468744694004595729763735495509768975856768743501880410317754226102760992178288374665)
def q11EdgeS004G009082E0LogH2 : Rat := ((179781858797628794849167902810131753855875174668264190541452844539511559206752 : Rat) / 888452710376149641554287743916553590204520595711464107795942962996103749413385)
def q11EdgeS004G009082E0LogH3 : Rat := ((4046898224725378071368445846159890511355048743327215 : Rat) / 27969666392888476321290593683237358898617215923583413)
def q11EdgeS004G009082E0LogH4 : Rat := ((70812892121319355564051988 : Rat) / 628944350581189468335007971)
def q11EdgeS004G009082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082E0LogP1 : Rat := ((103354055687465823968641 : Rat) / 6352973238193833013484929)
def q11EdgeS004G009082E0LogP2 : Rat := ((10682060827047786634759739503392494451351386881 : Rat) / 40360268965207036538658865343776852667557310135041)
def q11EdgeS004G009082E0LogP3 : Rat := ((1104034309575594175626772409185200376757807386351976317189526802798721 : Rat) / 256407708622265408817976260870578236711261355183683725193634332755008297089)
def q11EdgeS004G009082E0LogP4 : Rat := ((114106423512748843407444623374288457912936135921706214322503469697004946489016867402138908161 : Rat) / 1628951310943854271996751715441441769051583115587234913667177126551769238186942056595313417656071681)
def q11EdgeS004G009082E0LogP5 : Rat := ((11793361650034203623026013816890089626959605791951148958029809173526746937869055773327881413273026771498515642979201 : Rat) / 10348684084747067251987809348768815134402130270634985484285432880302635252847212795326820079582381823588985589982746037195649)
def q11EdgeS004G009082E0LogP6 : Rat := ((1218891756720058917236365292365559622908970395347419296588448497109096046854067257003599362709071636912166871386290628760219278278439235841 : Rat) / 65744913040920558872614803507873228698606730417164037666469999931446961585321085015714128124526197850917854949682518841905632142609647769231685873921)
theorem q11EdgeS004G009082E0LogH6_exact : hsum (q11EdgeS004G009082E0LogY ^ 2) 6 0 = q11EdgeS004G009082E0LogH6 := by
  have hBridge1 : q11EdgeS004G009082E0LogY = N3.frac (321487255871) (2520510511423) := rfl
  have hInt2 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (321487255871 : Int) * (321487255871 : Int) * (6352973238193833013484929 : Int) = (103354055687465823968641 : Int) * 2520510511423 * 2520510511423 := rfl
  have hBridge6 : (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogY) = N3.frac (103354055687465823968641) (6352973238193833013484929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082E0LogY ^ 2) = (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogY) := pow_two q11EdgeS004G009082E0LogY
  have hBridge8 : (q11EdgeS004G009082E0LogY ^ 2) = N3.frac (103354055687465823968641) (6352973238193833013484929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G009082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G009082E0LogH5_exact : hsum (q11EdgeS004G009082E0LogY ^ 2) 5 1 = q11EdgeS004G009082E0LogH5 := by
  have hBridge1 : q11EdgeS004G009082E0LogY = N3.frac (321487255871) (2520510511423) := rfl
  have hInt2 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (321487255871 : Int) * (321487255871 : Int) * (6352973238193833013484929 : Int) = (103354055687465823968641 : Int) * 2520510511423 * 2520510511423 := rfl
  have hBridge6 : (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogY) = N3.frac (103354055687465823968641) (6352973238193833013484929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082E0LogY ^ 2) = (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogY) := pow_two q11EdgeS004G009082E0LogY
  have hBridge8 : (q11EdgeS004G009082E0LogY ^ 2) = N3.frac (103354055687465823968641) (6352973238193833013484929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (103354055687465823968641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6352973238193833013484929 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G009082E0LogY ^ 2) * q11EdgeS004G009082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082E0LogY ^ 2) * q11EdgeS004G009082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082E0LogY ^ 2) * q11EdgeS004G009082E0LogH6)) = q11EdgeS004G009082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082E0LogY ^ 2) 5 0 q11EdgeS004G009082E0LogH6 q11EdgeS004G009082E0LogH5 q11EdgeS004G009082E0LogH6_exact hBridge32
theorem q11EdgeS004G009082E0LogH4_exact : hsum (q11EdgeS004G009082E0LogY ^ 2) 4 2 = q11EdgeS004G009082E0LogH4 := by
  have hBridge1 : q11EdgeS004G009082E0LogY = N3.frac (321487255871) (2520510511423) := rfl
  have hInt2 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (321487255871 : Int) * (321487255871 : Int) * (6352973238193833013484929 : Int) = (103354055687465823968641 : Int) * 2520510511423 * 2520510511423 := rfl
  have hBridge6 : (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogY) = N3.frac (103354055687465823968641) (6352973238193833013484929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082E0LogY ^ 2) = (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogY) := pow_two q11EdgeS004G009082E0LogY
  have hBridge8 : (q11EdgeS004G009082E0LogY ^ 2) = N3.frac (103354055687465823968641) (6352973238193833013484929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082E0LogH4 = N3.frac (70812892121319355564051988) (628944350581189468335007971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69882705620132163148334219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (103354055687465823968641 : Int) * (1 : Int) * (69882705620132163148334219 : Int) = (103354055687465823968641 : Int) * 6352973238193833013484929 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G009082E0LogY ^ 2) * q11EdgeS004G009082E0LogH5) = N3.frac (103354055687465823968641) (69882705620132163148334219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69882705620132163148334219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (628944350581189468335007971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69882705620132163148334219 + (103354055687465823968641 : Int) * 9) * (628944350581189468335007971 : Int) = (70812892121319355564051988 : Int) * 9 * 69882705620132163148334219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082E0LogY ^ 2) * q11EdgeS004G009082E0LogH5)) = N3.frac (70812892121319355564051988) (628944350581189468335007971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (628944350581189468335007971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (628944350581189468335007971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70812892121319355564051988 : Int) * 628944350581189468335007971 = (70812892121319355564051988 : Int) * 628944350581189468335007971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082E0LogY ^ 2) * q11EdgeS004G009082E0LogH5)) = q11EdgeS004G009082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082E0LogY ^ 2) 4 1 q11EdgeS004G009082E0LogH5 q11EdgeS004G009082E0LogH4 q11EdgeS004G009082E0LogH5_exact hBridge32
theorem q11EdgeS004G009082E0LogH3_exact : hsum (q11EdgeS004G009082E0LogY ^ 2) 3 3 = q11EdgeS004G009082E0LogH3 := by
  have hBridge1 : q11EdgeS004G009082E0LogY = N3.frac (321487255871) (2520510511423) := rfl
  have hInt2 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (321487255871 : Int) * (321487255871 : Int) * (6352973238193833013484929 : Int) = (103354055687465823968641 : Int) * 2520510511423 * 2520510511423 := rfl
  have hBridge6 : (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogY) = N3.frac (103354055687465823968641) (6352973238193833013484929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082E0LogY ^ 2) = (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogY) := pow_two q11EdgeS004G009082E0LogY
  have hBridge8 : (q11EdgeS004G009082E0LogY ^ 2) = N3.frac (103354055687465823968641) (6352973238193833013484929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082E0LogH3 = N3.frac (4046898224725378071368445846159890511355048743327215) (27969666392888476321290593683237358898617215923583413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082E0LogH4 = N3.frac (70812892121319355564051988) (628944350581189468335007971) := rfl
  have hInt19 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (628944350581189468335007971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3995666627555496617327227669033908414088173703369059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (103354055687465823968641 : Int) * (70812892121319355564051988 : Int) * (3995666627555496617327227669033908414088173703369059 : Int) = (7318799595697350577316882446568871038125005708308 : Int) * 6352973238193833013484929 * 628944350581189468335007971 := rfl
  have hBridge23 : ((q11EdgeS004G009082E0LogY ^ 2) * q11EdgeS004G009082E0LogH4) = N3.frac (7318799595697350577316882446568871038125005708308) (3995666627555496617327227669033908414088173703369059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3995666627555496617327227669033908414088173703369059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27969666392888476321290593683237358898617215923583413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3995666627555496617327227669033908414088173703369059 + (7318799595697350577316882446568871038125005708308 : Int) * 7) * (27969666392888476321290593683237358898617215923583413 : Int) = (4046898224725378071368445846159890511355048743327215 : Int) * 7 * 3995666627555496617327227669033908414088173703369059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082E0LogY ^ 2) * q11EdgeS004G009082E0LogH4)) = N3.frac (4046898224725378071368445846159890511355048743327215) (27969666392888476321290593683237358898617215923583413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27969666392888476321290593683237358898617215923583413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27969666392888476321290593683237358898617215923583413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4046898224725378071368445846159890511355048743327215 : Int) * 27969666392888476321290593683237358898617215923583413 = (4046898224725378071368445846159890511355048743327215 : Int) * 27969666392888476321290593683237358898617215923583413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082E0LogY ^ 2) * q11EdgeS004G009082E0LogH4)) = q11EdgeS004G009082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082E0LogY ^ 2) 3 2 q11EdgeS004G009082E0LogH4 q11EdgeS004G009082E0LogH3 q11EdgeS004G009082E0LogH4_exact hBridge32
theorem q11EdgeS004G009082E0LogH2_exact : hsum (q11EdgeS004G009082E0LogY ^ 2) 2 4 = q11EdgeS004G009082E0LogH2 := by
  have hBridge1 : q11EdgeS004G009082E0LogY = N3.frac (321487255871) (2520510511423) := rfl
  have hInt2 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (321487255871 : Int) * (321487255871 : Int) * (6352973238193833013484929 : Int) = (103354055687465823968641 : Int) * 2520510511423 * 2520510511423 := rfl
  have hBridge6 : (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogY) = N3.frac (103354055687465823968641) (6352973238193833013484929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082E0LogY ^ 2) = (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogY) := pow_two q11EdgeS004G009082E0LogY
  have hBridge8 : (q11EdgeS004G009082E0LogY ^ 2) = N3.frac (103354055687465823968641) (6352973238193833013484929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082E0LogH2 = N3.frac (179781858797628794849167902810131753855875174668264190541452844539511559206752) (888452710376149641554287743916553590204520595711464107795942962996103749413385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082E0LogH3 = N3.frac (4046898224725378071368445846159890511355048743327215) (27969666392888476321290593683237358898617215923583413) := rfl
  have hInt19 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27969666392888476321290593683237358898617215923583413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (177690542075229928310857548783310718040904119142292821559188592599220749882677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (103354055687465823968641 : Int) * (4046898224725378071368445846159890511355048743327215 : Int) * (177690542075229928310857548783310718040904119142292821559188592599220749882677 : Int) = (418263344479773307662070805364207162994211105194273796452850388058161864815 : Int) * 6352973238193833013484929 * 27969666392888476321290593683237358898617215923583413 := rfl
  have hBridge23 : ((q11EdgeS004G009082E0LogY ^ 2) * q11EdgeS004G009082E0LogH3) = N3.frac (418263344479773307662070805364207162994211105194273796452850388058161864815) (177690542075229928310857548783310718040904119142292821559188592599220749882677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (177690542075229928310857548783310718040904119142292821559188592599220749882677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (888452710376149641554287743916553590204520595711464107795942962996103749413385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 177690542075229928310857548783310718040904119142292821559188592599220749882677 + (418263344479773307662070805364207162994211105194273796452850388058161864815 : Int) * 5) * (888452710376149641554287743916553590204520595711464107795942962996103749413385 : Int) = (179781858797628794849167902810131753855875174668264190541452844539511559206752 : Int) * 5 * 177690542075229928310857548783310718040904119142292821559188592599220749882677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082E0LogY ^ 2) * q11EdgeS004G009082E0LogH3)) = N3.frac (179781858797628794849167902810131753855875174668264190541452844539511559206752) (888452710376149641554287743916553590204520595711464107795942962996103749413385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (888452710376149641554287743916553590204520595711464107795942962996103749413385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (888452710376149641554287743916553590204520595711464107795942962996103749413385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (179781858797628794849167902810131753855875174668264190541452844539511559206752 : Int) * 888452710376149641554287743916553590204520595711464107795942962996103749413385 = (179781858797628794849167902810131753855875174668264190541452844539511559206752 : Int) * 888452710376149641554287743916553590204520595711464107795942962996103749413385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082E0LogY ^ 2) * q11EdgeS004G009082E0LogH3)) = q11EdgeS004G009082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082E0LogY ^ 2) 2 3 q11EdgeS004G009082E0LogH3 q11EdgeS004G009082E0LogH2 q11EdgeS004G009082E0LogH3_exact hBridge32
theorem q11EdgeS004G009082E0LogH1_exact : hsum (q11EdgeS004G009082E0LogY ^ 2) 1 5 = q11EdgeS004G009082E0LogH1 := by
  have hBridge1 : q11EdgeS004G009082E0LogY = N3.frac (321487255871) (2520510511423) := rfl
  have hInt2 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (321487255871 : Int) * (321487255871 : Int) * (6352973238193833013484929 : Int) = (103354055687465823968641 : Int) * 2520510511423 * 2520510511423 := rfl
  have hBridge6 : (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogY) = N3.frac (103354055687465823968641) (6352973238193833013484929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082E0LogY ^ 2) = (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogY) := pow_two q11EdgeS004G009082E0LogY
  have hBridge8 : (q11EdgeS004G009082E0LogY ^ 2) = N3.frac (103354055687465823968641) (6352973238193833013484929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082E0LogH1 = N3.frac (1900019948385917928181598596853213581741889168827926191714637157039587386646618272802627004451246255587) (5644316292420455052468744694004595729763735495509768975856768743501880410317754226102760992178288374665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082E0LogH2 = N3.frac (179781858797628794849167902810131753855875174668264190541452844539511559206752) (888452710376149641554287743916553590204520595711464107795942962996103749413385) := rfl
  have hInt19 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (888452710376149641554287743916553590204520595711464107795942962996103749413385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5644316292420455052468744694004595729763735495509768975856768743501880410317754226102760992178288374665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (103354055687465823968641 : Int) * (179781858797628794849167902810131753855875174668264190541452844539511559206752 : Int) * (5644316292420455052468744694004595729763735495509768975856768743501880410317754226102760992178288374665 : Int) = (18581184245766244025350365518348338487310670324669866429047575872293916540700197435040007058483464032 : Int) * 6352973238193833013484929 * 888452710376149641554287743916553590204520595711464107795942962996103749413385 := rfl
  have hBridge23 : ((q11EdgeS004G009082E0LogY ^ 2) * q11EdgeS004G009082E0LogH2) = N3.frac (18581184245766244025350365518348338487310670324669866429047575872293916540700197435040007058483464032) (5644316292420455052468744694004595729763735495509768975856768743501880410317754226102760992178288374665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5644316292420455052468744694004595729763735495509768975856768743501880410317754226102760992178288374665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5644316292420455052468744694004595729763735495509768975856768743501880410317754226102760992178288374665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5644316292420455052468744694004595729763735495509768975856768743501880410317754226102760992178288374665 + (18581184245766244025350365518348338487310670324669866429047575872293916540700197435040007058483464032 : Int) * 3) * (5644316292420455052468744694004595729763735495509768975856768743501880410317754226102760992178288374665 : Int) = (1900019948385917928181598596853213581741889168827926191714637157039587386646618272802627004451246255587 : Int) * 3 * 5644316292420455052468744694004595729763735495509768975856768743501880410317754226102760992178288374665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082E0LogY ^ 2) * q11EdgeS004G009082E0LogH2)) = N3.frac (1900019948385917928181598596853213581741889168827926191714637157039587386646618272802627004451246255587) (5644316292420455052468744694004595729763735495509768975856768743501880410317754226102760992178288374665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5644316292420455052468744694004595729763735495509768975856768743501880410317754226102760992178288374665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5644316292420455052468744694004595729763735495509768975856768743501880410317754226102760992178288374665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1900019948385917928181598596853213581741889168827926191714637157039587386646618272802627004451246255587 : Int) * 5644316292420455052468744694004595729763735495509768975856768743501880410317754226102760992178288374665 = (1900019948385917928181598596853213581741889168827926191714637157039587386646618272802627004451246255587 : Int) * 5644316292420455052468744694004595729763735495509768975856768743501880410317754226102760992178288374665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082E0LogY ^ 2) * q11EdgeS004G009082E0LogH2)) = q11EdgeS004G009082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082E0LogY ^ 2) 1 4 q11EdgeS004G009082E0LogH2 q11EdgeS004G009082E0LogH1 q11EdgeS004G009082E0LogH2_exact hBridge32
theorem q11EdgeS004G009082E0LogH0_exact : hsum (q11EdgeS004G009082E0LogY ^ 2) 0 6 = q11EdgeS004G009082E0LogH0 := by
  have hBridge1 : q11EdgeS004G009082E0LogY = N3.frac (321487255871) (2520510511423) := rfl
  have hInt2 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (321487255871 : Int) * (321487255871 : Int) * (6352973238193833013484929 : Int) = (103354055687465823968641 : Int) * 2520510511423 * 2520510511423 := rfl
  have hBridge6 : (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogY) = N3.frac (103354055687465823968641) (6352973238193833013484929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082E0LogY ^ 2) = (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogY) := pow_two q11EdgeS004G009082E0LogY
  have hBridge8 : (q11EdgeS004G009082E0LogY ^ 2) = N3.frac (103354055687465823968641) (6352973238193833013484929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082E0LogH0 = N3.frac (36054565121201362130286506197783335804870571128330629740258561574435354371631631223112098898183355829617228019266659946241971052) (35858190353648588028137759393483944440703381387750224703049024930248631151115592335807431575752953018735835069290215018882923785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082E0LogH1 = N3.frac (1900019948385917928181598596853213581741889168827926191714637157039587386646618272802627004451246255587) (5644316292420455052468744694004595729763735495509768975856768743501880410317754226102760992178288374665) := rfl
  have hInt19 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5644316292420455052468744694004595729763735495509768975856768743501880410317754226102760992178288374665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35858190353648588028137759393483944440703381387750224703049024930248631151115592335807431575752953018735835069290215018882923785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (103354055687465823968641 : Int) * (1900019948385917928181598596853213581741889168827926191714637157039587386646618272802627004451246255587 : Int) * (35858190353648588028137759393483944440703381387750224703049024930248631151115592335807431575752953018735835069290215018882923785 : Int) = (196374767552774102148746804299391364167189740580405037209536644186723220516038887304667322430402810881392949976444927359047267 : Int) * 6352973238193833013484929 * 5644316292420455052468744694004595729763735495509768975856768743501880410317754226102760992178288374665 := rfl
  have hBridge23 : ((q11EdgeS004G009082E0LogY ^ 2) * q11EdgeS004G009082E0LogH1) = N3.frac (196374767552774102148746804299391364167189740580405037209536644186723220516038887304667322430402810881392949976444927359047267) (35858190353648588028137759393483944440703381387750224703049024930248631151115592335807431575752953018735835069290215018882923785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35858190353648588028137759393483944440703381387750224703049024930248631151115592335807431575752953018735835069290215018882923785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35858190353648588028137759393483944440703381387750224703049024930248631151115592335807431575752953018735835069290215018882923785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35858190353648588028137759393483944440703381387750224703049024930248631151115592335807431575752953018735835069290215018882923785 + (196374767552774102148746804299391364167189740580405037209536644186723220516038887304667322430402810881392949976444927359047267 : Int) * 1) * (35858190353648588028137759393483944440703381387750224703049024930248631151115592335807431575752953018735835069290215018882923785 : Int) = (36054565121201362130286506197783335804870571128330629740258561574435354371631631223112098898183355829617228019266659946241971052 : Int) * 1 * 35858190353648588028137759393483944440703381387750224703049024930248631151115592335807431575752953018735835069290215018882923785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082E0LogY ^ 2) * q11EdgeS004G009082E0LogH1)) = N3.frac (36054565121201362130286506197783335804870571128330629740258561574435354371631631223112098898183355829617228019266659946241971052) (35858190353648588028137759393483944440703381387750224703049024930248631151115592335807431575752953018735835069290215018882923785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35858190353648588028137759393483944440703381387750224703049024930248631151115592335807431575752953018735835069290215018882923785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35858190353648588028137759393483944440703381387750224703049024930248631151115592335807431575752953018735835069290215018882923785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36054565121201362130286506197783335804870571128330629740258561574435354371631631223112098898183355829617228019266659946241971052 : Int) * 35858190353648588028137759393483944440703381387750224703049024930248631151115592335807431575752953018735835069290215018882923785 = (36054565121201362130286506197783335804870571128330629740258561574435354371631631223112098898183355829617228019266659946241971052 : Int) * 35858190353648588028137759393483944440703381387750224703049024930248631151115592335807431575752953018735835069290215018882923785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082E0LogY ^ 2) * q11EdgeS004G009082E0LogH1)) = q11EdgeS004G009082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082E0LogY ^ 2) 0 5 q11EdgeS004G009082E0LogH1 q11EdgeS004G009082E0LogH0 q11EdgeS004G009082E0LogH1_exact hBridge32
theorem q11EdgeS004G009082E0LogP0_exact : (q11EdgeS004G009082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G009082E0LogP0 := by
  have hBridge1 : q11EdgeS004G009082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G009082E0LogP1_exact : (q11EdgeS004G009082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G009082E0LogP1 := by
  have hBridge1 : q11EdgeS004G009082E0LogP1 = N3.frac (103354055687465823968641) (6352973238193833013484929) := rfl
  have hBridge2 : q11EdgeS004G009082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082E0LogY = N3.frac (321487255871) (2520510511423) := rfl
  have hInt4 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (321487255871 : Int) * (321487255871 : Int) * (6352973238193833013484929 : Int) = (103354055687465823968641 : Int) * 2520510511423 * 2520510511423 := rfl
  have hBridge8 : (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogY) = N3.frac (103354055687465823968641) (6352973238193833013484929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082E0LogY ^ 2) = (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogY) := pow_two q11EdgeS004G009082E0LogY
  have hBridge10 : (q11EdgeS004G009082E0LogY ^ 2) = N3.frac (103354055687465823968641) (6352973238193833013484929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (103354055687465823968641 : Int) * (6352973238193833013484929 : Int) = (103354055687465823968641 : Int) * 1 * 6352973238193833013484929 := rfl
  have hBridge15 : (q11EdgeS004G009082E0LogP0 * (q11EdgeS004G009082E0LogY ^ 2)) = N3.frac (103354055687465823968641) (6352973238193833013484929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103354055687465823968641 : Int) * 6352973238193833013484929 = (103354055687465823968641 : Int) * 6352973238193833013484929 := rfl
  have hBridge19 : (q11EdgeS004G009082E0LogP0 * (q11EdgeS004G009082E0LogY ^ 2)) = q11EdgeS004G009082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082E0LogY ^ 2) 0 q11EdgeS004G009082E0LogP0 q11EdgeS004G009082E0LogP1 q11EdgeS004G009082E0LogP0_exact hBridge19
theorem q11EdgeS004G009082E0LogP2_exact : (q11EdgeS004G009082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G009082E0LogP2 := by
  have hBridge1 : q11EdgeS004G009082E0LogP2 = N3.frac (10682060827047786634759739503392494451351386881) (40360268965207036538658865343776852667557310135041) := rfl
  have hBridge2 : q11EdgeS004G009082E0LogP1 = N3.frac (103354055687465823968641) (6352973238193833013484929) := rfl
  have hBridge3 : q11EdgeS004G009082E0LogY = N3.frac (321487255871) (2520510511423) := rfl
  have hInt4 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (321487255871 : Int) * (321487255871 : Int) * (6352973238193833013484929 : Int) = (103354055687465823968641 : Int) * 2520510511423 * 2520510511423 := rfl
  have hBridge8 : (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogY) = N3.frac (103354055687465823968641) (6352973238193833013484929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082E0LogY ^ 2) = (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogY) := pow_two q11EdgeS004G009082E0LogY
  have hBridge10 : (q11EdgeS004G009082E0LogY ^ 2) = N3.frac (103354055687465823968641) (6352973238193833013484929) := hBridge9.trans hBridge8
  have hInt11 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40360268965207036538658865343776852667557310135041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103354055687465823968641 : Int) * (103354055687465823968641 : Int) * (40360268965207036538658865343776852667557310135041 : Int) = (10682060827047786634759739503392494451351386881 : Int) * 6352973238193833013484929 * 6352973238193833013484929 := rfl
  have hBridge15 : (q11EdgeS004G009082E0LogP1 * (q11EdgeS004G009082E0LogY ^ 2)) = N3.frac (10682060827047786634759739503392494451351386881) (40360268965207036538658865343776852667557310135041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40360268965207036538658865343776852667557310135041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40360268965207036538658865343776852667557310135041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10682060827047786634759739503392494451351386881 : Int) * 40360268965207036538658865343776852667557310135041 = (10682060827047786634759739503392494451351386881 : Int) * 40360268965207036538658865343776852667557310135041 := rfl
  have hBridge19 : (q11EdgeS004G009082E0LogP1 * (q11EdgeS004G009082E0LogY ^ 2)) = q11EdgeS004G009082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082E0LogY ^ 2) 1 q11EdgeS004G009082E0LogP1 q11EdgeS004G009082E0LogP2 q11EdgeS004G009082E0LogP1_exact hBridge19
theorem q11EdgeS004G009082E0LogP3_exact : (q11EdgeS004G009082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G009082E0LogP3 := by
  have hBridge1 : q11EdgeS004G009082E0LogP3 = N3.frac (1104034309575594175626772409185200376757807386351976317189526802798721) (256407708622265408817976260870578236711261355183683725193634332755008297089) := rfl
  have hBridge2 : q11EdgeS004G009082E0LogP2 = N3.frac (10682060827047786634759739503392494451351386881) (40360268965207036538658865343776852667557310135041) := rfl
  have hBridge3 : q11EdgeS004G009082E0LogY = N3.frac (321487255871) (2520510511423) := rfl
  have hInt4 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (321487255871 : Int) * (321487255871 : Int) * (6352973238193833013484929 : Int) = (103354055687465823968641 : Int) * 2520510511423 * 2520510511423 := rfl
  have hBridge8 : (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogY) = N3.frac (103354055687465823968641) (6352973238193833013484929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082E0LogY ^ 2) = (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogY) := pow_two q11EdgeS004G009082E0LogY
  have hBridge10 : (q11EdgeS004G009082E0LogY ^ 2) = N3.frac (103354055687465823968641) (6352973238193833013484929) := hBridge9.trans hBridge8
  have hInt11 : (40360268965207036538658865343776852667557310135041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (256407708622265408817976260870578236711261355183683725193634332755008297089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10682060827047786634759739503392494451351386881 : Int) * (103354055687465823968641 : Int) * (256407708622265408817976260870578236711261355183683725193634332755008297089 : Int) = (1104034309575594175626772409185200376757807386351976317189526802798721 : Int) * 40360268965207036538658865343776852667557310135041 * 6352973238193833013484929 := rfl
  have hBridge15 : (q11EdgeS004G009082E0LogP2 * (q11EdgeS004G009082E0LogY ^ 2)) = N3.frac (1104034309575594175626772409185200376757807386351976317189526802798721) (256407708622265408817976260870578236711261355183683725193634332755008297089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (256407708622265408817976260870578236711261355183683725193634332755008297089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (256407708622265408817976260870578236711261355183683725193634332755008297089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1104034309575594175626772409185200376757807386351976317189526802798721 : Int) * 256407708622265408817976260870578236711261355183683725193634332755008297089 = (1104034309575594175626772409185200376757807386351976317189526802798721 : Int) * 256407708622265408817976260870578236711261355183683725193634332755008297089 := rfl
  have hBridge19 : (q11EdgeS004G009082E0LogP2 * (q11EdgeS004G009082E0LogY ^ 2)) = q11EdgeS004G009082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082E0LogY ^ 2) 2 q11EdgeS004G009082E0LogP2 q11EdgeS004G009082E0LogP3 q11EdgeS004G009082E0LogP2_exact hBridge19
theorem q11EdgeS004G009082E0LogP4_exact : (q11EdgeS004G009082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G009082E0LogP4 := by
  have hBridge1 : q11EdgeS004G009082E0LogP4 = N3.frac (114106423512748843407444623374288457912936135921706214322503469697004946489016867402138908161) (1628951310943854271996751715441441769051583115587234913667177126551769238186942056595313417656071681) := rfl
  have hBridge2 : q11EdgeS004G009082E0LogP3 = N3.frac (1104034309575594175626772409185200376757807386351976317189526802798721) (256407708622265408817976260870578236711261355183683725193634332755008297089) := rfl
  have hBridge3 : q11EdgeS004G009082E0LogY = N3.frac (321487255871) (2520510511423) := rfl
  have hInt4 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (321487255871 : Int) * (321487255871 : Int) * (6352973238193833013484929 : Int) = (103354055687465823968641 : Int) * 2520510511423 * 2520510511423 := rfl
  have hBridge8 : (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogY) = N3.frac (103354055687465823968641) (6352973238193833013484929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082E0LogY ^ 2) = (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogY) := pow_two q11EdgeS004G009082E0LogY
  have hBridge10 : (q11EdgeS004G009082E0LogY ^ 2) = N3.frac (103354055687465823968641) (6352973238193833013484929) := hBridge9.trans hBridge8
  have hInt11 : (256407708622265408817976260870578236711261355183683725193634332755008297089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1628951310943854271996751715441441769051583115587234913667177126551769238186942056595313417656071681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1104034309575594175626772409185200376757807386351976317189526802798721 : Int) * (103354055687465823968641 : Int) * (1628951310943854271996751715441441769051583115587234913667177126551769238186942056595313417656071681 : Int) = (114106423512748843407444623374288457912936135921706214322503469697004946489016867402138908161 : Int) * 256407708622265408817976260870578236711261355183683725193634332755008297089 * 6352973238193833013484929 := rfl
  have hBridge15 : (q11EdgeS004G009082E0LogP3 * (q11EdgeS004G009082E0LogY ^ 2)) = N3.frac (114106423512748843407444623374288457912936135921706214322503469697004946489016867402138908161) (1628951310943854271996751715441441769051583115587234913667177126551769238186942056595313417656071681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1628951310943854271996751715441441769051583115587234913667177126551769238186942056595313417656071681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1628951310943854271996751715441441769051583115587234913667177126551769238186942056595313417656071681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (114106423512748843407444623374288457912936135921706214322503469697004946489016867402138908161 : Int) * 1628951310943854271996751715441441769051583115587234913667177126551769238186942056595313417656071681 = (114106423512748843407444623374288457912936135921706214322503469697004946489016867402138908161 : Int) * 1628951310943854271996751715441441769051583115587234913667177126551769238186942056595313417656071681 := rfl
  have hBridge19 : (q11EdgeS004G009082E0LogP3 * (q11EdgeS004G009082E0LogY ^ 2)) = q11EdgeS004G009082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082E0LogY ^ 2) 3 q11EdgeS004G009082E0LogP3 q11EdgeS004G009082E0LogP4 q11EdgeS004G009082E0LogP3_exact hBridge19
theorem q11EdgeS004G009082E0LogP5_exact : (q11EdgeS004G009082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G009082E0LogP5 := by
  have hBridge1 : q11EdgeS004G009082E0LogP5 = N3.frac (11793361650034203623026013816890089626959605791951148958029809173526746937869055773327881413273026771498515642979201) (10348684084747067251987809348768815134402130270634985484285432880302635252847212795326820079582381823588985589982746037195649) := rfl
  have hBridge2 : q11EdgeS004G009082E0LogP4 = N3.frac (114106423512748843407444623374288457912936135921706214322503469697004946489016867402138908161) (1628951310943854271996751715441441769051583115587234913667177126551769238186942056595313417656071681) := rfl
  have hBridge3 : q11EdgeS004G009082E0LogY = N3.frac (321487255871) (2520510511423) := rfl
  have hInt4 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (321487255871 : Int) * (321487255871 : Int) * (6352973238193833013484929 : Int) = (103354055687465823968641 : Int) * 2520510511423 * 2520510511423 := rfl
  have hBridge8 : (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogY) = N3.frac (103354055687465823968641) (6352973238193833013484929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082E0LogY ^ 2) = (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogY) := pow_two q11EdgeS004G009082E0LogY
  have hBridge10 : (q11EdgeS004G009082E0LogY ^ 2) = N3.frac (103354055687465823968641) (6352973238193833013484929) := hBridge9.trans hBridge8
  have hInt11 : (1628951310943854271996751715441441769051583115587234913667177126551769238186942056595313417656071681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10348684084747067251987809348768815134402130270634985484285432880302635252847212795326820079582381823588985589982746037195649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (114106423512748843407444623374288457912936135921706214322503469697004946489016867402138908161 : Int) * (103354055687465823968641 : Int) * (10348684084747067251987809348768815134402130270634985484285432880302635252847212795326820079582381823588985589982746037195649 : Int) = (11793361650034203623026013816890089626959605791951148958029809173526746937869055773327881413273026771498515642979201 : Int) * 1628951310943854271996751715441441769051583115587234913667177126551769238186942056595313417656071681 * 6352973238193833013484929 := rfl
  have hBridge15 : (q11EdgeS004G009082E0LogP4 * (q11EdgeS004G009082E0LogY ^ 2)) = N3.frac (11793361650034203623026013816890089626959605791951148958029809173526746937869055773327881413273026771498515642979201) (10348684084747067251987809348768815134402130270634985484285432880302635252847212795326820079582381823588985589982746037195649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10348684084747067251987809348768815134402130270634985484285432880302635252847212795326820079582381823588985589982746037195649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10348684084747067251987809348768815134402130270634985484285432880302635252847212795326820079582381823588985589982746037195649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11793361650034203623026013816890089626959605791951148958029809173526746937869055773327881413273026771498515642979201 : Int) * 10348684084747067251987809348768815134402130270634985484285432880302635252847212795326820079582381823588985589982746037195649 = (11793361650034203623026013816890089626959605791951148958029809173526746937869055773327881413273026771498515642979201 : Int) * 10348684084747067251987809348768815134402130270634985484285432880302635252847212795326820079582381823588985589982746037195649 := rfl
  have hBridge19 : (q11EdgeS004G009082E0LogP4 * (q11EdgeS004G009082E0LogY ^ 2)) = q11EdgeS004G009082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082E0LogY ^ 2) 4 q11EdgeS004G009082E0LogP4 q11EdgeS004G009082E0LogP5 q11EdgeS004G009082E0LogP4_exact hBridge19
theorem q11EdgeS004G009082E0LogP6_exact : (q11EdgeS004G009082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G009082E0LogP6 := by
  have hBridge1 : q11EdgeS004G009082E0LogP6 = N3.frac (1218891756720058917236365292365559622908970395347419296588448497109096046854067257003599362709071636912166871386290628760219278278439235841) (65744913040920558872614803507873228698606730417164037666469999931446961585321085015714128124526197850917854949682518841905632142609647769231685873921) := rfl
  have hBridge2 : q11EdgeS004G009082E0LogP5 = N3.frac (11793361650034203623026013816890089626959605791951148958029809173526746937869055773327881413273026771498515642979201) (10348684084747067251987809348768815134402130270634985484285432880302635252847212795326820079582381823588985589982746037195649) := rfl
  have hBridge3 : q11EdgeS004G009082E0LogY = N3.frac (321487255871) (2520510511423) := rfl
  have hInt4 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (321487255871 : Int) * (321487255871 : Int) * (6352973238193833013484929 : Int) = (103354055687465823968641 : Int) * 2520510511423 * 2520510511423 := rfl
  have hBridge8 : (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogY) = N3.frac (103354055687465823968641) (6352973238193833013484929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082E0LogY ^ 2) = (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogY) := pow_two q11EdgeS004G009082E0LogY
  have hBridge10 : (q11EdgeS004G009082E0LogY ^ 2) = N3.frac (103354055687465823968641) (6352973238193833013484929) := hBridge9.trans hBridge8
  have hInt11 : (10348684084747067251987809348768815134402130270634985484285432880302635252847212795326820079582381823588985589982746037195649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (65744913040920558872614803507873228698606730417164037666469999931446961585321085015714128124526197850917854949682518841905632142609647769231685873921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11793361650034203623026013816890089626959605791951148958029809173526746937869055773327881413273026771498515642979201 : Int) * (103354055687465823968641 : Int) * (65744913040920558872614803507873228698606730417164037666469999931446961585321085015714128124526197850917854949682518841905632142609647769231685873921 : Int) = (1218891756720058917236365292365559622908970395347419296588448497109096046854067257003599362709071636912166871386290628760219278278439235841 : Int) * 10348684084747067251987809348768815134402130270634985484285432880302635252847212795326820079582381823588985589982746037195649 * 6352973238193833013484929 := rfl
  have hBridge15 : (q11EdgeS004G009082E0LogP5 * (q11EdgeS004G009082E0LogY ^ 2)) = N3.frac (1218891756720058917236365292365559622908970395347419296588448497109096046854067257003599362709071636912166871386290628760219278278439235841) (65744913040920558872614803507873228698606730417164037666469999931446961585321085015714128124526197850917854949682518841905632142609647769231685873921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (65744913040920558872614803507873228698606730417164037666469999931446961585321085015714128124526197850917854949682518841905632142609647769231685873921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (65744913040920558872614803507873228698606730417164037666469999931446961585321085015714128124526197850917854949682518841905632142609647769231685873921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1218891756720058917236365292365559622908970395347419296588448497109096046854067257003599362709071636912166871386290628760219278278439235841 : Int) * 65744913040920558872614803507873228698606730417164037666469999931446961585321085015714128124526197850917854949682518841905632142609647769231685873921 = (1218891756720058917236365292365559622908970395347419296588448497109096046854067257003599362709071636912166871386290628760219278278439235841 : Int) * 65744913040920558872614803507873228698606730417164037666469999931446961585321085015714128124526197850917854949682518841905632142609647769231685873921 := rfl
  have hBridge19 : (q11EdgeS004G009082E0LogP5 * (q11EdgeS004G009082E0LogY ^ 2)) = q11EdgeS004G009082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082E0LogY ^ 2) 5 q11EdgeS004G009082E0LogP5 q11EdgeS004G009082E0LogP6 q11EdgeS004G009082E0LogP5_exact hBridge19
def q11EdgeS004G009082E0LogPositive : QI := ⟨((1806264857779 : Rat) / 1099511627776), ((28222888403 : Rat) / 17179869184)⟩
theorem q11EdgeS004G009082E0LogPositive_exact : logPos q11EdgeS004G009082E0LogArgument q11EdgeS004G009082E0LogK = q11EdgeS004G009082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G009082E0LogArgument q11EdgeS004G009082E0LogK q11EdgeS004G009082E0LogDown q11EdgeS004G009082E0LogUp q11EdgeS004G009082E0LogY q11EdgeS004G009082E0LogH0 q11EdgeS004G009082E0LogP6 q11EdgeS004G009082E0LogPositive
    q11EdgeS004G009082E0LogDown_exact q11EdgeS004G009082E0LogUp_exact q11EdgeS004G009082E0LogY_exact q11EdgeS004G009082E0LogH0_exact q11EdgeS004G009082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082E0LogDown = N3.frac (1420998883647) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G009082E0LogUp = N3.frac (22203107557) (17179869184) := rfl
  have hBridge6 : q11EdgeS004G009082E0LogY = N3.frac (321487255871) (2520510511423) := rfl
  have hBridge7 : q11EdgeS004G009082E0LogH0 = N3.frac (36054565121201362130286506197783335804870571128330629740258561574435354371631631223112098898183355829617228019266659946241971052) (35858190353648588028137759393483944440703381387750224703049024930248631151115592335807431575752953018735835069290215018882923785) := rfl
  have hBridge8 : q11EdgeS004G009082E0LogP6 = N3.frac (1218891756720058917236365292365559622908970395347419296588448497109096046854067257003599362709071636912166871386290628760219278278439235841) (65744913040920558872614803507873228698606730417164037666469999931446961585321085015714128124526197850917854949682518841905632142609647769231685873921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1420998883647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1420998883646 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G009082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2520510511423 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2520510511422 rfl
  have hInt15 : (0 : Int) * 2520510511423 ≤ (321487255871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321487255871 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G009082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35858190353648588028137759393483944440703381387750224703049024930248631151115592335807431575752953018735835069290215018882923785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (90380945706978087844823339043167539095976597519483738333665266134382454205244050835315568516645154379556351351433658498854233831491880896055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (321487255871 : Int) * (36054565121201362130286506197783335804870571128330629740258561574435354371631631223112098898183355829617228019266659946241971052 : Int) * (90380945706978087844823339043167539095976597519483738333665266134382454205244050835315568516645154379556351351433658498854233831491880896055 : Int) = (11591083202437294434093147656545398610920341028371534340393066454578907383221296650781752027396129692669593264219731223917039652473699046292 : Int) * 2520510511423 * 35858190353648588028137759393483944440703381387750224703049024930248631151115592335807431575752953018735835069290215018882923785 := rfl
  have hBridge21 : (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogH0) = N3.frac (11591083202437294434093147656545398610920341028371534340393066454578907383221296650781752027396129692669593264219731223917039652473699046292) (90380945706978087844823339043167539095976597519483738333665266134382454205244050835315568516645154379556351351433658498854233831491880896055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (90380945706978087844823339043167539095976597519483738333665266134382454205244050835315568516645154379556351351433658498854233831491880896055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (90380945706978087844823339043167539095976597519483738333665266134382454205244050835315568516645154379556351351433658498854233831491880896055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (11591083202437294434093147656545398610920341028371534340393066454578907383221296650781752027396129692669593264219731223917039652473699046292 : Int) * (90380945706978087844823339043167539095976597519483738333665266134382454205244050835315568516645154379556351351433658498854233831491880896055 : Int) = (23182166404874588868186295313090797221840682056743068680786132909157814766442593301563504054792259385339186528439462447834079304947398092584 : Int) * 1 * 90380945706978087844823339043167539095976597519483738333665266134382454205244050835315568516645154379556351351433658498854233831491880896055 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogH0)) = N3.frac (23182166404874588868186295313090797221840682056743068680786132909157814766442593301563504054792259385339186528439462447834079304947398092584) (90380945706978087844823339043167539095976597519483738333665266134382454205244050835315568516645154379556351351433658498854233831491880896055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (65744913040920558872614803507873228698606730417164037666469999931446961585321085015714128124526197850917854949682518841905632142609647769231685873921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (165710744392231339970729318698910206074175490811316018715997935026298156085817082842622879070716074774778646089186417497694398555673150568680047645853104408299583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (321487255871 : Int) * (1218891756720058917236365292365559622908970395347419296588448497109096046854067257003599362709071636912166871386290628760219278278439235841 : Int) * (165710744392231339970729318698910206074175490811316018715997935026298156085817082842622879070716074774778646089186417497694398555673150568680047645853104408299583 : Int) = (391858166071714264843762580932750389358242438830219815341853379373017364616488124849359265087223849068850599334413963849806086621967546995341280872511 : Int) * 2520510511423 * 65744913040920558872614803507873228698606730417164037666469999931446961585321085015714128124526197850917854949682518841905632142609647769231685873921 := rfl
  have hBridge31 : (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogP6) = N3.frac (391858166071714264843762580932750389358242438830219815341853379373017364616488124849359265087223849068850599334413963849806086621967546995341280872511) (165710744392231339970729318698910206074175490811316018715997935026298156085817082842622879070716074774778646089186417497694398555673150568680047645853104408299583) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2520510511423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (321487255871 : Int) * (321487255871 : Int) * (6352973238193833013484929 : Int) = (103354055687465823968641 : Int) * 2520510511423 * 2520510511423 := rfl
  have hBridge36 : (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogY) = N3.frac (103354055687465823968641) (6352973238193833013484929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G009082E0LogY ^ 2) = (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogY) := pow_two q11EdgeS004G009082E0LogY
  have hBridge38 : (q11EdgeS004G009082E0LogY ^ 2) = N3.frac (103354055687465823968641) (6352973238193833013484929) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6352973238193833013484929 - (103354055687465823968641 : Int) * 1) * (6352973238193833013484929 : Int) = (6249619182506367189516288 : Int) * 1 * 6352973238193833013484929 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G009082E0LogY ^ 2)) = N3.frac (6249619182506367189516288) (6352973238193833013484929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (165710744392231339970729318698910206074175490811316018715997935026298156085817082842622879070716074774778646089186417497694398555673150568680047645853104408299583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6352973238193833013484929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (163014860612812916165124296914635481611561654077014529046941437948611954026419999307529583729301509371775062865171745316049335375406860984214249410984545957707776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6249619182506367189516288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (391858166071714264843762580932750389358242438830219815341853379373017364616488124849359265087223849068850599334413963849806086621967546995341280872511 : Int) * 6352973238193833013484929 * (163014860612812916165124296914635481611561654077014529046941437948611954026419999307529583729301509371775062865171745316049335375406860984214249410984545957707776 : Int) = (391858166071714264843762580932750389358242438830219815341853379373017364616488124849359265087223849068850599334413963849806086621967546995341280872511 : Int) * 165710744392231339970729318698910206074175490811316018715997935026298156085817082842622879070716074774778646089186417497694398555673150568680047645853104408299583 * (6249619182506367189516288 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogP6) / ((1 : Rat) - (q11EdgeS004G009082E0LogY ^ 2))) = N3.frac (391858166071714264843762580932750389358242438830219815341853379373017364616488124849359265087223849068850599334413963849806086621967546995341280872511) (163014860612812916165124296914635481611561654077014529046941437948611954026419999307529583729301509371775062865171745316049335375406860984214249410984545957707776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (163014860612812916165124296914635481611561654077014529046941437948611954026419999307529583729301509371775062865171745316049335375406860984214249410984545957707776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (81507430306406458082562148457317740805780827038507264523470718974305977013209999653764791864650754685887531432585872658024667687703430492107124705492272978853888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (391858166071714264843762580932750389358242438830219815341853379373017364616488124849359265087223849068850599334413963849806086621967546995341280872511 : Int) * (81507430306406458082562148457317740805780827038507264523470718974305977013209999653764791864650754685887531432585872658024667687703430492107124705492272978853888 : Int) = (391858166071714264843762580932750389358242438830219815341853379373017364616488124849359265087223849068850599334413963849806086621967546995341280872511 : Int) * 1 * 163014860612812916165124296914635481611561654077014529046941437948611954026419999307529583729301509371775062865171745316049335375406860984214249410984545957707776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogP6) / ((1 : Rat) - (q11EdgeS004G009082E0LogY ^ 2)))) = N3.frac (391858166071714264843762580932750389358242438830219815341853379373017364616488124849359265087223849068850599334413963849806086621967546995341280872511) (81507430306406458082562148457317740805780827038507264523470718974305977013209999653764791864650754685887531432585872658024667687703430492107124705492272978853888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G009082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G009082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G009082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G009082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((22203107557 : Int) * 1099511627776 - (1420998883647 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G009082E0LogUp - q11EdgeS004G009082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1420998883647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1420998883647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1420998883647 : Int) = (1 : Int) * 1099511627776 * (1420998883647 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G009082E0LogUp - q11EdgeS004G009082E0LogDown) / q11EdgeS004G009082E0LogDown) = N3.frac (1) (1420998883647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (90380945706978087844823339043167539095976597519483738333665266134382454205244050835315568516645154379556351351433658498854233831491880896055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (81507430306406458082562148457317740805780827038507264523470718974305977013209999653764791864650754685887531432585872658024667687703430492107124705492272978853888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13448726000557065583622754495457427232953836461353698646372668630760486207179649942871190657667374523171442686376668988574070168471066031197675576406225041510891520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((23182166404874588868186295313090797221840682056743068680786132909157814766442593301563504054792259385339186528439462447834079304947398092584 : Int) * 81507430306406458082562148457317740805780827038507264523470718974305977013209999653764791864650754685887531432585872658024667687703430492107124705492272978853888 - (391858166071714264843762580932750389358242438830219815341853379373017364616488124849359265087223849068850599334413963849806086621967546995341280872511 : Int) * 90380945706978087844823339043167539095976597519483738333665266134382454205244050835315568516645154379556351351433658498854233831491880896055) * (13448726000557065583622754495457427232953836461353698646372668630760486207179649942871190657667374523171442686376668988574070168471066031197675576406225041510891520 : Int) = (3449516948886745720319976587485612975309897706122132653973248475933106585356281349298886195163773286580326789898042287948942969019168702486418860638302119436988261 : Int) * 90380945706978087844823339043167539095976597519483738333665266134382454205244050835315568516645154379556351351433658498854233831491880896055 * 81507430306406458082562148457317740805780827038507264523470718974305977013209999653764791864650754685887531432585872658024667687703430492107124705492272978853888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogP6) / ((1 : Rat) - (q11EdgeS004G009082E0LogY ^ 2))))) = N3.frac (3449516948886745720319976587485612975309897706122132653973248475933106585356281349298886195163773286580326789898042287948942969019168702486418860638302119436988261) (13448726000557065583622754495457427232953836461353698646372668630760486207179649942871190657667374523171442686376668988574070168471066031197675576406225041510891520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G009082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (13448726000557065583622754495457427232953836461353698646372668630760486207179649942871190657667374523171442686376668988574070168471066031197675576406225041510891520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1282570457511622007715487908883803103728660246024484505307452071262405987470593447005385461584794475857872265470187090737730995986086466903464849129316810752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((3449516948886745720319976587485612975309897706122132653973248475933106585356281349298886195163773286580326789898042287948942969019168702486418860638302119436988261 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 13448726000557065583622754495457427232953836461353698646372668630760486207179649942871190657667374523171442686376668988574070168471066031197675576406225041510891520) * (1282570457511622007715487908883803103728660246024484505307452071262405987470593447005385461584794475857872265470187090737730995986086466903464849129316810752000000000000000000000 : Int) = (2106991764803453891786486388910036075209205718867618488792337394652016365767822448584430667753816203730211505963495251151944360794892280668119557439960690957855040097744640606293 : Int) * 13448726000557065583622754495457427232953836461353698646372668630760486207179649942871190657667374523171442686376668988574070168471066031197675576406225041510891520 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogP6) / ((1 : Rat) - (q11EdgeS004G009082E0LogY ^ 2))))) + ((q11EdgeS004G009082E0LogK : Rat) * L2.lo)) = N3.frac (2106991764803453891786486388910036075209205718867618488792337394652016365767822448584430667753816203730211505963495251151944360794892280668119557439960690957855040097744640606293) (1282570457511622007715487908883803103728660246024484505307452071262405987470593447005385461584794475857872265470187090737730995986086466903464849129316810752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (90380945706978087844823339043167539095976597519483738333665266134382454205244050835315568516645154379556351351433658498854233831491880896055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (81507430306406458082562148457317740805780827038507264523470718974305977013209999653764791864650754685887531432585872658024667687703430492107124705492272978853888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13448726000557065583622754495457427232953836461353698646372668630760486207179649942871190657667374523171442686376668988574070168471066031197675576406225041510891520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((23182166404874588868186295313090797221840682056743068680786132909157814766442593301563504054792259385339186528439462447834079304947398092584 : Int) * 81507430306406458082562148457317740805780827038507264523470718974305977013209999653764791864650754685887531432585872658024667687703430492107124705492272978853888 + (391858166071714264843762580932750389358242438830219815341853379373017364616488124849359265087223849068850599334413963849806086621967546995341280872511 : Int) * 90380945706978087844823339043167539095976597519483738333665266134382454205244050835315568516645154379556351351433658498854233831491880896055) * (13448726000557065583622754495457427232953836461353698646372668630760486207179649942871190657667374523171442686376668988574070168471066031197675576406225041510891520 : Int) = (3449516949016058915123642294884054627017705334610352658787221014995918200549377079622327276364061844059110660090762985729299577089604711071668151146764742124916891 : Int) * 90380945706978087844823339043167539095976597519483738333665266134382454205244050835315568516645154379556351351433658498854233831491880896055 * 81507430306406458082562148457317740805780827038507264523470718974305977013209999653764791864650754685887531432585872658024667687703430492107124705492272978853888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogP6) / ((1 : Rat) - (q11EdgeS004G009082E0LogY ^ 2))))) = N3.frac (3449516949016058915123642294884054627017705334610352658787221014995918200549377079622327276364061844059110660090762985729299577089604711071668151146764742124916891) (13448726000557065583622754495457427232953836461353698646372668630760486207179649942871190657667374523171442686376668988574070168471066031197675576406225041510891520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (13448726000557065583622754495457427232953836461353698646372668630760486207179649942871190657667374523171442686376668988574070168471066031197675576406225041510891520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1420998883647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (13448726000557065583622754495457427232953836461353698646372668630760486207179649942871190657667374523171442686376668988574070168471066031197675576406225041510891520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((3449516949016058915123642294884054627017705334610352658787221014995918200549377079622327276364061844059110660090762985729299577089604711071668151146764742124916891 : Int) * 1420998883647 + (1 : Int) * 13448726000557065583622754495457427232953836461353698646372668630760486207179649942871190657667374523171442686376668988574070168471066031197675576406225041510891520) * (13448726000557065583622754495457427232953836461353698646372668630760486207179649942871190657667374523171442686376668988574070168471066031197675576406225041510891520 : Int) = (3449516949025523191384043605025790401227849017966781358618749545377862004986303470039826482338278788177812695466234301844645691307447579192717005171007537411281051 : Int) * 13448726000557065583622754495457427232953836461353698646372668630760486207179649942871190657667374523171442686376668988574070168471066031197675576406225041510891520 * 1420998883647 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogP6) / ((1 : Rat) - (q11EdgeS004G009082E0LogY ^ 2))))) + ((q11EdgeS004G009082E0LogUp - q11EdgeS004G009082E0LogDown) / q11EdgeS004G009082E0LogDown)) = N3.frac (3449516949025523191384043605025790401227849017966781358618749545377862004986303470039826482338278788177812695466234301844645691307447579192717005171007537411281051) (13448726000557065583622754495457427232953836461353698646372668630760486207179649942871190657667374523171442686376668988574070168471066031197675576406225041510891520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G009082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (13448726000557065583622754495457427232953836461353698646372668630760486207179649942871190657667374523171442686376668988574070168471066031197675576406225041510891520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1282570457511622007715487908883803103728660246024484505307452071262405987470593447005385461584794475857872265470187090737730995986086466903464849129316810752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((3449516949025523191384043605025790401227849017966781358618749545377862004986303470039826482338278788177812695466234301844645691307447579192717005171007537411281051 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 13448726000557065583622754495457427232953836461353698646372668630760486207179649942871190657667374523171442686376668988574070168471066031197675576406225041510891520) * (1282570457511622007715487908883803103728660246024484505307452071262405987470593447005385461584794475857872265470187090737730995986086466903464849129316810752000000000000000000000 : Int) = (2106991764816688742774012755100115912730300691557777672209791994258288378184925973555673692540657100478108490720301316038232584792106809198569070386055923924915905609907082821547 : Int) * 13448726000557065583622754495457427232953836461353698646372668630760486207179649942871190657667374523171442686376668988574070168471066031197675576406225041510891520 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogP6) / ((1 : Rat) - (q11EdgeS004G009082E0LogY ^ 2))))) + ((q11EdgeS004G009082E0LogUp - q11EdgeS004G009082E0LogDown) / q11EdgeS004G009082E0LogDown)) + ((q11EdgeS004G009082E0LogK : Rat) * L2.hi)) = N3.frac (2106991764816688742774012755100115912730300691557777672209791994258288378184925973555673692540657100478108490720301316038232584792106809198569070386055923924915905609907082821547) (1282570457511622007715487908883803103728660246024484505307452071262405987470593447005385461584794475857872265470187090737730995986086466903464849129316810752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1282570457511622007715487908883803103728660246024484505307452071262405987470593447005385461584794475857872265470187090737730995986086466903464849129316810752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1806264857779 : Int) * 1282570457511622007715487908883803103728660246024484505307452071262405987470593447005385461584794475857872265470187090737730995986086466903464849129316810752000000000000000000000 ≤ (2106991764803453891786486388910036075209205718867618488792337394652016365767822448584430667753816203730211505963495251151944360794892280668119557439960690957855040097744640606293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 895645259299597674545235683068855800556784937662015061984707458040736026109486255680025914965199463630976812610837591007356779797665194900789552129741711508959939405323979194368 rfl
  have hInt114 : (2106991764803453891786486388910036075209205718867618488792337394652016365767822448584430667753816203730211505963495251151944360794892280668119557439960690957855040097744640606293 : Int) * 1099511627776 < ((1806264857779 : Int)+1) * 1282570457511622007715487908883803103728660246024484505307452071262405987470593447005385461584794475857872265470187090737730995986086466903464849129316810752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386925198212024333170252225814947303171875308362469443322744613221669961361107191325359546619595012226895452859349499730374216188421272002675296999575099243040060594676020805631 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogP6) / ((1 : Rat) - (q11EdgeS004G009082E0LogY ^ 2))))) + ((q11EdgeS004G009082E0LogK : Rat) * L2.lo))) = N3.frac (1806264857779) 1099511627776 := root129_rdn_cert (1806264857779 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1282570457511622007715487908883803103728660246024484505307452071262405987470593447005385461584794475857872265470187090737730995986086466903464849129316810752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1806264857792 : Int)-1) * 1282570457511622007715487908883803103728660246024484505307452071262405987470593447005385461584794475857872265470187090737730995986086466903464849129316810752000000000000000000000 < (2106991764816688742774012755100115912730300691557777672209791994258288378184925973555673692540657100478108490720301316038232584792106809198569070386055923924915905609907082821547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56672321828049543332314352679952716260051441248654341965751674652645180701246665080750183955424168054605524840434012032036382355564752406766305304970412230106705230788896489471 rfl
  have hInt118 : (2106991764816688742774012755100115912730300691557777672209791994258288378184925973555673692540657100478108490720301316038232584792106809198569070386055923924915905609907082821547 : Int) * 1099511627776 ≤ (1806264857792 : Int) * 1282570457511622007715487908883803103728660246024484505307452071262405987470593447005385461584794475857872265470187090737730995986086466903464849129316810752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1225898135683572464383173556203850387468608804775830163341700396609760806769346781924635277629370307803266740629753078705694613630521714496698543824346398521893294769211103510528 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogP6) / ((1 : Rat) - (q11EdgeS004G009082E0LogY ^ 2))))) + ((q11EdgeS004G009082E0LogUp - q11EdgeS004G009082E0LogDown) / q11EdgeS004G009082E0LogDown)) + ((q11EdgeS004G009082E0LogK : Rat) * L2.hi))) = N3.frac (1806264857792) 1099511627776 := root129_rup_cert (1806264857792 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G009082E0LogPositive.lo = N3.frac (1806264857779) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G009082E0LogPositive.hi = N3.frac (28222888403) (17179869184) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1806264857779 : Int) * 1099511627776 = (1806264857779 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogP6) / ((1 : Rat) - (q11EdgeS004G009082E0LogY ^ 2))))) + ((q11EdgeS004G009082E0LogK : Rat) * L2.lo))) = q11EdgeS004G009082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1806264857792 : Int) * 17179869184 = (28222888403 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G009082E0LogY * q11EdgeS004G009082E0LogP6) / ((1 : Rat) - (q11EdgeS004G009082E0LogY ^ 2))))) + ((q11EdgeS004G009082E0LogUp - q11EdgeS004G009082E0LogDown) / q11EdgeS004G009082E0LogDown)) + ((q11EdgeS004G009082E0LogK : Rat) * L2.hi))) = q11EdgeS004G009082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G009082E0LogValue : QI := ⟨((1806264857779 : Rat) / 1099511627776), ((28222888403 : Rat) / 17179869184)⟩
theorem q11EdgeS004G009082E0LogValue_exact : logI q11EdgeS004G009082E0LogArgument = q11EdgeS004G009082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G009082E0LogArgument q11EdgeS004G009082E0LogK q11EdgeS004G009082E0LogPositive q11EdgeS004G009082E0LogValue q11EdgeS004G009082E0LogK_exact q11EdgeS004G009082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082E0LogArgument = N3.frac (38056177603651773674049671723477280758561) (7361583859325835640989132708864025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7361583859325835640989132708864025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7361583859325835640989132708864024999999 rfl
  have hInt7 : (0 : Int) * 7361583859325835640989132708864025000000 < (38056177603651773674049671723477280758561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38056177603651773674049671723477280758560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G009082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082E0LogPositive.lo = N3.frac (1806264857779) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G009082E0LogPositive.hi = N3.frac (28222888403) (17179869184) := rfl
  have hBridge11 : q11EdgeS004G009082E0LogValue.lo = N3.frac (1806264857779) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G009082E0LogValue.hi = N3.frac (28222888403) (17179869184) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1806264857779 : Int) * 1099511627776 = (1806264857779 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G009082E0LogPositive.lo = q11EdgeS004G009082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28222888403 : Int) * 17179869184 = (28222888403 : Int) * 17179869184 := rfl
  have hBridge20 : q11EdgeS004G009082E0LogPositive.hi = q11EdgeS004G009082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G009082E0AtanMagnitude : Rat := ((186847264139541585169 : Rat) / 56073857431250000000)
def q11EdgeS004G009082E0AtanReduced : Rat := ((56073857431250000000 : Rat) / 186847264139541585169)
def q11EdgeS004G009082E0AtanRatio : Rat := ((37448165585458414831 : Rat) / 803462913989416340676)
def q11EdgeS004G009082E0AtanDown : Rat := ((51246538929 : Rat) / 1099511627776)
def q11EdgeS004G009082E0AtanUp : Rat := ((25623269465 : Rat) / 549755813888)
def q11EdgeS004G009082E0AtanIndex : Nat := 1
theorem q11EdgeS004G009082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G009082E0AtanArgument = q11EdgeS004G009082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G009082E0AtanArgument = N3.frac (186847264139541585169) (56073857431250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt5 : (0 : Int) * 56073857431250000000 ≤ (186847264139541585169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186847264139541585169 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G009082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G009082E0AtanMagnitude = N3.frac (186847264139541585169) (56073857431250000000) := rfl
  have hInt8 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (186847264139541585169 : Int) * 56073857431250000000 = (186847264139541585169 : Int) * 56073857431250000000 := rfl
  have hBridge11 : q11EdgeS004G009082E0AtanArgument = q11EdgeS004G009082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G009082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G009082E0AtanMagnitude = q11EdgeS004G009082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G009082E0AtanMagnitude = N3.frac (186847264139541585169) (56073857431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt5 : (1 : Int) * 56073857431250000000 < (186847264139541585169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130773406708291585168 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G009082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (186847264139541585169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (186847264139541585169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 56073857431250000000 * (186847264139541585169 : Int) = (56073857431250000000 : Int) * 1 * (186847264139541585169 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G009082E0AtanMagnitude) = N3.frac (56073857431250000000) (186847264139541585169) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G009082E0AtanReduced = N3.frac (56073857431250000000) (186847264139541585169) := rfl
  have hInt14 : (186847264139541585169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (186847264139541585169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (56073857431250000000 : Int) * 186847264139541585169 = (56073857431250000000 : Int) * 186847264139541585169 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G009082E0AtanMagnitude) = q11EdgeS004G009082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G009082E0AtanIndex_exact : atIdx q11EdgeS004G009082E0AtanReduced = q11EdgeS004G009082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G009082E0AtanReduced = N3.frac (56073857431250000000) (186847264139541585169) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (186847264139541585169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186847264139541585168 rfl
  have hInt12 : (1 : Int) * 186847264139541585169 ≤ (56073857431250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 261743595310458414831 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G009082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (186847264139541585169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186847264139541585168 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (56073857431250000000 : Int) * 8 < (3 : Int) * 186847264139541585169 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111950932968624755506 rfl
  have hBridge25 : q11EdgeS004G009082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G009082E0AtanIndex]
theorem q11EdgeS004G009082E0AtanRatio_exact : (q11EdgeS004G009082E0AtanReduced - (q11EdgeS004G009082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G009082E0AtanReduced * ((q11EdgeS004G009082E0AtanIndex : Rat) / 4)) = q11EdgeS004G009082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G009082E0AtanReduced = N3.frac (56073857431250000000) (186847264139541585169) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G009082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G009082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G009082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G009082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (186847264139541585169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (747389056558166340676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((56073857431250000000 : Int) * 4 - (1 : Int) * 186847264139541585169) * (747389056558166340676 : Int) = (37448165585458414831 : Int) * 186847264139541585169 * 4 := rfl
  have hBridge16 : (q11EdgeS004G009082E0AtanReduced - ((q11EdgeS004G009082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (37448165585458414831) (747389056558166340676) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (186847264139541585169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (186847264139541585169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56073857431250000000 : Int) * (1 : Int) * (186847264139541585169 : Int) = (14018464357812500000 : Int) * 186847264139541585169 * 4 := rfl
  have hBridge22 : (q11EdgeS004G009082E0AtanReduced * ((q11EdgeS004G009082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (14018464357812500000) (186847264139541585169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (186847264139541585169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186847264139541585169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 186847264139541585169 + (14018464357812500000 : Int) * 1) * (186847264139541585169 : Int) = (200865728497354085169 : Int) * 1 * 186847264139541585169 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G009082E0AtanReduced * ((q11EdgeS004G009082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (200865728497354085169) (186847264139541585169) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (747389056558166340676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (186847264139541585169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (803462913989416340676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (200865728497354085169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (37448165585458414831 : Int) * 186847264139541585169 * (803462913989416340676 : Int) = (37448165585458414831 : Int) * 747389056558166340676 * (200865728497354085169 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G009082E0AtanReduced - ((q11EdgeS004G009082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082E0AtanReduced * ((q11EdgeS004G009082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (37448165585458414831) (803462913989416340676) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G009082E0AtanRatio = N3.frac (37448165585458414831) (803462913989416340676) := rfl
  have hInt35 : (803462913989416340676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (803462913989416340676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (37448165585458414831 : Int) * 803462913989416340676 = (37448165585458414831 : Int) * 803462913989416340676 := rfl
  have hBridge38 : ((q11EdgeS004G009082E0AtanReduced - ((q11EdgeS004G009082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082E0AtanReduced * ((q11EdgeS004G009082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G009082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G009082E0AtanDown_exact : rdn q11EdgeS004G009082E0AtanRatio = q11EdgeS004G009082E0AtanDown := by
  have hBridge1 : q11EdgeS004G009082E0AtanRatio = N3.frac (37448165585458414831) (803462913989416340676) := rfl
  have hInt2 : 0 < (803462913989416340676 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (51246538929 : Int) * 803462913989416340676 ≤ (37448165585458414831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 326162529548109769852 rfl
  have hInt4 : (37448165585458414831 : Int) * 1099511627776 < ((51246538929 : Int)+1) * 803462913989416340676 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 477300384441306570823 rfl
  have hBridge5 : (rdn q11EdgeS004G009082E0AtanRatio) = N3.frac (51246538929) 1099511627776 := root129_rdn_cert (51246538929 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082E0AtanDown = N3.frac (51246538929) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51246538929 : Int) * 1099511627776 = (51246538929 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G009082E0AtanRatio) = q11EdgeS004G009082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G009082E0AtanUp_exact : rup q11EdgeS004G009082E0AtanRatio = q11EdgeS004G009082E0AtanUp := by
  have hBridge1 : q11EdgeS004G009082E0AtanRatio = N3.frac (37448165585458414831) (803462913989416340676) := rfl
  have hInt2 : 0 < (803462913989416340676 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((51246538930 : Int)-1) * 803462913989416340676 < (37448165585458414831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326162529548109769851 rfl
  have hInt4 : (37448165585458414831 : Int) * 1099511627776 ≤ (51246538930 : Int) * 803462913989416340676 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 477300384441306570824 rfl
  have hBridge5 : (rup q11EdgeS004G009082E0AtanRatio) = N3.frac (51246538930) 1099511627776 := root129_rup_cert (51246538930 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082E0AtanUp = N3.frac (25623269465) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51246538930 : Int) * 549755813888 = (25623269465 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G009082E0AtanRatio) = q11EdgeS004G009082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G009082E0AtanH0 : Rat := ((993447248223441911549803957909150076082192428672124774336304425475666870129854412566018431065688593717167383232529102626877 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G009082E0AtanH1 : Rat := ((821284804389758452018652256208908929279699519048860176121954950934133156744158761159112313162522089 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G009082E0AtanH2 : Rat := ((135836478650605941811766138898185180422283787747276439503728572240084388477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G009082E0AtanH3 : Rat := ((16049403338558174497485381080781841243332864355655 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G009082E0AtanH4 : Rat := ((13274548145991107309564567 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G009082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082E0AtanP1 : Rat := ((2626207752201512467041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G009082E0AtanP2 : Rat := ((6896967157723320710176044678036950111295681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G009082E0AtanP3 : Rat := ((18112868616292216387300053931365405441212644572201744199318149921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G009082E0AtanP4 : Rat := ((47568155974714101013647384514940545923157421196036909426598609959596199212628609253761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G009082E0AtanP5 : Rat := ((124923859978724864528807541517572184785770826393776049971676086978962899760161093354709766128494181117791201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G009082E0AtanP6 : Rat := ((328076009511063509517301486074078435609059807579761872287010249214631174731410114735215722646249922407524279027049335930232306241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G009082E0AtanH6_exact : hsum (-q11EdgeS004G009082E0AtanDown ^ 2) 6 0 = q11EdgeS004G009082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G009082E0AtanDown = N3.frac (51246538929) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51246538929 : Int) * (51246538929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2626207752201512467041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanDown) = N3.frac (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082E0AtanDown ^ 2) = (q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanDown) := pow_two q11EdgeS004G009082E0AtanDown
  have hBridge8 : (q11EdgeS004G009082E0AtanDown ^ 2) = N3.frac (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082E0AtanDown ^ 2)) = N3.frac (-2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G009082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G009082E0AtanH5_exact : hsum (-q11EdgeS004G009082E0AtanDown ^ 2) 5 1 = q11EdgeS004G009082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G009082E0AtanDown = N3.frac (51246538929) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51246538929 : Int) * (51246538929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2626207752201512467041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanDown) = N3.frac (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082E0AtanDown ^ 2) = (q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanDown) := pow_two q11EdgeS004G009082E0AtanDown
  have hBridge8 : (q11EdgeS004G009082E0AtanDown ^ 2) = N3.frac (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082E0AtanDown ^ 2)) = N3.frac (-2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2626207752201512467041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082E0AtanDown ^ 2)) * q11EdgeS004G009082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082E0AtanDown ^ 2)) * q11EdgeS004G009082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082E0AtanDown ^ 2)) * q11EdgeS004G009082E0AtanH6)) = q11EdgeS004G009082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082E0AtanDown ^ 2) 5 0 q11EdgeS004G009082E0AtanH6 q11EdgeS004G009082E0AtanH5 q11EdgeS004G009082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dda47e4f46f17b23 : q11EdgeS004G009082E0AtanH4 = N3.frac (13274548145991107309564567) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G009082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082E0AtanH4_exact : hsum (-q11EdgeS004G009082E0AtanDown ^ 2) 4 2 = q11EdgeS004G009082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G009082E0AtanDown = N3.frac (51246538929) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51246538929 : Int) * (51246538929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2626207752201512467041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanDown) = N3.frac (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082E0AtanDown ^ 2) = (q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanDown) := pow_two q11EdgeS004G009082E0AtanDown
  have hBridge8 : (q11EdgeS004G009082E0AtanDown ^ 2) = N3.frac (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082E0AtanDown ^ 2)) = N3.frac (-2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082E0AtanH4 = N3.frac (13274548145991107309564567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dda47e4f46f17b23
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2626207752201512467041 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2626207752201512467041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082E0AtanDown ^ 2)) * q11EdgeS004G009082E0AtanH5) = N3.frac (-2626207752201512467041) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2626207752201512467041 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13274548145991107309564567 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082E0AtanDown ^ 2)) * q11EdgeS004G009082E0AtanH5)) = N3.frac (13274548145991107309564567) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13274548145991107309564567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13274548145991107309564567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082E0AtanDown ^ 2)) * q11EdgeS004G009082E0AtanH5)) = q11EdgeS004G009082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082E0AtanDown ^ 2) 4 1 q11EdgeS004G009082E0AtanH5 q11EdgeS004G009082E0AtanH4 q11EdgeS004G009082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dd3290f227aa7e59 : q11EdgeS004G009082E0AtanH3 = N3.frac (16049403338558174497485381080781841243332864355655) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G009082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082E0AtanH3_exact : hsum (-q11EdgeS004G009082E0AtanDown ^ 2) 3 3 = q11EdgeS004G009082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G009082E0AtanDown = N3.frac (51246538929) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51246538929 : Int) * (51246538929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2626207752201512467041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanDown) = N3.frac (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082E0AtanDown ^ 2) = (q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanDown) := pow_two q11EdgeS004G009082E0AtanDown
  have hBridge8 : (q11EdgeS004G009082E0AtanDown ^ 2) = N3.frac (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082E0AtanDown ^ 2)) = N3.frac (-2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082E0AtanH3 = N3.frac (16049403338558174497485381080781841243332864355655) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dd3290f227aa7e59
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082E0AtanH4 = N3.frac (13274548145991107309564567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dda47e4f46f17b23
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2626207752201512467041 : Int) * (13274548145991107309564567 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-3873524583108228965021725585324567554627659583 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082E0AtanDown ^ 2)) * q11EdgeS004G009082E0AtanH4) = N3.frac (-3873524583108228965021725585324567554627659583) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-3873524583108228965021725585324567554627659583 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16049403338558174497485381080781841243332864355655 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082E0AtanDown ^ 2)) * q11EdgeS004G009082E0AtanH4)) = N3.frac (16049403338558174497485381080781841243332864355655) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16049403338558174497485381080781841243332864355655 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16049403338558174497485381080781841243332864355655 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082E0AtanDown ^ 2)) * q11EdgeS004G009082E0AtanH4)) = q11EdgeS004G009082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082E0AtanDown ^ 2) 3 2 q11EdgeS004G009082E0AtanH4 q11EdgeS004G009082E0AtanH3 q11EdgeS004G009082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f3c7b8987fdc16d1 : q11EdgeS004G009082E0AtanH2 = N3.frac (135836478650605941811766138898185180422283787747276439503728572240084388477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G009082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082E0AtanH2_exact : hsum (-q11EdgeS004G009082E0AtanDown ^ 2) 2 4 = q11EdgeS004G009082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G009082E0AtanDown = N3.frac (51246538929) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51246538929 : Int) * (51246538929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2626207752201512467041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanDown) = N3.frac (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082E0AtanDown ^ 2) = (q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanDown) := pow_two q11EdgeS004G009082E0AtanDown
  have hBridge8 : (q11EdgeS004G009082E0AtanDown ^ 2) = N3.frac (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082E0AtanDown ^ 2)) = N3.frac (-2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082E0AtanH2 = N3.frac (135836478650605941811766138898185180422283787747276439503728572240084388477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f3c7b8987fdc16d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082E0AtanH3 = N3.frac (16049403338558174497485381080781841243332864355655) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dd3290f227aa7e59
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2626207752201512467041 : Int) * (16049403338558174497485381080781841243332864355655 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-42149067465930313229553731803909059286494462429244054327021051889466855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082E0AtanDown ^ 2)) * q11EdgeS004G009082E0AtanH3) = N3.frac (-42149067465930313229553731803909059286494462429244054327021051889466855) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-42149067465930313229553731803909059286494462429244054327021051889466855 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135836478650605941811766138898185180422283787747276439503728572240084388477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082E0AtanDown ^ 2)) * q11EdgeS004G009082E0AtanH3)) = N3.frac (135836478650605941811766138898185180422283787747276439503728572240084388477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135836478650605941811766138898185180422283787747276439503728572240084388477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135836478650605941811766138898185180422283787747276439503728572240084388477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082E0AtanDown ^ 2)) * q11EdgeS004G009082E0AtanH3)) = q11EdgeS004G009082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082E0AtanDown ^ 2) 2 3 q11EdgeS004G009082E0AtanH3 q11EdgeS004G009082E0AtanH2 q11EdgeS004G009082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_77a2ce5ac8859d6a : q11EdgeS004G009082E0AtanH1 = N3.frac (821284804389758452018652256208908929279699519048860176121954950934133156744158761159112313162522089) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G009082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082E0AtanH1_exact : hsum (-q11EdgeS004G009082E0AtanDown ^ 2) 1 5 = q11EdgeS004G009082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G009082E0AtanDown = N3.frac (51246538929) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51246538929 : Int) * (51246538929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2626207752201512467041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanDown) = N3.frac (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082E0AtanDown ^ 2) = (q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanDown) := pow_two q11EdgeS004G009082E0AtanDown
  have hBridge8 : (q11EdgeS004G009082E0AtanDown ^ 2) = N3.frac (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082E0AtanDown ^ 2)) = N3.frac (-2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082E0AtanH1 = N3.frac (821284804389758452018652256208908929279699519048860176121954950934133156744158761159112313162522089) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_77a2ce5ac8859d6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082E0AtanH2 = N3.frac (135836478650605941811766138898185180422283787747276439503728572240084388477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f3c7b8987fdc16d1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2626207752201512467041 : Int) * (135836478650605941811766138898185180422283787747276439503728572240084388477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-356734813263976567810366888789544947447240686150380102552022692473812560462616866576030102686557 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082E0AtanDown ^ 2)) * q11EdgeS004G009082E0AtanH2) = N3.frac (-356734813263976567810366888789544947447240686150380102552022692473812560462616866576030102686557) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-356734813263976567810366888789544947447240686150380102552022692473812560462616866576030102686557 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821284804389758452018652256208908929279699519048860176121954950934133156744158761159112313162522089 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082E0AtanDown ^ 2)) * q11EdgeS004G009082E0AtanH2)) = N3.frac (821284804389758452018652256208908929279699519048860176121954950934133156744158761159112313162522089) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821284804389758452018652256208908929279699519048860176121954950934133156744158761159112313162522089 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821284804389758452018652256208908929279699519048860176121954950934133156744158761159112313162522089 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082E0AtanDown ^ 2)) * q11EdgeS004G009082E0AtanH2)) = q11EdgeS004G009082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082E0AtanDown ^ 2) 1 4 q11EdgeS004G009082E0AtanH2 q11EdgeS004G009082E0AtanH1 q11EdgeS004G009082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1207b031034febb7 : q11EdgeS004G009082E0AtanH0 = N3.frac (993447248223441911549803957909150076082192428672124774336304425475666870129854412566018431065688593717167383232529102626877) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G009082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082E0AtanH0_exact : hsum (-q11EdgeS004G009082E0AtanDown ^ 2) 0 6 = q11EdgeS004G009082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G009082E0AtanDown = N3.frac (51246538929) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51246538929 : Int) * (51246538929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2626207752201512467041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanDown) = N3.frac (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082E0AtanDown ^ 2) = (q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanDown) := pow_two q11EdgeS004G009082E0AtanDown
  have hBridge8 : (q11EdgeS004G009082E0AtanDown ^ 2) = N3.frac (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082E0AtanDown ^ 2)) = N3.frac (-2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082E0AtanH0 = N3.frac (993447248223441911549803957909150076082192428672124774336304425475666870129854412566018431065688593717167383232529102626877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1207b031034febb7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082E0AtanH1 = N3.frac (821284804389758452018652256208908929279699519048860176121954950934133156744158761159112313162522089) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_77a2ce5ac8859d6a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2626207752201512467041 : Int) * (821284804389758452018652256208908929279699519048860176121954950934133156744158761159112313162522089 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-718954840017895467724923312009495534744301567126278103499426792482464346629447366395029947164471385655337976978682322883 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082E0AtanDown ^ 2)) * q11EdgeS004G009082E0AtanH1) = N3.frac (-718954840017895467724923312009495534744301567126278103499426792482464346629447366395029947164471385655337976978682322883) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-718954840017895467724923312009495534744301567126278103499426792482464346629447366395029947164471385655337976978682322883 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993447248223441911549803957909150076082192428672124774336304425475666870129854412566018431065688593717167383232529102626877 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082E0AtanDown ^ 2)) * q11EdgeS004G009082E0AtanH1)) = N3.frac (993447248223441911549803957909150076082192428672124774336304425475666870129854412566018431065688593717167383232529102626877) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993447248223441911549803957909150076082192428672124774336304425475666870129854412566018431065688593717167383232529102626877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993447248223441911549803957909150076082192428672124774336304425475666870129854412566018431065688593717167383232529102626877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082E0AtanDown ^ 2)) * q11EdgeS004G009082E0AtanH1)) = q11EdgeS004G009082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082E0AtanDown ^ 2) 0 5 q11EdgeS004G009082E0AtanH1 q11EdgeS004G009082E0AtanH0 q11EdgeS004G009082E0AtanH1_exact hBridge33
theorem q11EdgeS004G009082E0AtanP0_exact : (q11EdgeS004G009082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G009082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G009082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f188a3d6e0597f65 : q11EdgeS004G009082E0AtanP1 = N3.frac (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G009082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082E0AtanP1_exact : (q11EdgeS004G009082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G009082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G009082E0AtanP1 = N3.frac (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f188a3d6e0597f65
  have hBridge2 : q11EdgeS004G009082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082E0AtanDown = N3.frac (51246538929) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51246538929 : Int) * (51246538929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2626207752201512467041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanDown) = N3.frac (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082E0AtanDown ^ 2) = (q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanDown) := pow_two q11EdgeS004G009082E0AtanDown
  have hBridge10 : (q11EdgeS004G009082E0AtanDown ^ 2) = N3.frac (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2626207752201512467041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2626207752201512467041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082E0AtanP0 * (q11EdgeS004G009082E0AtanDown ^ 2)) = N3.frac (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2626207752201512467041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2626207752201512467041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082E0AtanP0 * (q11EdgeS004G009082E0AtanDown ^ 2)) = q11EdgeS004G009082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082E0AtanDown ^ 2) 0 q11EdgeS004G009082E0AtanP0 q11EdgeS004G009082E0AtanP1 q11EdgeS004G009082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c28e2e17d0fb82d2 : q11EdgeS004G009082E0AtanP2 = N3.frac (6896967157723320710176044678036950111295681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G009082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082E0AtanP2_exact : (q11EdgeS004G009082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G009082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G009082E0AtanP2 = N3.frac (6896967157723320710176044678036950111295681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c28e2e17d0fb82d2
  have hBridge2 : q11EdgeS004G009082E0AtanP1 = N3.frac (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f188a3d6e0597f65
  have hBridge3 : q11EdgeS004G009082E0AtanDown = N3.frac (51246538929) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51246538929 : Int) * (51246538929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2626207752201512467041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanDown) = N3.frac (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082E0AtanDown ^ 2) = (q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanDown) := pow_two q11EdgeS004G009082E0AtanDown
  have hBridge10 : (q11EdgeS004G009082E0AtanDown ^ 2) = N3.frac (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2626207752201512467041 : Int) * (2626207752201512467041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (6896967157723320710176044678036950111295681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082E0AtanP1 * (q11EdgeS004G009082E0AtanDown ^ 2)) = N3.frac (6896967157723320710176044678036950111295681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6896967157723320710176044678036950111295681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (6896967157723320710176044678036950111295681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082E0AtanP1 * (q11EdgeS004G009082E0AtanDown ^ 2)) = q11EdgeS004G009082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082E0AtanDown ^ 2) 1 q11EdgeS004G009082E0AtanP1 q11EdgeS004G009082E0AtanP2 q11EdgeS004G009082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d6db8f36a26aa7bd : q11EdgeS004G009082E0AtanP3 = N3.frac (18112868616292216387300053931365405441212644572201744199318149921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G009082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082E0AtanP3_exact : (q11EdgeS004G009082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G009082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G009082E0AtanP3 = N3.frac (18112868616292216387300053931365405441212644572201744199318149921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d6db8f36a26aa7bd
  have hBridge2 : q11EdgeS004G009082E0AtanP2 = N3.frac (6896967157723320710176044678036950111295681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c28e2e17d0fb82d2
  have hBridge3 : q11EdgeS004G009082E0AtanDown = N3.frac (51246538929) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51246538929 : Int) * (51246538929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2626207752201512467041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanDown) = N3.frac (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082E0AtanDown ^ 2) = (q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanDown) := pow_two q11EdgeS004G009082E0AtanDown
  have hBridge10 : (q11EdgeS004G009082E0AtanDown ^ 2) = N3.frac (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6896967157723320710176044678036950111295681 : Int) * (2626207752201512467041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (18112868616292216387300053931365405441212644572201744199318149921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082E0AtanP2 * (q11EdgeS004G009082E0AtanDown ^ 2)) = N3.frac (18112868616292216387300053931365405441212644572201744199318149921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18112868616292216387300053931365405441212644572201744199318149921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (18112868616292216387300053931365405441212644572201744199318149921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082E0AtanP2 * (q11EdgeS004G009082E0AtanDown ^ 2)) = q11EdgeS004G009082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082E0AtanDown ^ 2) 2 q11EdgeS004G009082E0AtanP2 q11EdgeS004G009082E0AtanP3 q11EdgeS004G009082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d70a3f9e61625cca : q11EdgeS004G009082E0AtanP4 = N3.frac (47568155974714101013647384514940545923157421196036909426598609959596199212628609253761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G009082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082E0AtanP4_exact : (q11EdgeS004G009082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G009082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G009082E0AtanP4 = N3.frac (47568155974714101013647384514940545923157421196036909426598609959596199212628609253761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d70a3f9e61625cca
  have hBridge2 : q11EdgeS004G009082E0AtanP3 = N3.frac (18112868616292216387300053931365405441212644572201744199318149921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d6db8f36a26aa7bd
  have hBridge3 : q11EdgeS004G009082E0AtanDown = N3.frac (51246538929) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51246538929 : Int) * (51246538929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2626207752201512467041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanDown) = N3.frac (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082E0AtanDown ^ 2) = (q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanDown) := pow_two q11EdgeS004G009082E0AtanDown
  have hBridge10 : (q11EdgeS004G009082E0AtanDown ^ 2) = N3.frac (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18112868616292216387300053931365405441212644572201744199318149921 : Int) * (2626207752201512467041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (47568155974714101013647384514940545923157421196036909426598609959596199212628609253761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082E0AtanP3 * (q11EdgeS004G009082E0AtanDown ^ 2)) = N3.frac (47568155974714101013647384514940545923157421196036909426598609959596199212628609253761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47568155974714101013647384514940545923157421196036909426598609959596199212628609253761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (47568155974714101013647384514940545923157421196036909426598609959596199212628609253761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082E0AtanP3 * (q11EdgeS004G009082E0AtanDown ^ 2)) = q11EdgeS004G009082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082E0AtanDown ^ 2) 3 q11EdgeS004G009082E0AtanP3 q11EdgeS004G009082E0AtanP4 q11EdgeS004G009082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1c3e9644f7eca5d1 : q11EdgeS004G009082E0AtanP5 = N3.frac (124923859978724864528807541517572184785770826393776049971676086978962899760161093354709766128494181117791201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G009082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082E0AtanP5_exact : (q11EdgeS004G009082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G009082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G009082E0AtanP5 = N3.frac (124923859978724864528807541517572184785770826393776049971676086978962899760161093354709766128494181117791201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1c3e9644f7eca5d1
  have hBridge2 : q11EdgeS004G009082E0AtanP4 = N3.frac (47568155974714101013647384514940545923157421196036909426598609959596199212628609253761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d70a3f9e61625cca
  have hBridge3 : q11EdgeS004G009082E0AtanDown = N3.frac (51246538929) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51246538929 : Int) * (51246538929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2626207752201512467041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanDown) = N3.frac (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082E0AtanDown ^ 2) = (q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanDown) := pow_two q11EdgeS004G009082E0AtanDown
  have hBridge10 : (q11EdgeS004G009082E0AtanDown ^ 2) = N3.frac (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47568155974714101013647384514940545923157421196036909426598609959596199212628609253761 : Int) * (2626207752201512467041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (124923859978724864528807541517572184785770826393776049971676086978962899760161093354709766128494181117791201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082E0AtanP4 * (q11EdgeS004G009082E0AtanDown ^ 2)) = N3.frac (124923859978724864528807541517572184785770826393776049971676086978962899760161093354709766128494181117791201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (124923859978724864528807541517572184785770826393776049971676086978962899760161093354709766128494181117791201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (124923859978724864528807541517572184785770826393776049971676086978962899760161093354709766128494181117791201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082E0AtanP4 * (q11EdgeS004G009082E0AtanDown ^ 2)) = q11EdgeS004G009082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082E0AtanDown ^ 2) 4 q11EdgeS004G009082E0AtanP4 q11EdgeS004G009082E0AtanP5 q11EdgeS004G009082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c547adb854d06afa : q11EdgeS004G009082E0AtanP6 = N3.frac (328076009511063509517301486074078435609059807579761872287010249214631174731410114735215722646249922407524279027049335930232306241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G009082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082E0AtanP6_exact : (q11EdgeS004G009082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G009082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G009082E0AtanP6 = N3.frac (328076009511063509517301486074078435609059807579761872287010249214631174731410114735215722646249922407524279027049335930232306241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c547adb854d06afa
  have hBridge2 : q11EdgeS004G009082E0AtanP5 = N3.frac (124923859978724864528807541517572184785770826393776049971676086978962899760161093354709766128494181117791201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1c3e9644f7eca5d1
  have hBridge3 : q11EdgeS004G009082E0AtanDown = N3.frac (51246538929) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51246538929 : Int) * (51246538929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2626207752201512467041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanDown) = N3.frac (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082E0AtanDown ^ 2) = (q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanDown) := pow_two q11EdgeS004G009082E0AtanDown
  have hBridge10 : (q11EdgeS004G009082E0AtanDown ^ 2) = N3.frac (2626207752201512467041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (124923859978724864528807541517572184785770826393776049971676086978962899760161093354709766128494181117791201 : Int) * (2626207752201512467041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (328076009511063509517301486074078435609059807579761872287010249214631174731410114735215722646249922407524279027049335930232306241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082E0AtanP5 * (q11EdgeS004G009082E0AtanDown ^ 2)) = N3.frac (328076009511063509517301486074078435609059807579761872287010249214631174731410114735215722646249922407524279027049335930232306241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (328076009511063509517301486074078435609059807579761872287010249214631174731410114735215722646249922407524279027049335930232306241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (328076009511063509517301486074078435609059807579761872287010249214631174731410114735215722646249922407524279027049335930232306241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082E0AtanP5 * (q11EdgeS004G009082E0AtanDown ^ 2)) = q11EdgeS004G009082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082E0AtanDown ^ 2) 5 q11EdgeS004G009082E0AtanP5 q11EdgeS004G009082E0AtanP6 q11EdgeS004G009082E0AtanP5_exact hBridge19
def q11EdgeS004G009082E0AtanSeries : QI := ⟨((800114896306819338324974268971607849744433210908914393537617221850661699041298819304651365778638695114390698916860309551529480079583412265592091275567627005839 : Rat) / (5005 * 2 ^ 520)), ((800114896322443702765131004761034349315257514215291311985764908214359146367995492855127185340002191319017050741528672622517343334878498453098127684024849371249 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G009082E0AtanShifted : QI := ⟨((477661285612908572987920483288658794351980239554783700273109545806403073618608270033307646341193016409420908389833467302354481491499844262127983459638030057612850843049583711 : Rat) / (477313995361328125 * 2 ^ 520)), ((477661285614398628498872006886221603456356910087561418960222469432436350262429601359191460503854451035571016996761238214396072305499921307757659511578547880612035738717330337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G009082E0AtanPositive : QI := ⟨((2095824600881212141498124507321044891758024513682652643027308900197854444646981693375098089240577476907393074780777994497851618301136978181920537374934223690886288675965559903 : Rat) / (477313995361328125 * 2 ^ 520)), ((2095824600882702197017267690914867795892109191431741428592843970544110490926484961349642478228741609607138566793751340563163303042166274305250779611380819710001428211925719969 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G009082E0AtanValue : QI := ⟨((351635614683 : Rat) / 274877906944), ((703271229367 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e45ea38a9c15a3be : q11EdgeS004G009082E0AtanSeries.lo = N3.frac (800114896306819338324974268971607849744433210908914393537617221850661699041298819304651365778638695114390698916860309551529480079583412265592091275567627005839) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9795ed764d638c92 : q11EdgeS004G009082E0AtanSeries.hi = N3.frac (800114896322443702765131004761034349315257514215291311985764908214359146367995492855127185340002191319017050741528672622517343334878498453098127684024849371249) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082E0AtanSeries_exact : atser q11EdgeS004G009082E0AtanRatio = q11EdgeS004G009082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G009082E0AtanRatio q11EdgeS004G009082E0AtanDown q11EdgeS004G009082E0AtanUp q11EdgeS004G009082E0AtanH0 q11EdgeS004G009082E0AtanP6 q11EdgeS004G009082E0AtanSeries
    q11EdgeS004G009082E0AtanDown_exact q11EdgeS004G009082E0AtanUp_exact q11EdgeS004G009082E0AtanH0_exact q11EdgeS004G009082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082E0AtanDown = N3.frac (51246538929) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G009082E0AtanUp = N3.frac (25623269465) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G009082E0AtanH0 = N3.frac (993447248223441911549803957909150076082192428672124774336304425475666870129854412566018431065688593717167383232529102626877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1207b031034febb7
  have hBridge7 : q11EdgeS004G009082E0AtanP6 = N3.frac (328076009511063509517301486074078435609059807579761872287010249214631174731410114735215722646249922407524279027049335930232306241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c547adb854d06afa
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (51246538929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51246538929 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G009082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (51246538929 : Int) * (993447248223441911549803957909150076082192428672124774336304425475666870129854412566018431065688593717167383232529102626877 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (50910733079990542010607203251309536819249386099615098025170764878133741602345171438666890310139313474118083120434864516893688342194733 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanH0) = N3.frac (50910733079990542010607203251309536819249386099615098025170764878133741602345171438666890310139313474118083120434864516893688342194733) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (51246538929 : Int) * (328076009511063509517301486074078435609059807579761872287010249214631174731410114735215722646249922407524279027049335930232306241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (16812759993079690396669752605124811928239103254225516060706196997399588172250209563842589057803913544520422367672342037752248309792856155889 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanP6) = N3.frac (16812759993079690396669752605124811928239103254225516060706196997399588172250209563842589057803913544520422367672342037752248309792856155889) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (16812759993079690396669752605124811928239103254225516060706196997399588172250209563842589057803913544520422367672342037752248309792856155889 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (16812759993079690396669752605124811928239103254225516060706196997399588172250209563842589057803913544520422367672342037752248309792856155889 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanP6) / (13 : Rat)) = N3.frac (16812759993079690396669752605124811928239103254225516060706196997399588172250209563842589057803913544520422367672342037752248309792856155889) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((50910733079990542010607203251309536819249386099615098025170764878133741602345171438666890310139313474118083120434864516893688342194733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (16812759993079690396669752605124811928239103254225516060706196997399588172250209563842589057803913544520422367672342037752248309792856155889 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (800114896306819338324974268971607849744433210908914393537617221850661699041298819304651365778638695114390698916860309551529480079583412265592091275567627005839 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanH0) - ((q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanP6) / (13 : Rat))) = N3.frac (800114896306819338324974268971607849744433210908914393537617221850661699041298819304651365778638695114390698916860309551529480079583412265592091275567627005839) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((50910733079990542010607203251309536819249386099615098025170764878133741602345171438666890310139313474118083120434864516893688342194733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (16812759993079690396669752605124811928239103254225516060706196997399588172250209563842589057803913544520422367672342037752248309792856155889 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (800114896306819351270799463642969455180142716855019578281726727604309065785070507302334258411300059273184273425873738832254703187286781334823289816066867040369 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanH0) + ((q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanP6) / (13 : Rat))) = N3.frac (800114896306819351270799463642969455180142716855019578281726727604309065785070507302334258411300059273184273425873738832254703187286781334823289816066867040369) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((25623269465 : Int) * 1099511627776 - (51246538929 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G009082E0AtanUp - q11EdgeS004G009082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((800114896306819351270799463642969455180142716855019578281726727604309065785070507302334258411300059273184273425873738832254703187286781334823289816066867040369 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (800114896322443702765131004761034349315257514215291311985764908214359146367995492855127185340002191319017050741528672622517343334878498453098127684024849371249 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanH0) + ((q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G009082E0AtanUp - q11EdgeS004G009082E0AtanDown)) = N3.frac (800114896322443702765131004761034349315257514215291311985764908214359146367995492855127185340002191319017050741528672622517343334878498453098127684024849371249) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G009082E0AtanSeries.lo = N3.frac (800114896306819338324974268971607849744433210908914393537617221850661699041298819304651365778638695114390698916860309551529480079583412265592091275567627005839) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e45ea38a9c15a3be
  have hBridge52 : q11EdgeS004G009082E0AtanSeries.hi = N3.frac (800114896322443702765131004761034349315257514215291311985764908214359146367995492855127185340002191319017050741528672622517343334878498453098127684024849371249) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9795ed764d638c92
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (800114896306819338324974268971607849744433210908914393537617221850661699041298819304651365778638695114390698916860309551529480079583412265592091275567627005839 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (800114896306819338324974268971607849744433210908914393537617221850661699041298819304651365778638695114390698916860309551529480079583412265592091275567627005839 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanH0) - ((q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanP6) / (13 : Rat))) = q11EdgeS004G009082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (800114896322443702765131004761034349315257514215291311985764908214359146367995492855127185340002191319017050741528672622517343334878498453098127684024849371249 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (800114896322443702765131004761034349315257514215291311985764908214359146367995492855127185340002191319017050741528672622517343334878498453098127684024849371249 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanH0) + ((q11EdgeS004G009082E0AtanDown * q11EdgeS004G009082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G009082E0AtanUp - q11EdgeS004G009082E0AtanDown)) = q11EdgeS004G009082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ffdf008a1c77fe53 : q11EdgeS004G009082E0AtanShifted.lo = N3.frac (477661285612908572987920483288658794351980239554783700273109545806403073618608270033307646341193016409420908389833467302354481491499844262127983459638030057612850843049583711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2e425a5e21fbf938 : q11EdgeS004G009082E0AtanShifted.hi = N3.frac (477661285614398628498872006886221603456356910087561418960222469432436350262429601359191460503854451035571016996761238214396072305499921307757659511578547880612035738717330337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082E0AtanShifted_exact : atanS q11EdgeS004G009082E0AtanReduced = q11EdgeS004G009082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G009082E0AtanReduced q11EdgeS004G009082E0AtanRatio q11EdgeS004G009082E0AtanIndex q11EdgeS004G009082E0AtanSeries q11EdgeS004G009082E0AtanShifted
    q11EdgeS004G009082E0AtanIndex_exact q11EdgeS004G009082E0AtanRatio_exact q11EdgeS004G009082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G009082E0AtanSeries.lo = N3.frac (800114896306819338324974268971607849744433210908914393537617221850661699041298819304651365778638695114390698916860309551529480079583412265592091275567627005839) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e45ea38a9c15a3be
  have hBridge9 : q11EdgeS004G009082E0AtanSeries.hi = N3.frac (800114896322443702765131004761034349315257514215291311985764908214359146367995492855127185340002191319017050741528672622517343334878498453098127684024849371249) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9795ed764d638c92
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (800114896306819338324974268971607849744433210908914393537617221850661699041298819304651365778638695114390698916860309551529480079583412265592091275567627005839 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (477661285612908572987920483288658794351980239554783700273109545806403073618608270033307646341193016409420908389833467302354481491499844262127983459638030057612850843049583711 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G009082E0AtanSeries.lo) = N3.frac (477661285612908572987920483288658794351980239554783700273109545806403073618608270033307646341193016409420908389833467302354481491499844262127983459638030057612850843049583711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (800114896322443702765131004761034349315257514215291311985764908214359146367995492855127185340002191319017050741528672622517343334878498453098127684024849371249 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (477661285614398628498872006886221603456356910087561418960222469432436350262429601359191460503854451035571016996761238214396072305499921307757659511578547880612035738717330337 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G009082E0AtanSeries.hi) = N3.frac (477661285614398628498872006886221603456356910087561418960222469432436350262429601359191460503854451035571016996761238214396072305499921307757659511578547880612035738717330337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G009082E0AtanShifted.lo = N3.frac (477661285612908572987920483288658794351980239554783700273109545806403073618608270033307646341193016409420908389833467302354481491499844262127983459638030057612850843049583711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ffdf008a1c77fe53
  have hBridge21 : q11EdgeS004G009082E0AtanShifted.hi = N3.frac (477661285614398628498872006886221603456356910087561418960222469432436350262429601359191460503854451035571016996761238214396072305499921307757659511578547880612035738717330337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e425a5e21fbf938
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (477661285612908572987920483288658794351980239554783700273109545806403073618608270033307646341193016409420908389833467302354481491499844262127983459638030057612850843049583711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (477661285612908572987920483288658794351980239554783700273109545806403073618608270033307646341193016409420908389833467302354481491499844262127983459638030057612850843049583711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G009082E0AtanSeries.lo) = q11EdgeS004G009082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (477661285614398628498872006886221603456356910087561418960222469432436350262429601359191460503854451035571016996761238214396072305499921307757659511578547880612035738717330337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (477661285614398628498872006886221603456356910087561418960222469432436350262429601359191460503854451035571016996761238214396072305499921307757659511578547880612035738717330337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G009082E0AtanSeries.hi) = q11EdgeS004G009082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G009082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c408fdd8ba4eae8c : q11EdgeS004G009082E0AtanPositive.lo = N3.frac (2095824600881212141498124507321044891758024513682652643027308900197854444646981693375098089240577476907393074780777994497851618301136978181920537374934223690886288675965559903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0719e76d4d8bad7f : q11EdgeS004G009082E0AtanPositive.hi = N3.frac (2095824600882702197017267690914867795892109191431741428592843970544110490926484961349642478228741609607138566793751340563163303042166274305250779611380819710001428211925719969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082E0AtanPositive_exact : atanP q11EdgeS004G009082E0AtanMagnitude = q11EdgeS004G009082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G009082E0AtanMagnitude q11EdgeS004G009082E0AtanReduced q11EdgeS004G009082E0AtanShifted q11EdgeS004G009082E0AtanPositive
    q11EdgeS004G009082E0AtanReduced_exact q11EdgeS004G009082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082E0AtanMagnitude = N3.frac (186847264139541585169) (56073857431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt7 : (1 : Int) * 56073857431250000000 < (186847264139541585169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130773406708291585168 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G009082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G009082E0AtanShifted.lo = N3.frac (477661285612908572987920483288658794351980239554783700273109545806403073618608270033307646341193016409420908389833467302354481491499844262127983459638030057612850843049583711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ffdf008a1c77fe53
  have hBridge24 : q11EdgeS004G009082E0AtanShifted.hi = N3.frac (477661285614398628498872006886221603456356910087561418960222469432436350262429601359191460503854451035571016996761238214396072305499921307757659511578547880612035738717330337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2e425a5e21fbf938
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (477661285614398628498872006886221603456356910087561418960222469432436350262429601359191460503854451035571016996761238214396072305499921307757659511578547880612035738717330337 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2095824600881212141498124507321044891758024513682652643027308900197854444646981693375098089240577476907393074780777994497851618301136978181920537374934223690886288675965559903 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G009082E0AtanShifted.hi) = N3.frac (2095824600881212141498124507321044891758024513682652643027308900197854444646981693375098089240577476907393074780777994497851618301136978181920537374934223690886288675965559903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (477661285612908572987920483288658794351980239554783700273109545806403073618608270033307646341193016409420908389833467302354481491499844262127983459638030057612850843049583711 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2095824600882702197017267690914867795892109191431741428592843970544110490926484961349642478228741609607138566793751340563163303042166274305250779611380819710001428211925719969 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G009082E0AtanShifted.lo) = N3.frac (2095824600882702197017267690914867795892109191431741428592843970544110490926484961349642478228741609607138566793751340563163303042166274305250779611380819710001428211925719969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G009082E0AtanPositive.lo = N3.frac (2095824600881212141498124507321044891758024513682652643027308900197854444646981693375098089240577476907393074780777994497851618301136978181920537374934223690886288675965559903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c408fdd8ba4eae8c
  have hBridge46 : q11EdgeS004G009082E0AtanPositive.hi = N3.frac (2095824600882702197017267690914867795892109191431741428592843970544110490926484961349642478228741609607138566793751340563163303042166274305250779611380819710001428211925719969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0719e76d4d8bad7f
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2095824600881212141498124507321044891758024513682652643027308900197854444646981693375098089240577476907393074780777994497851618301136978181920537374934223690886288675965559903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2095824600881212141498124507321044891758024513682652643027308900197854444646981693375098089240577476907393074780777994497851618301136978181920537374934223690886288675965559903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G009082E0AtanShifted.hi) = q11EdgeS004G009082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2095824600882702197017267690914867795892109191431741428592843970544110490926484961349642478228741609607138566793751340563163303042166274305250779611380819710001428211925719969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2095824600882702197017267690914867795892109191431741428592843970544110490926484961349642478228741609607138566793751340563163303042166274305250779611380819710001428211925719969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G009082E0AtanShifted.lo) = q11EdgeS004G009082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G009082E0AtanValue_exact : atanI q11EdgeS004G009082E0AtanArgument = q11EdgeS004G009082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G009082E0AtanArgument q11EdgeS004G009082E0AtanMagnitude q11EdgeS004G009082E0AtanPositive q11EdgeS004G009082E0AtanValue
    q11EdgeS004G009082E0AtanMagnitude_exact q11EdgeS004G009082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082E0AtanArgument = N3.frac (186847264139541585169) (56073857431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt7 : (0 : Int) * 56073857431250000000 ≤ (186847264139541585169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186847264139541585169 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G009082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082E0AtanPositive.lo = N3.frac (2095824600881212141498124507321044891758024513682652643027308900197854444646981693375098089240577476907393074780777994497851618301136978181920537374934223690886288675965559903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c408fdd8ba4eae8c
  have hBridge10 : q11EdgeS004G009082E0AtanPositive.hi = N3.frac (2095824600882702197017267690914867795892109191431741428592843970544110490926484961349642478228741609607138566793751340563163303042166274305250779611380819710001428211925719969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0719e76d4d8bad7f
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1406542458732 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2095824600881212141498124507321044891758024513682652643027308900197854444646981693375098089240577476907393074780777994497851618301136978181920537374934223690886288675965559903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 639088182283105484046701534440386448567369799964454612014278981513970101188922791859455438769677619231068295046461768463912839631220636943407242520854302230328577462766665728 rfl
  have hInt13 : (2095824600881212141498124507321044891758024513682652643027308900197854444646981693375098089240577476907393074780777994497851618301136978181920537374934223690886288675965559903 : Int) * 1099511627776 < ((1406542458732 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 999243816968913521894899908821826927117059544080099315122108348218144863911616822859621242439437411422950490359382047076200397269995002279783685537628385769671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS004G009082E0AtanPositive.lo) = N3.frac (1406542458732) 1099511627776 := root129_rdn_cert (1406542458732 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1406542458734 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2095824600882702197017267690914867795892109191431741428592843970544110490926484961349642478228741609607138566793751340563163303042166274305250779611380819710001428211925719969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 639089552360821000164139034317216868603958773828378605704545043840481971491214845484053900116997972679380151612833251325861996996366089123999777533940296579257458715938258943 rfl
  have hInt17 : (2095824600882702197017267690914867795892109191431741428592843970544110490926484961349642478228741609607138566793751340563163303042166274305250779611380819710001428211925719969 : Int) * 1099511627776 ≤ (1406542458734 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 999242446891198005777462408944996507080470570216175321431842285891632993609324769235022781092117057974638633793010564214251239904849550099191150524542391420742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS004G009082E0AtanPositive.hi) = N3.frac (1406542458734) 1099511627776 := root129_rup_cert (1406542458734 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G009082E0AtanValue.lo = N3.frac (351635614683) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G009082E0AtanValue.hi = N3.frac (703271229367) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1406542458732 : Int) * 274877906944 = (351635614683 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G009082E0AtanPositive.lo) = q11EdgeS004G009082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1406542458734 : Int) * 549755813888 = (703271229367 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G009082E0AtanPositive.hi) = q11EdgeS004G009082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G009082E0 : EV := ⟨⟨((491579324959 : Rat) / 1099511627776), ((30723707811 : Rat) / 68719476736)⟩, ⟨((1806264857779 : Rat) / 2199023255552), ((28222888403 : Rat) / 34359738368)⟩, ⟨((351635614683 : Rat) / 274877906944), ((703271229367 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G009082E0AtU_exact : edge q11EdgeS004G009082E0U q11EdgeS004G009082Y = q11EdgeS004G009082E0 := by
  refine q11Edge082_exact q11EdgeS004G009082E0U q11EdgeS004G009082Y q11EdgeS004G009082E0LogArgument q11EdgeS004G009082E0AtanArgument q11EdgeS004G009082E0LogValue q11EdgeS004G009082E0AtanValue q11EdgeS004G009082E0
    q11EdgeS004G009082E0LogArgument_exact q11EdgeS004G009082E0AtanArgument_exact q11EdgeS004G009082E0LogValue_exact q11EdgeS004G009082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082E0U = N3.frac (186847264139541585169) (85799672839270405000) := rfl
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
  have hInt18 : (0 : Int) * 85799672839270405000 ≤ (186847264139541585169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186847264139541585169 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G009082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17159934567854081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17159934567854080 rfl
  have hInt22 : (0 : Int) * 17159934567854081 ≤ (11214771486250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11214771486250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G009082E0LogValue.lo = N3.frac (1806264857779) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G009082E0LogValue.hi = N3.frac (28222888403) (17179869184) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1806264857779 : Int) * (2199023255552 : Int) = (1806264857779 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082E0LogValue.lo) = N3.frac (1806264857779) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (28222888403 : Int) * (34359738368 : Int) = (28222888403 : Int) * 2 * 17179869184 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082E0LogValue.hi) = N3.frac (28222888403) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G009082E0AtanValue.lo = N3.frac (351635614683) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G009082E0AtanValue.hi = N3.frac (703271229367) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1806264857779 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-392758397773 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082E0LogValue.lo) - (1 : Rat)) = N3.frac (-392758397773) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (188675475892308917235545538560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (186847264139541585169 : Int) * (-392758397773 : Int) * (188675475892308917235545538560000 : Int) = (-73385832091714872485681059428637 : Int) * 85799672839270405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082E0LogValue.lo) - (1 : Rat))) = N3.frac (-73385832091714872485681059428637) (188675475892308917235545538560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (294805431081732683180539904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11214771486250000 : Int) * (351635614683 : Int) * (294805431081732683180539904 : Int) = (246469566568556264538046875 : Int) * 17159934567854081 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G009082Y * q11EdgeS004G009082E0AtanValue.lo) = N3.frac (246469566568556264538046875) (294805431081732683180539904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (188675475892308917235545538560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (294805431081732683180539904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (188675475892308917235545538560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-73385832091714872485681059428637 : Int) * 294805431081732683180539904 + (246469566568556264538046875 : Int) * 188675475892308917235545538560000) * (188675475892308917235545538560000 : Int) = (84354690512161136818668940571363 : Int) * 188675475892308917235545538560000 * 294805431081732683180539904 := rfl
  have hBridge57 : ((q11EdgeS004G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082E0AtanValue.lo)) = N3.frac (84354690512161136818668940571363) (188675475892308917235545538560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((28222888403 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-6136849965 : Int) * 34359738368 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082E0LogValue.hi) - (1 : Rat)) = N3.frac (-6136849965) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (589610862163465366361079808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (186847264139541585169 : Int) * (-6136849965 : Int) * (589610862163465366361079808000 : Int) = (-229330725279018306412084433817 : Int) * 85799672839270405000 * 34359738368 := rfl
  have hBridge67 : (q11EdgeS004G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082E0LogValue.hi) - (1 : Rat))) = N3.frac (-229330725279018306412084433817) (589610862163465366361079808000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (589610862163465366361079808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11214771486250000 : Int) * (703271229367 : Int) * (589610862163465366361079808 : Int) = (492939133137813452293984375 : Int) * 17159934567854081 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G009082Y * q11EdgeS004G009082E0AtanValue.hi) = N3.frac (492939133137813452293984375) (589610862163465366361079808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (589610862163465366361079808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (589610862163465366361079808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (589610862163465366361079808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-229330725279018306412084433817 : Int) * 589610862163465366361079808 + (492939133137813452293984375 : Int) * 589610862163465366361079808000) * (589610862163465366361079808000 : Int) = (263608407858795145881899941183 : Int) * 589610862163465366361079808000 * 589610862163465366361079808 := rfl
  have hBridge77 : ((q11EdgeS004G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082E0AtanValue.hi)) = N3.frac (263608407858795145881899941183) (589610862163465366361079808000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (188675475892308917235545538560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (491579324959 : Int) * 188675475892308917235545538560000 ≤ (84354690512161136818668940571363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107698952555656747843834701938688 rfl
  have hInt80 : (84354690512161136818668940571363 : Int) * 1099511627776 < ((491579324959 : Int)+1) * 188675475892308917235545538560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80976523336652169391710836621311 rfl
  have hBridge81 : (rdn ((q11EdgeS004G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082E0AtanValue.lo))) = N3.frac (491579324959) 1099511627776 := root129_rdn_cert (491579324959 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (589610862163465366361079808000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((491579324976 : Int)-1) * 589610862163465366361079808000 < (263608407858795145881899941183 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19488704164503256936384299007 rfl
  have hInt84 : (263608407858795145881899941183 : Int) * 1099511627776 ≤ (491579324976 : Int) * 589610862163465366361079808000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 570122157998962109424695508992 rfl
  have hBridge85 : (rup ((q11EdgeS004G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082E0AtanValue.hi))) = N3.frac (491579324976) 1099511627776 := root129_rup_cert (491579324976 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G009082E0.g.lo = N3.frac (491579324959) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (491579324959 : Int) * 1099511627776 = (491579324959 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082E0AtanValue.lo))) = q11EdgeS004G009082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G009082E0.g.hi = N3.frac (30723707811) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (491579324976 : Int) * 68719476736 = (30723707811 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082E0AtanValue.hi))) = q11EdgeS004G009082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G009082E0.l.lo = N3.frac (1806264857779) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1806264857779 : Int) * 2199023255552 = (1806264857779 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082E0LogValue.lo) = q11EdgeS004G009082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G009082E0.l.hi = N3.frac (28222888403) (34359738368) := rfl
  have hInt102 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (28222888403 : Int) * 34359738368 = (28222888403 : Int) * 34359738368 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082E0LogValue.hi) = q11EdgeS004G009082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G009082E0.a.lo = N3.frac (351635614683) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (351635614683 : Int) * 274877906944 = (351635614683 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G009082E0AtanValue.lo = q11EdgeS004G009082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G009082E0.a.hi = N3.frac (703271229367) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (703271229367 : Int) * 549755813888 = (703271229367 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G009082E0AtanValue.hi = q11EdgeS004G009082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G009082E0_exact : edge (q11EdgeS004G009082X) q11EdgeS004G009082Y = q11EdgeS004G009082E0 := by
  rw [q11EdgeS004G009082E0U_exact]
  exact q11EdgeS004G009082E0AtU_exact

end Li2Lean.P0.Q11Data
end
