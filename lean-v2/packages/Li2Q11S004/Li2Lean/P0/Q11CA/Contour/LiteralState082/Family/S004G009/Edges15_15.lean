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
def q11EdgeS004G009082E2U : Rat := ((15247918461000775169 : Rat) / 85799672839270405000)
def q11EdgeS004G009082E2LogArgument : Rat := ((3376776504613479096424973490418886978561 : Rat) / 7361583859325835640989132708864025000000)
def q11EdgeS004G009082E2AtanArgument : Rat := ((15247918461000775169 : Rat) / 56073857431250000000)
theorem q11EdgeS004G009082E2U_exact : q11EdgeS004G009082X - 2 = q11EdgeS004G009082E2U := by
  have hBridge1 : q11EdgeS004G009082X = N3.frac (186847264139541585169) (85799672839270405000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186847264139541585169 : Int) * 1 - (2 : Int) * 85799672839270405000) * (85799672839270405000 : Int) = (15247918461000775169 : Int) * 85799672839270405000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G009082X - (2 : Rat)) = N3.frac (15247918461000775169) (85799672839270405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G009082E2U = N3.frac (15247918461000775169) (85799672839270405000) := rfl
  have hInt9 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15247918461000775169 : Int) * 85799672839270405000 = (15247918461000775169 : Int) * 85799672839270405000 := rfl
  have hBridge12 : (q11EdgeS004G009082X - (2 : Rat)) = q11EdgeS004G009082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G009082E2LogArgument_exact : q11EdgeS004G009082E2U ^ 2 + q11EdgeS004G009082Y ^ 2 = q11EdgeS004G009082E2LogArgument := by
  have hBridge1 : q11EdgeS004G009082E2U = N3.frac (15247918461000775169) (85799672839270405000) := rfl
  have hInt2 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15247918461000775169 : Int) * (15247918461000775169 : Int) * (7361583859325835640989132708864025000000 : Int) = (232499017393328247948410990418886978561 : Int) * 85799672839270405000 * 85799672839270405000 := rfl
  have hBridge6 : (q11EdgeS004G009082E2U * q11EdgeS004G009082E2U) = N3.frac (232499017393328247948410990418886978561) (7361583859325835640989132708864025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082E2U ^ 2) = (q11EdgeS004G009082E2U * q11EdgeS004G009082E2U) := pow_two q11EdgeS004G009082E2U
  have hBridge8 : (q11EdgeS004G009082E2U ^ 2) = N3.frac (232499017393328247948410990418886978561) (7361583859325835640989132708864025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((232499017393328247948410990418886978561 : Int) * 294463354373033425639565308354561 + (125771099488806033939062500000000 : Int) * 7361583859325835640989132708864025000000) * (7361583859325835640989132708864025000000 : Int) = (3376776504613479096424973490418886978561 : Int) * 7361583859325835640989132708864025000000 * 294463354373033425639565308354561 := rfl
  have hBridge21 : ((q11EdgeS004G009082E2U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = N3.frac (3376776504613479096424973490418886978561) (7361583859325835640989132708864025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G009082E2LogArgument = N3.frac (3376776504613479096424973490418886978561) (7361583859325835640989132708864025000000) := rfl
  have hInt23 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3376776504613479096424973490418886978561 : Int) * 7361583859325835640989132708864025000000 = (3376776504613479096424973490418886978561 : Int) * 7361583859325835640989132708864025000000 := rfl
  have hBridge26 : ((q11EdgeS004G009082E2U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = q11EdgeS004G009082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G009082E2AtanArgument_exact : q11EdgeS004G009082E2U / q11EdgeS004G009082Y = q11EdgeS004G009082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G009082E2U = N3.frac (15247918461000775169) (85799672839270405000) := rfl
  have hBridge2 : q11EdgeS004G009082Y = N3.frac (11214771486250000) (17159934567854081) := rfl
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11214771486250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15247918461000775169 : Int) * 17159934567854081 * (56073857431250000000 : Int) = (15247918461000775169 : Int) * 85799672839270405000 * (11214771486250000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G009082E2U / q11EdgeS004G009082Y) = N3.frac (15247918461000775169) (56073857431250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G009082E2AtanArgument = N3.frac (15247918461000775169) (56073857431250000000) := rfl
  have hInt10 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15247918461000775169 : Int) * 56073857431250000000 = (15247918461000775169 : Int) * 56073857431250000000 := rfl
  have hBridge13 : (q11EdgeS004G009082E2U / q11EdgeS004G009082Y) = q11EdgeS004G009082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G009082E2LogK : Int := -1
def q11EdgeS004G009082E2LogDown : Rat := ((1008697340727 : Rat) / 1099511627776)
def q11EdgeS004G009082E2LogUp : Rat := ((126087167591 : Rat) / 137438953472)
def q11EdgeS004G009082E2LogY : Rat := ((-90814287049 : Rat) / 2108208968503)
theorem q11EdgeS004G009082E2LogK_exact : logRed q11EdgeS004G009082E2LogArgument = q11EdgeS004G009082E2LogK := by
  have hBridge1 : q11EdgeS004G009082E2LogArgument = N3.frac (3376776504613479096424973490418886978561) (7361583859325835640989132708864025000000) := rfl
  have hInt2 : (7361583859325835640989132708864025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1012576247849335483357885105455854960959 : Int) * 3376776504613479096424973490418886978561 + (464471199161268656942251467011017454325 : Int) * 7361583859325835640989132708864025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G009082E2LogArgument.num = (3376776504613479096424973490418886978561 : Int) ∧ q11EdgeS004G009082E2LogArgument.den = (7361583859325835640989132708864025000000 : Nat) := N3.canonical hInt2 (-1012576247849335483357885105455854960959) (464471199161268656942251467011017454325) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3376776504613479096424973490418886978561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3376776504613479096424973490418886978561 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3376776504613479096424973490418886978561 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7361583859325835640989132708864025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7361583859325835640989132708864025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7361583859325835640989132708864025000000 = 132 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt12 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3680791929662917820494566354432012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3376776504613479096424973490418886978561 : Int) * 2 * (3680791929662917820494566354432012500000 : Int) = (3376776504613479096424973490418886978561 : Int) * 7361583859325835640989132708864025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G009082E2LogArgument / pow2z (-1 : Int)) = N3.frac (3376776504613479096424973490418886978561) (3680791929662917820494566354432012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3680791929662917820494566354432012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3680791929662917820494566354432012499999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (3376776504613479096424973490418886978561 : Int) * 3 ≤ (4 : Int) * 3680791929662917820494566354432012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4592838204811233992703344946471389064317 rfl
  have hBridge43 : (q11EdgeS004G009082E2LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (3680791929662917820494566354432012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3680791929662917820494566354432012499999 rfl
  have hInt46 : (2 : Int) * 3680791929662917820494566354432012500000 ≤ (3376776504613479096424973490418886978561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2768745654514601648285787762392635935683 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G009082E2LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (131 : Int) - 132 = -1 := rfl
  have he : (Nat.log2 q11EdgeS004G009082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G009082E2LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3376776504613479096424973490418886978561 : Int) - (Nat.log2 7361583859325835640989132708864025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS004G009082E2LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS004G009082E2LogDown_exact : rdn (q11EdgeS004G009082E2LogArgument / pow2z q11EdgeS004G009082E2LogK) = q11EdgeS004G009082E2LogDown := by
  have hInt1 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt2 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS004G009082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G009082E2LogK]
  have hBridge9 : pow2z q11EdgeS004G009082E2LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G009082E2LogArgument = N3.frac (3376776504613479096424973490418886978561) (7361583859325835640989132708864025000000) := rfl
  have hInt11 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3680791929662917820494566354432012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3376776504613479096424973490418886978561 : Int) * 2 * (3680791929662917820494566354432012500000 : Int) = (3376776504613479096424973490418886978561 : Int) * 7361583859325835640989132708864025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS004G009082E2LogArgument / pow2z q11EdgeS004G009082E2LogK) = N3.frac (3376776504613479096424973490418886978561) (3680791929662917820494566354432012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (3680791929662917820494566354432012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1008697340727 : Int) * 3680791929662917820494566354432012500000 ≤ (3376776504613479096424973490418886978561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2929939984364443039500802622952436610336 rfl
  have hInt19 : (3376776504613479096424973490418886978561 : Int) * 1099511627776 < ((1008697340727 : Int)+1) * 3680791929662917820494566354432012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750851945298474780993763731479575889663 rfl
  have hBridge20 : (rdn (q11EdgeS004G009082E2LogArgument / pow2z q11EdgeS004G009082E2LogK)) = N3.frac (1008697340727) 1099511627776 := root129_rdn_cert (1008697340727 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G009082E2LogDown = N3.frac (1008697340727) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1008697340727 : Int) * 1099511627776 = (1008697340727 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS004G009082E2LogArgument / pow2z q11EdgeS004G009082E2LogK)) = q11EdgeS004G009082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS004G009082E2LogUp_exact : rup (q11EdgeS004G009082E2LogArgument / pow2z q11EdgeS004G009082E2LogK) = q11EdgeS004G009082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := rfl
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS004G009082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G009082E2LogK]
  have hBridge16 : pow2z q11EdgeS004G009082E2LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS004G009082E2LogArgument = N3.frac (3376776504613479096424973490418886978561) (7361583859325835640989132708864025000000) := rfl
  have hInt18 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3680791929662917820494566354432012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3376776504613479096424973490418886978561 : Int) * 2 * (3680791929662917820494566354432012500000 : Int) = (3376776504613479096424973490418886978561 : Int) * 7361583859325835640989132708864025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G009082E2LogArgument / pow2z q11EdgeS004G009082E2LogK) = N3.frac (3376776504613479096424973490418886978561) (3680791929662917820494566354432012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (3680791929662917820494566354432012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1008697340728 : Int)-1) * 3680791929662917820494566354432012500000 < (3376776504613479096424973490418886978561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2929939984364443039500802622952436610335 rfl
  have hInt26 : (3376776504613479096424973490418886978561 : Int) * 1099511627776 ≤ (1008697340728 : Int) * 3680791929662917820494566354432012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 750851945298474780993763731479575889664 rfl
  have hBridge27 : (rup (q11EdgeS004G009082E2LogArgument / pow2z q11EdgeS004G009082E2LogK)) = N3.frac (1008697340728) 1099511627776 := root129_rup_cert (1008697340728 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS004G009082E2LogUp = N3.frac (126087167591) (137438953472) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1008697340728 : Int) * 137438953472 = (126087167591 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS004G009082E2LogArgument / pow2z q11EdgeS004G009082E2LogK)) = q11EdgeS004G009082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS004G009082E2LogY_exact : logCoordinate q11EdgeS004G009082E2LogDown = q11EdgeS004G009082E2LogY := by
  have hBridge1 : q11EdgeS004G009082E2LogDown = N3.frac (1008697340727) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1008697340727 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-90814287049 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G009082E2LogDown - (1 : Rat)) = N3.frac (-90814287049) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1008697340727 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2108208968503 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G009082E2LogDown + (1 : Rat)) = N3.frac (2108208968503) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-90814287049 : Int) * 1099511627776 * (2108208968503 : Int) = (-90814287049 : Int) * 1099511627776 * (2108208968503 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G009082E2LogDown - (1 : Rat)) / (q11EdgeS004G009082E2LogDown + (1 : Rat))) = N3.frac (-90814287049) (2108208968503) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G009082E2LogDown = ((q11EdgeS004G009082E2LogDown - (1 : Rat)) / (q11EdgeS004G009082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G009082E2LogDown = N3.frac (-90814287049) (2108208968503) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G009082E2LogY = N3.frac (-90814287049) (2108208968503) := rfl
  have hInt23 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-90814287049 : Int) * 2108208968503 = (-90814287049 : Int) * 2108208968503 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G009082E2LogDown = q11EdgeS004G009082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G009082E2LogH0 : Rat := ((6013241471692844569318018708635007888067092310029863196172159947044036121946696683275944529395682168375314842486497550702650412 : Rat) / 6009520267629087755803918666249942009384043017160072728479023413945396635766108401823640340629214602038595285786112314833429785)
def q11EdgeS004G009082E2LogH1 : Rat := ((451206275143324516972528615042757556357180060965489818266212547331714130256855580217860931653242833827 : Rat) / 1352111452000140917306712264237171274091323952288977702885986657363078952767086968710251078152393073865)
def q11EdgeS004G009082E2LogH2 : Rat := ((60924397844690736134657531514596847294662452795829024477481234228721900831072 : Rat) / 304218190007237301057262294895857128482467026649950706457228890000710289220985)
def q11EdgeS004G009082E2LogH3 : Rat := ((1958470829689961438471430775931224870062928470647375 : Rat) / 13689508656165112018125709487288058367358906017970133)
def q11EdgeS004G009082E2LogH4 : Rat := ((48964220716231279228826708 : Rat) / 440009960432771841360039891)
def q11EdgeS004G009082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082E2LogP1 : Rat := ((8247234732218169128401 : Rat) / 4444545054876483246061009)
def q11EdgeS004G009082E2LogP2 : Rat := ((68016880728305695850445387415651252024816801 : Rat) / 19753980744827001469156867947024615248714150098081)
def q11EdgeS004G009082E2LogP3 : Rat := ((560951181119623373916270704516730198718477854704370999895871065201 : Rat) / 87797457433546118631244529551473918753958737849913623797180054834259823729)
def q11EdgeS004G009082E2LogP4 : Rat := ((4626296064008562766381670333009186267501077694867623943289069170891746813185577611873601 : Rat) / 390219755266995935730652890111737741440497533128132093184988934303918889687470986640765101919882561)
def q11EdgeS004G009082E2LogP5 : Rat := ((38154149580615628972314638583509557461447464400049734880425861328910072604058463364282644602956134598751242001 : Rat) / 1734349283587038313363324290404023667931902746655143644582690739955381424463523348289650891956483290631629231107103121164049)
def q11EdgeS004G009082E2LogP6 : Rat := ((314666227599500506761383045215835592809296884796440935501250357542716464606660645339798458161745117862926313452229977062374393170401 : Rat) / 7708393531795342604049417859778676326869625129018173035491005421151081444565407286490117849462673050555069311663842989265019690618856220342151465441)
theorem q11EdgeS004G009082E2LogH6_exact : hsum (q11EdgeS004G009082E2LogY ^ 2) 6 0 = q11EdgeS004G009082E2LogH6 := by
  have hBridge1 : q11EdgeS004G009082E2LogY = N3.frac (-90814287049) (2108208968503) := rfl
  have hInt2 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90814287049 : Int) * (-90814287049 : Int) * (4444545054876483246061009 : Int) = (8247234732218169128401 : Int) * 2108208968503 * 2108208968503 := rfl
  have hBridge6 : (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogY) = N3.frac (8247234732218169128401) (4444545054876483246061009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082E2LogY ^ 2) = (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogY) := pow_two q11EdgeS004G009082E2LogY
  have hBridge8 : (q11EdgeS004G009082E2LogY ^ 2) = N3.frac (8247234732218169128401) (4444545054876483246061009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G009082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G009082E2LogH5_exact : hsum (q11EdgeS004G009082E2LogY ^ 2) 5 1 = q11EdgeS004G009082E2LogH5 := by
  have hBridge1 : q11EdgeS004G009082E2LogY = N3.frac (-90814287049) (2108208968503) := rfl
  have hInt2 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90814287049 : Int) * (-90814287049 : Int) * (4444545054876483246061009 : Int) = (8247234732218169128401 : Int) * 2108208968503 * 2108208968503 := rfl
  have hBridge6 : (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogY) = N3.frac (8247234732218169128401) (4444545054876483246061009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082E2LogY ^ 2) = (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogY) := pow_two q11EdgeS004G009082E2LogY
  have hBridge8 : (q11EdgeS004G009082E2LogY ^ 2) = N3.frac (8247234732218169128401) (4444545054876483246061009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8247234732218169128401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4444545054876483246061009 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G009082E2LogY ^ 2) * q11EdgeS004G009082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082E2LogY ^ 2) * q11EdgeS004G009082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082E2LogY ^ 2) * q11EdgeS004G009082E2LogH6)) = q11EdgeS004G009082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082E2LogY ^ 2) 5 0 q11EdgeS004G009082E2LogH6 q11EdgeS004G009082E2LogH5 q11EdgeS004G009082E2LogH6_exact hBridge32
theorem q11EdgeS004G009082E2LogH4_exact : hsum (q11EdgeS004G009082E2LogY ^ 2) 4 2 = q11EdgeS004G009082E2LogH4 := by
  have hBridge1 : q11EdgeS004G009082E2LogY = N3.frac (-90814287049) (2108208968503) := rfl
  have hInt2 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90814287049 : Int) * (-90814287049 : Int) * (4444545054876483246061009 : Int) = (8247234732218169128401 : Int) * 2108208968503 * 2108208968503 := rfl
  have hBridge6 : (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogY) = N3.frac (8247234732218169128401) (4444545054876483246061009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082E2LogY ^ 2) = (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogY) := pow_two q11EdgeS004G009082E2LogY
  have hBridge8 : (q11EdgeS004G009082E2LogY ^ 2) = N3.frac (8247234732218169128401) (4444545054876483246061009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082E2LogH4 = N3.frac (48964220716231279228826708) (440009960432771841360039891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48889995603641315706671099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8247234732218169128401 : Int) * (1 : Int) * (48889995603641315706671099 : Int) = (8247234732218169128401 : Int) * 4444545054876483246061009 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G009082E2LogY ^ 2) * q11EdgeS004G009082E2LogH5) = N3.frac (8247234732218169128401) (48889995603641315706671099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48889995603641315706671099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (440009960432771841360039891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48889995603641315706671099 + (8247234732218169128401 : Int) * 9) * (440009960432771841360039891 : Int) = (48964220716231279228826708 : Int) * 9 * 48889995603641315706671099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082E2LogY ^ 2) * q11EdgeS004G009082E2LogH5)) = N3.frac (48964220716231279228826708) (440009960432771841360039891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (440009960432771841360039891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (440009960432771841360039891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48964220716231279228826708 : Int) * 440009960432771841360039891 = (48964220716231279228826708 : Int) * 440009960432771841360039891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082E2LogY ^ 2) * q11EdgeS004G009082E2LogH5)) = q11EdgeS004G009082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082E2LogY ^ 2) 4 1 q11EdgeS004G009082E2LogH5 q11EdgeS004G009082E2LogH4 q11EdgeS004G009082E2LogH5_exact hBridge32
theorem q11EdgeS004G009082E2LogH3_exact : hsum (q11EdgeS004G009082E2LogY ^ 2) 3 3 = q11EdgeS004G009082E2LogH3 := by
  have hBridge1 : q11EdgeS004G009082E2LogY = N3.frac (-90814287049) (2108208968503) := rfl
  have hInt2 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90814287049 : Int) * (-90814287049 : Int) * (4444545054876483246061009 : Int) = (8247234732218169128401 : Int) * 2108208968503 * 2108208968503 := rfl
  have hBridge6 : (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogY) = N3.frac (8247234732218169128401) (4444545054876483246061009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082E2LogY ^ 2) = (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogY) := pow_two q11EdgeS004G009082E2LogY
  have hBridge8 : (q11EdgeS004G009082E2LogY ^ 2) = N3.frac (8247234732218169128401) (4444545054876483246061009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082E2LogH3 = N3.frac (1958470829689961438471430775931224870062928470647375) (13689508656165112018125709487288058367358906017970133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082E2LogH4 = N3.frac (48964220716231279228826708) (440009960432771841360039891) := rfl
  have hInt19 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (440009960432771841360039891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1955644093737873145446529926755436909622700859710019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8247234732218169128401 : Int) * (48964220716231279228826708 : Int) * (1955644093737873145446529926755436909622700859710019 : Int) = (403819421726899003557264167969708634318230133908 : Int) * 4444545054876483246061009 * 440009960432771841360039891 := rfl
  have hBridge23 : ((q11EdgeS004G009082E2LogY ^ 2) * q11EdgeS004G009082E2LogH4) = N3.frac (403819421726899003557264167969708634318230133908) (1955644093737873145446529926755436909622700859710019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1955644093737873145446529926755436909622700859710019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13689508656165112018125709487288058367358906017970133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1955644093737873145446529926755436909622700859710019 + (403819421726899003557264167969708634318230133908 : Int) * 7) * (13689508656165112018125709487288058367358906017970133 : Int) = (1958470829689961438471430775931224870062928470647375 : Int) * 7 * 1955644093737873145446529926755436909622700859710019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082E2LogY ^ 2) * q11EdgeS004G009082E2LogH4)) = N3.frac (1958470829689961438471430775931224870062928470647375) (13689508656165112018125709487288058367358906017970133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13689508656165112018125709487288058367358906017970133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13689508656165112018125709487288058367358906017970133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1958470829689961438471430775931224870062928470647375 : Int) * 13689508656165112018125709487288058367358906017970133 = (1958470829689961438471430775931224870062928470647375 : Int) * 13689508656165112018125709487288058367358906017970133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082E2LogY ^ 2) * q11EdgeS004G009082E2LogH4)) = q11EdgeS004G009082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082E2LogY ^ 2) 3 2 q11EdgeS004G009082E2LogH4 q11EdgeS004G009082E2LogH3 q11EdgeS004G009082E2LogH4_exact hBridge32
theorem q11EdgeS004G009082E2LogH2_exact : hsum (q11EdgeS004G009082E2LogY ^ 2) 2 4 = q11EdgeS004G009082E2LogH2 := by
  have hBridge1 : q11EdgeS004G009082E2LogY = N3.frac (-90814287049) (2108208968503) := rfl
  have hInt2 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90814287049 : Int) * (-90814287049 : Int) * (4444545054876483246061009 : Int) = (8247234732218169128401 : Int) * 2108208968503 * 2108208968503 := rfl
  have hBridge6 : (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogY) = N3.frac (8247234732218169128401) (4444545054876483246061009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082E2LogY ^ 2) = (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogY) := pow_two q11EdgeS004G009082E2LogY
  have hBridge8 : (q11EdgeS004G009082E2LogY ^ 2) = N3.frac (8247234732218169128401) (4444545054876483246061009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082E2LogH2 = N3.frac (60924397844690736134657531514596847294662452795829024477481234228721900831072) (304218190007237301057262294895857128482467026649950706457228890000710289220985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082E2LogH3 = N3.frac (1958470829689961438471430775931224870062928470647375) (13689508656165112018125709487288058367358906017970133) := rfl
  have hInt19 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13689508656165112018125709487288058367358906017970133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60843638001447460211452458979171425696493405329990141291445778000142057844197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8247234732218169128401 : Int) * (1958470829689961438471430775931224870062928470647375 : Int) * (60843638001447460211452458979171425696493405329990141291445778000142057844197 : Int) = (16151968648655184641014507085084319633809493167776637207091245715968597375 : Int) * 4444545054876483246061009 * 13689508656165112018125709487288058367358906017970133 := rfl
  have hBridge23 : ((q11EdgeS004G009082E2LogY ^ 2) * q11EdgeS004G009082E2LogH3) = N3.frac (16151968648655184641014507085084319633809493167776637207091245715968597375) (60843638001447460211452458979171425696493405329990141291445778000142057844197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60843638001447460211452458979171425696493405329990141291445778000142057844197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (304218190007237301057262294895857128482467026649950706457228890000710289220985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60843638001447460211452458979171425696493405329990141291445778000142057844197 + (16151968648655184641014507085084319633809493167776637207091245715968597375 : Int) * 5) * (304218190007237301057262294895857128482467026649950706457228890000710289220985 : Int) = (60924397844690736134657531514596847294662452795829024477481234228721900831072 : Int) * 5 * 60843638001447460211452458979171425696493405329990141291445778000142057844197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082E2LogY ^ 2) * q11EdgeS004G009082E2LogH3)) = N3.frac (60924397844690736134657531514596847294662452795829024477481234228721900831072) (304218190007237301057262294895857128482467026649950706457228890000710289220985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (304218190007237301057262294895857128482467026649950706457228890000710289220985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (304218190007237301057262294895857128482467026649950706457228890000710289220985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60924397844690736134657531514596847294662452795829024477481234228721900831072 : Int) * 304218190007237301057262294895857128482467026649950706457228890000710289220985 = (60924397844690736134657531514596847294662452795829024477481234228721900831072 : Int) * 304218190007237301057262294895857128482467026649950706457228890000710289220985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082E2LogY ^ 2) * q11EdgeS004G009082E2LogH3)) = q11EdgeS004G009082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082E2LogY ^ 2) 2 3 q11EdgeS004G009082E2LogH3 q11EdgeS004G009082E2LogH2 q11EdgeS004G009082E2LogH3_exact hBridge32
theorem q11EdgeS004G009082E2LogH1_exact : hsum (q11EdgeS004G009082E2LogY ^ 2) 1 5 = q11EdgeS004G009082E2LogH1 := by
  have hBridge1 : q11EdgeS004G009082E2LogY = N3.frac (-90814287049) (2108208968503) := rfl
  have hInt2 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90814287049 : Int) * (-90814287049 : Int) * (4444545054876483246061009 : Int) = (8247234732218169128401 : Int) * 2108208968503 * 2108208968503 := rfl
  have hBridge6 : (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogY) = N3.frac (8247234732218169128401) (4444545054876483246061009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082E2LogY ^ 2) = (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogY) := pow_two q11EdgeS004G009082E2LogY
  have hBridge8 : (q11EdgeS004G009082E2LogY ^ 2) = N3.frac (8247234732218169128401) (4444545054876483246061009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082E2LogH1 = N3.frac (451206275143324516972528615042757556357180060965489818266212547331714130256855580217860931653242833827) (1352111452000140917306712264237171274091323952288977702885986657363078952767086968710251078152393073865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082E2LogH2 = N3.frac (60924397844690736134657531514596847294662452795829024477481234228721900831072) (304218190007237301057262294895857128482467026649950706457228890000710289220985) := rfl
  have hInt19 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (304218190007237301057262294895857128482467026649950706457228890000710289220985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1352111452000140917306712264237171274091323952288977702885986657363078952767086968710251078152393073865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8247234732218169128401 : Int) * (60924397844690736134657531514596847294662452795829024477481234228721900831072 : Int) * (1352111452000140917306712264237171274091323952288977702885986657363078952767086968710251078152393073865 : Int) = (502457809944211203624526963700464993405410202497250637550328210687812667826590647777238935778475872 : Int) * 4444545054876483246061009 * 304218190007237301057262294895857128482467026649950706457228890000710289220985 := rfl
  have hBridge23 : ((q11EdgeS004G009082E2LogY ^ 2) * q11EdgeS004G009082E2LogH2) = N3.frac (502457809944211203624526963700464993405410202497250637550328210687812667826590647777238935778475872) (1352111452000140917306712264237171274091323952288977702885986657363078952767086968710251078152393073865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1352111452000140917306712264237171274091323952288977702885986657363078952767086968710251078152393073865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1352111452000140917306712264237171274091323952288977702885986657363078952767086968710251078152393073865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1352111452000140917306712264237171274091323952288977702885986657363078952767086968710251078152393073865 + (502457809944211203624526963700464993405410202497250637550328210687812667826590647777238935778475872 : Int) * 3) * (1352111452000140917306712264237171274091323952288977702885986657363078952767086968710251078152393073865 : Int) = (451206275143324516972528615042757556357180060965489818266212547331714130256855580217860931653242833827 : Int) * 3 * 1352111452000140917306712264237171274091323952288977702885986657363078952767086968710251078152393073865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082E2LogY ^ 2) * q11EdgeS004G009082E2LogH2)) = N3.frac (451206275143324516972528615042757556357180060965489818266212547331714130256855580217860931653242833827) (1352111452000140917306712264237171274091323952288977702885986657363078952767086968710251078152393073865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1352111452000140917306712264237171274091323952288977702885986657363078952767086968710251078152393073865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1352111452000140917306712264237171274091323952288977702885986657363078952767086968710251078152393073865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (451206275143324516972528615042757556357180060965489818266212547331714130256855580217860931653242833827 : Int) * 1352111452000140917306712264237171274091323952288977702885986657363078952767086968710251078152393073865 = (451206275143324516972528615042757556357180060965489818266212547331714130256855580217860931653242833827 : Int) * 1352111452000140917306712264237171274091323952288977702885986657363078952767086968710251078152393073865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082E2LogY ^ 2) * q11EdgeS004G009082E2LogH2)) = q11EdgeS004G009082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082E2LogY ^ 2) 1 4 q11EdgeS004G009082E2LogH2 q11EdgeS004G009082E2LogH1 q11EdgeS004G009082E2LogH2_exact hBridge32
theorem q11EdgeS004G009082E2LogH0_exact : hsum (q11EdgeS004G009082E2LogY ^ 2) 0 6 = q11EdgeS004G009082E2LogH0 := by
  have hBridge1 : q11EdgeS004G009082E2LogY = N3.frac (-90814287049) (2108208968503) := rfl
  have hInt2 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90814287049 : Int) * (-90814287049 : Int) * (4444545054876483246061009 : Int) = (8247234732218169128401 : Int) * 2108208968503 * 2108208968503 := rfl
  have hBridge6 : (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogY) = N3.frac (8247234732218169128401) (4444545054876483246061009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082E2LogY ^ 2) = (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogY) := pow_two q11EdgeS004G009082E2LogY
  have hBridge8 : (q11EdgeS004G009082E2LogY ^ 2) = N3.frac (8247234732218169128401) (4444545054876483246061009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082E2LogH0 = N3.frac (6013241471692844569318018708635007888067092310029863196172159947044036121946696683275944529395682168375314842486497550702650412) (6009520267629087755803918666249942009384043017160072728479023413945396635766108401823640340629214602038595285786112314833429785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082E2LogH1 = N3.frac (451206275143324516972528615042757556357180060965489818266212547331714130256855580217860931653242833827) (1352111452000140917306712264237171274091323952288977702885986657363078952767086968710251078152393073865) := rfl
  have hInt19 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1352111452000140917306712264237171274091323952288977702885986657363078952767086968710251078152393073865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6009520267629087755803918666249942009384043017160072728479023413945396635766108401823640340629214602038595285786112314833429785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8247234732218169128401 : Int) * (451206275143324516972528615042757556357180060965489818266212547331714130256855580217860931653242833827 : Int) * (6009520267629087755803918666249942009384043017160072728479023413945396635766108401823640340629214602038595285786112314833429785 : Int) = (3721204063756813514100042385065878683049292869790467693136533098639486180588281452304188766467566336719556700385235869220627 : Int) * 4444545054876483246061009 * 1352111452000140917306712264237171274091323952288977702885986657363078952767086968710251078152393073865 := rfl
  have hBridge23 : ((q11EdgeS004G009082E2LogY ^ 2) * q11EdgeS004G009082E2LogH1) = N3.frac (3721204063756813514100042385065878683049292869790467693136533098639486180588281452304188766467566336719556700385235869220627) (6009520267629087755803918666249942009384043017160072728479023413945396635766108401823640340629214602038595285786112314833429785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6009520267629087755803918666249942009384043017160072728479023413945396635766108401823640340629214602038595285786112314833429785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6009520267629087755803918666249942009384043017160072728479023413945396635766108401823640340629214602038595285786112314833429785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6009520267629087755803918666249942009384043017160072728479023413945396635766108401823640340629214602038595285786112314833429785 + (3721204063756813514100042385065878683049292869790467693136533098639486180588281452304188766467566336719556700385235869220627 : Int) * 1) * (6009520267629087755803918666249942009384043017160072728479023413945396635766108401823640340629214602038595285786112314833429785 : Int) = (6013241471692844569318018708635007888067092310029863196172159947044036121946696683275944529395682168375314842486497550702650412 : Int) * 1 * 6009520267629087755803918666249942009384043017160072728479023413945396635766108401823640340629214602038595285786112314833429785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082E2LogY ^ 2) * q11EdgeS004G009082E2LogH1)) = N3.frac (6013241471692844569318018708635007888067092310029863196172159947044036121946696683275944529395682168375314842486497550702650412) (6009520267629087755803918666249942009384043017160072728479023413945396635766108401823640340629214602038595285786112314833429785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6009520267629087755803918666249942009384043017160072728479023413945396635766108401823640340629214602038595285786112314833429785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6009520267629087755803918666249942009384043017160072728479023413945396635766108401823640340629214602038595285786112314833429785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6013241471692844569318018708635007888067092310029863196172159947044036121946696683275944529395682168375314842486497550702650412 : Int) * 6009520267629087755803918666249942009384043017160072728479023413945396635766108401823640340629214602038595285786112314833429785 = (6013241471692844569318018708635007888067092310029863196172159947044036121946696683275944529395682168375314842486497550702650412 : Int) * 6009520267629087755803918666249942009384043017160072728479023413945396635766108401823640340629214602038595285786112314833429785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082E2LogY ^ 2) * q11EdgeS004G009082E2LogH1)) = q11EdgeS004G009082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082E2LogY ^ 2) 0 5 q11EdgeS004G009082E2LogH1 q11EdgeS004G009082E2LogH0 q11EdgeS004G009082E2LogH1_exact hBridge32
theorem q11EdgeS004G009082E2LogP0_exact : (q11EdgeS004G009082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G009082E2LogP0 := by
  have hBridge1 : q11EdgeS004G009082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G009082E2LogP1_exact : (q11EdgeS004G009082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G009082E2LogP1 := by
  have hBridge1 : q11EdgeS004G009082E2LogP1 = N3.frac (8247234732218169128401) (4444545054876483246061009) := rfl
  have hBridge2 : q11EdgeS004G009082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082E2LogY = N3.frac (-90814287049) (2108208968503) := rfl
  have hInt4 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90814287049 : Int) * (-90814287049 : Int) * (4444545054876483246061009 : Int) = (8247234732218169128401 : Int) * 2108208968503 * 2108208968503 := rfl
  have hBridge8 : (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogY) = N3.frac (8247234732218169128401) (4444545054876483246061009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082E2LogY ^ 2) = (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogY) := pow_two q11EdgeS004G009082E2LogY
  have hBridge10 : (q11EdgeS004G009082E2LogY ^ 2) = N3.frac (8247234732218169128401) (4444545054876483246061009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8247234732218169128401 : Int) * (4444545054876483246061009 : Int) = (8247234732218169128401 : Int) * 1 * 4444545054876483246061009 := rfl
  have hBridge15 : (q11EdgeS004G009082E2LogP0 * (q11EdgeS004G009082E2LogY ^ 2)) = N3.frac (8247234732218169128401) (4444545054876483246061009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8247234732218169128401 : Int) * 4444545054876483246061009 = (8247234732218169128401 : Int) * 4444545054876483246061009 := rfl
  have hBridge19 : (q11EdgeS004G009082E2LogP0 * (q11EdgeS004G009082E2LogY ^ 2)) = q11EdgeS004G009082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082E2LogY ^ 2) 0 q11EdgeS004G009082E2LogP0 q11EdgeS004G009082E2LogP1 q11EdgeS004G009082E2LogP0_exact hBridge19
theorem q11EdgeS004G009082E2LogP2_exact : (q11EdgeS004G009082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G009082E2LogP2 := by
  have hBridge1 : q11EdgeS004G009082E2LogP2 = N3.frac (68016880728305695850445387415651252024816801) (19753980744827001469156867947024615248714150098081) := rfl
  have hBridge2 : q11EdgeS004G009082E2LogP1 = N3.frac (8247234732218169128401) (4444545054876483246061009) := rfl
  have hBridge3 : q11EdgeS004G009082E2LogY = N3.frac (-90814287049) (2108208968503) := rfl
  have hInt4 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90814287049 : Int) * (-90814287049 : Int) * (4444545054876483246061009 : Int) = (8247234732218169128401 : Int) * 2108208968503 * 2108208968503 := rfl
  have hBridge8 : (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogY) = N3.frac (8247234732218169128401) (4444545054876483246061009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082E2LogY ^ 2) = (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogY) := pow_two q11EdgeS004G009082E2LogY
  have hBridge10 : (q11EdgeS004G009082E2LogY ^ 2) = N3.frac (8247234732218169128401) (4444545054876483246061009) := hBridge9.trans hBridge8
  have hInt11 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19753980744827001469156867947024615248714150098081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8247234732218169128401 : Int) * (8247234732218169128401 : Int) * (19753980744827001469156867947024615248714150098081 : Int) = (68016880728305695850445387415651252024816801 : Int) * 4444545054876483246061009 * 4444545054876483246061009 := rfl
  have hBridge15 : (q11EdgeS004G009082E2LogP1 * (q11EdgeS004G009082E2LogY ^ 2)) = N3.frac (68016880728305695850445387415651252024816801) (19753980744827001469156867947024615248714150098081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19753980744827001469156867947024615248714150098081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19753980744827001469156867947024615248714150098081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68016880728305695850445387415651252024816801 : Int) * 19753980744827001469156867947024615248714150098081 = (68016880728305695850445387415651252024816801 : Int) * 19753980744827001469156867947024615248714150098081 := rfl
  have hBridge19 : (q11EdgeS004G009082E2LogP1 * (q11EdgeS004G009082E2LogY ^ 2)) = q11EdgeS004G009082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082E2LogY ^ 2) 1 q11EdgeS004G009082E2LogP1 q11EdgeS004G009082E2LogP2 q11EdgeS004G009082E2LogP1_exact hBridge19
theorem q11EdgeS004G009082E2LogP3_exact : (q11EdgeS004G009082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G009082E2LogP3 := by
  have hBridge1 : q11EdgeS004G009082E2LogP3 = N3.frac (560951181119623373916270704516730198718477854704370999895871065201) (87797457433546118631244529551473918753958737849913623797180054834259823729) := rfl
  have hBridge2 : q11EdgeS004G009082E2LogP2 = N3.frac (68016880728305695850445387415651252024816801) (19753980744827001469156867947024615248714150098081) := rfl
  have hBridge3 : q11EdgeS004G009082E2LogY = N3.frac (-90814287049) (2108208968503) := rfl
  have hInt4 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90814287049 : Int) * (-90814287049 : Int) * (4444545054876483246061009 : Int) = (8247234732218169128401 : Int) * 2108208968503 * 2108208968503 := rfl
  have hBridge8 : (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogY) = N3.frac (8247234732218169128401) (4444545054876483246061009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082E2LogY ^ 2) = (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogY) := pow_two q11EdgeS004G009082E2LogY
  have hBridge10 : (q11EdgeS004G009082E2LogY ^ 2) = N3.frac (8247234732218169128401) (4444545054876483246061009) := hBridge9.trans hBridge8
  have hInt11 : (19753980744827001469156867947024615248714150098081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (87797457433546118631244529551473918753958737849913623797180054834259823729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68016880728305695850445387415651252024816801 : Int) * (8247234732218169128401 : Int) * (87797457433546118631244529551473918753958737849913623797180054834259823729 : Int) = (560951181119623373916270704516730198718477854704370999895871065201 : Int) * 19753980744827001469156867947024615248714150098081 * 4444545054876483246061009 := rfl
  have hBridge15 : (q11EdgeS004G009082E2LogP2 * (q11EdgeS004G009082E2LogY ^ 2)) = N3.frac (560951181119623373916270704516730198718477854704370999895871065201) (87797457433546118631244529551473918753958737849913623797180054834259823729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (87797457433546118631244529551473918753958737849913623797180054834259823729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (87797457433546118631244529551473918753958737849913623797180054834259823729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (560951181119623373916270704516730198718477854704370999895871065201 : Int) * 87797457433546118631244529551473918753958737849913623797180054834259823729 = (560951181119623373916270704516730198718477854704370999895871065201 : Int) * 87797457433546118631244529551473918753958737849913623797180054834259823729 := rfl
  have hBridge19 : (q11EdgeS004G009082E2LogP2 * (q11EdgeS004G009082E2LogY ^ 2)) = q11EdgeS004G009082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082E2LogY ^ 2) 2 q11EdgeS004G009082E2LogP2 q11EdgeS004G009082E2LogP3 q11EdgeS004G009082E2LogP2_exact hBridge19
theorem q11EdgeS004G009082E2LogP4_exact : (q11EdgeS004G009082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G009082E2LogP4 := by
  have hBridge1 : q11EdgeS004G009082E2LogP4 = N3.frac (4626296064008562766381670333009186267501077694867623943289069170891746813185577611873601) (390219755266995935730652890111737741440497533128132093184988934303918889687470986640765101919882561) := rfl
  have hBridge2 : q11EdgeS004G009082E2LogP3 = N3.frac (560951181119623373916270704516730198718477854704370999895871065201) (87797457433546118631244529551473918753958737849913623797180054834259823729) := rfl
  have hBridge3 : q11EdgeS004G009082E2LogY = N3.frac (-90814287049) (2108208968503) := rfl
  have hInt4 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90814287049 : Int) * (-90814287049 : Int) * (4444545054876483246061009 : Int) = (8247234732218169128401 : Int) * 2108208968503 * 2108208968503 := rfl
  have hBridge8 : (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogY) = N3.frac (8247234732218169128401) (4444545054876483246061009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082E2LogY ^ 2) = (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogY) := pow_two q11EdgeS004G009082E2LogY
  have hBridge10 : (q11EdgeS004G009082E2LogY ^ 2) = N3.frac (8247234732218169128401) (4444545054876483246061009) := hBridge9.trans hBridge8
  have hInt11 : (87797457433546118631244529551473918753958737849913623797180054834259823729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (390219755266995935730652890111737741440497533128132093184988934303918889687470986640765101919882561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (560951181119623373916270704516730198718477854704370999895871065201 : Int) * (8247234732218169128401 : Int) * (390219755266995935730652890111737741440497533128132093184988934303918889687470986640765101919882561 : Int) = (4626296064008562766381670333009186267501077694867623943289069170891746813185577611873601 : Int) * 87797457433546118631244529551473918753958737849913623797180054834259823729 * 4444545054876483246061009 := rfl
  have hBridge15 : (q11EdgeS004G009082E2LogP3 * (q11EdgeS004G009082E2LogY ^ 2)) = N3.frac (4626296064008562766381670333009186267501077694867623943289069170891746813185577611873601) (390219755266995935730652890111737741440497533128132093184988934303918889687470986640765101919882561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (390219755266995935730652890111737741440497533128132093184988934303918889687470986640765101919882561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (390219755266995935730652890111737741440497533128132093184988934303918889687470986640765101919882561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4626296064008562766381670333009186267501077694867623943289069170891746813185577611873601 : Int) * 390219755266995935730652890111737741440497533128132093184988934303918889687470986640765101919882561 = (4626296064008562766381670333009186267501077694867623943289069170891746813185577611873601 : Int) * 390219755266995935730652890111737741440497533128132093184988934303918889687470986640765101919882561 := rfl
  have hBridge19 : (q11EdgeS004G009082E2LogP3 * (q11EdgeS004G009082E2LogY ^ 2)) = q11EdgeS004G009082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082E2LogY ^ 2) 3 q11EdgeS004G009082E2LogP3 q11EdgeS004G009082E2LogP4 q11EdgeS004G009082E2LogP3_exact hBridge19
theorem q11EdgeS004G009082E2LogP5_exact : (q11EdgeS004G009082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G009082E2LogP5 := by
  have hBridge1 : q11EdgeS004G009082E2LogP5 = N3.frac (38154149580615628972314638583509557461447464400049734880425861328910072604058463364282644602956134598751242001) (1734349283587038313363324290404023667931902746655143644582690739955381424463523348289650891956483290631629231107103121164049) := rfl
  have hBridge2 : q11EdgeS004G009082E2LogP4 = N3.frac (4626296064008562766381670333009186267501077694867623943289069170891746813185577611873601) (390219755266995935730652890111737741440497533128132093184988934303918889687470986640765101919882561) := rfl
  have hBridge3 : q11EdgeS004G009082E2LogY = N3.frac (-90814287049) (2108208968503) := rfl
  have hInt4 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90814287049 : Int) * (-90814287049 : Int) * (4444545054876483246061009 : Int) = (8247234732218169128401 : Int) * 2108208968503 * 2108208968503 := rfl
  have hBridge8 : (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogY) = N3.frac (8247234732218169128401) (4444545054876483246061009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082E2LogY ^ 2) = (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogY) := pow_two q11EdgeS004G009082E2LogY
  have hBridge10 : (q11EdgeS004G009082E2LogY ^ 2) = N3.frac (8247234732218169128401) (4444545054876483246061009) := hBridge9.trans hBridge8
  have hInt11 : (390219755266995935730652890111737741440497533128132093184988934303918889687470986640765101919882561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1734349283587038313363324290404023667931902746655143644582690739955381424463523348289650891956483290631629231107103121164049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4626296064008562766381670333009186267501077694867623943289069170891746813185577611873601 : Int) * (8247234732218169128401 : Int) * (1734349283587038313363324290404023667931902746655143644582690739955381424463523348289650891956483290631629231107103121164049 : Int) = (38154149580615628972314638583509557461447464400049734880425861328910072604058463364282644602956134598751242001 : Int) * 390219755266995935730652890111737741440497533128132093184988934303918889687470986640765101919882561 * 4444545054876483246061009 := rfl
  have hBridge15 : (q11EdgeS004G009082E2LogP4 * (q11EdgeS004G009082E2LogY ^ 2)) = N3.frac (38154149580615628972314638583509557461447464400049734880425861328910072604058463364282644602956134598751242001) (1734349283587038313363324290404023667931902746655143644582690739955381424463523348289650891956483290631629231107103121164049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1734349283587038313363324290404023667931902746655143644582690739955381424463523348289650891956483290631629231107103121164049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1734349283587038313363324290404023667931902746655143644582690739955381424463523348289650891956483290631629231107103121164049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38154149580615628972314638583509557461447464400049734880425861328910072604058463364282644602956134598751242001 : Int) * 1734349283587038313363324290404023667931902746655143644582690739955381424463523348289650891956483290631629231107103121164049 = (38154149580615628972314638583509557461447464400049734880425861328910072604058463364282644602956134598751242001 : Int) * 1734349283587038313363324290404023667931902746655143644582690739955381424463523348289650891956483290631629231107103121164049 := rfl
  have hBridge19 : (q11EdgeS004G009082E2LogP4 * (q11EdgeS004G009082E2LogY ^ 2)) = q11EdgeS004G009082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082E2LogY ^ 2) 4 q11EdgeS004G009082E2LogP4 q11EdgeS004G009082E2LogP5 q11EdgeS004G009082E2LogP4_exact hBridge19
theorem q11EdgeS004G009082E2LogP6_exact : (q11EdgeS004G009082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G009082E2LogP6 := by
  have hBridge1 : q11EdgeS004G009082E2LogP6 = N3.frac (314666227599500506761383045215835592809296884796440935501250357542716464606660645339798458161745117862926313452229977062374393170401) (7708393531795342604049417859778676326869625129018173035491005421151081444565407286490117849462673050555069311663842989265019690618856220342151465441) := rfl
  have hBridge2 : q11EdgeS004G009082E2LogP5 = N3.frac (38154149580615628972314638583509557461447464400049734880425861328910072604058463364282644602956134598751242001) (1734349283587038313363324290404023667931902746655143644582690739955381424463523348289650891956483290631629231107103121164049) := rfl
  have hBridge3 : q11EdgeS004G009082E2LogY = N3.frac (-90814287049) (2108208968503) := rfl
  have hInt4 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90814287049 : Int) * (-90814287049 : Int) * (4444545054876483246061009 : Int) = (8247234732218169128401 : Int) * 2108208968503 * 2108208968503 := rfl
  have hBridge8 : (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogY) = N3.frac (8247234732218169128401) (4444545054876483246061009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082E2LogY ^ 2) = (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogY) := pow_two q11EdgeS004G009082E2LogY
  have hBridge10 : (q11EdgeS004G009082E2LogY ^ 2) = N3.frac (8247234732218169128401) (4444545054876483246061009) := hBridge9.trans hBridge8
  have hInt11 : (1734349283587038313363324290404023667931902746655143644582690739955381424463523348289650891956483290631629231107103121164049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7708393531795342604049417859778676326869625129018173035491005421151081444565407286490117849462673050555069311663842989265019690618856220342151465441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38154149580615628972314638583509557461447464400049734880425861328910072604058463364282644602956134598751242001 : Int) * (8247234732218169128401 : Int) * (7708393531795342604049417859778676326869625129018173035491005421151081444565407286490117849462673050555069311663842989265019690618856220342151465441 : Int) = (314666227599500506761383045215835592809296884796440935501250357542716464606660645339798458161745117862926313452229977062374393170401 : Int) * 1734349283587038313363324290404023667931902746655143644582690739955381424463523348289650891956483290631629231107103121164049 * 4444545054876483246061009 := rfl
  have hBridge15 : (q11EdgeS004G009082E2LogP5 * (q11EdgeS004G009082E2LogY ^ 2)) = N3.frac (314666227599500506761383045215835592809296884796440935501250357542716464606660645339798458161745117862926313452229977062374393170401) (7708393531795342604049417859778676326869625129018173035491005421151081444565407286490117849462673050555069311663842989265019690618856220342151465441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7708393531795342604049417859778676326869625129018173035491005421151081444565407286490117849462673050555069311663842989265019690618856220342151465441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7708393531795342604049417859778676326869625129018173035491005421151081444565407286490117849462673050555069311663842989265019690618856220342151465441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (314666227599500506761383045215835592809296884796440935501250357542716464606660645339798458161745117862926313452229977062374393170401 : Int) * 7708393531795342604049417859778676326869625129018173035491005421151081444565407286490117849462673050555069311663842989265019690618856220342151465441 = (314666227599500506761383045215835592809296884796440935501250357542716464606660645339798458161745117862926313452229977062374393170401 : Int) * 7708393531795342604049417859778676326869625129018173035491005421151081444565407286490117849462673050555069311663842989265019690618856220342151465441 := rfl
  have hBridge19 : (q11EdgeS004G009082E2LogP5 * (q11EdgeS004G009082E2LogY ^ 2)) = q11EdgeS004G009082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082E2LogY ^ 2) 5 q11EdgeS004G009082E2LogP5 q11EdgeS004G009082E2LogP6 q11EdgeS004G009082E2LogP5_exact hBridge19
def q11EdgeS004G009082E2LogPositive : QI := ⟨((-428454145347 : Rat) / 549755813888), ((-214227072673 : Rat) / 274877906944)⟩
theorem q11EdgeS004G009082E2LogPositive_exact : logPos q11EdgeS004G009082E2LogArgument q11EdgeS004G009082E2LogK = q11EdgeS004G009082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G009082E2LogArgument q11EdgeS004G009082E2LogK q11EdgeS004G009082E2LogDown q11EdgeS004G009082E2LogUp q11EdgeS004G009082E2LogY q11EdgeS004G009082E2LogH0 q11EdgeS004G009082E2LogP6 q11EdgeS004G009082E2LogPositive
    q11EdgeS004G009082E2LogDown_exact q11EdgeS004G009082E2LogUp_exact q11EdgeS004G009082E2LogY_exact q11EdgeS004G009082E2LogH0_exact q11EdgeS004G009082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082E2LogDown = N3.frac (1008697340727) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G009082E2LogUp = N3.frac (126087167591) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G009082E2LogY = N3.frac (-90814287049) (2108208968503) := rfl
  have hBridge7 : q11EdgeS004G009082E2LogH0 = N3.frac (6013241471692844569318018708635007888067092310029863196172159947044036121946696683275944529395682168375314842486497550702650412) (6009520267629087755803918666249942009384043017160072728479023413945396635766108401823640340629214602038595285786112314833429785) := rfl
  have hBridge8 : q11EdgeS004G009082E2LogP6 = N3.frac (314666227599500506761383045215835592809296884796440935501250357542716464606660645339798458161745117862926313452229977062374393170401) (7708393531795342604049417859778676326869625129018173035491005421151081444565407286490117849462673050555069311663842989265019690618856220342151465441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1008697340727 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008697340726 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G009082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2108208968503 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2108208968502 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-90814287049 : Int) * 1 < (0 : Int) * 2108208968503 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90814287048 rfl
  have hBridge16 : q11EdgeS004G009082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G009082E2LogY) = N3.frac (90814287049) (2108208968503) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-90814287049) (2108208968503))
  have hInt18 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6009520267629087755803918666249942009384043017160072728479023413945396635766108401823640340629214602038595285786112314833429785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12669324524616191599062246522900097762787100475594816855343222743586610227053673790975098646638376078150812608442218340737490593296527061855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-90814287049 : Int) * (6013241471692844569318018708635007888067092310029863196172159947044036121946696683275944529395682168375314842486497550702650412 : Int) * (12669324524616191599062246522900097762787100475594816855343222743586610227053673790975098646638376078150812608442218340737490593296527061855 : Int) = (-546088237105265194677387329173931901317304182813832498059379131453197735421992081272357864169140698940006592071319009476145926160466114188 : Int) * 2108208968503 * 6009520267629087755803918666249942009384043017160072728479023413945396635766108401823640340629214602038595285786112314833429785 := rfl
  have hBridge22 : (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogH0) = N3.frac (-546088237105265194677387329173931901317304182813832498059379131453197735421992081272357864169140698940006592071319009476145926160466114188) (12669324524616191599062246522900097762787100475594816855343222743586610227053673790975098646638376078150812608442218340737490593296527061855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12669324524616191599062246522900097762787100475594816855343222743586610227053673790975098646638376078150812608442218340737490593296527061855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12669324524616191599062246522900097762787100475594816855343222743586610227053673790975098646638376078150812608442218340737490593296527061855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-546088237105265194677387329173931901317304182813832498059379131453197735421992081272357864169140698940006592071319009476145926160466114188 : Int) * (12669324524616191599062246522900097762787100475594816855343222743586610227053673790975098646638376078150812608442218340737490593296527061855 : Int) = (-1092176474210530389354774658347863802634608365627664996118758262906395470843984162544715728338281397880013184142638018952291852320932228376 : Int) * 1 * 12669324524616191599062246522900097762787100475594816855343222743586610227053673790975098646638376078150812608442218340737490593296527061855 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogH0)) = N3.frac (-1092176474210530389354774658347863802634608365627664996118758262906395470843984162544715728338281397880013184142638018952291852320932228376) (12669324524616191599062246522900097762787100475594816855343222743586610227053673790975098646638376078150812608442218340737490593296527061855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7708393531795342604049417859778676326869625129018173035491005421151081444565407286490117849462673050555069311663842989265019690618856220342151465441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16250904376481456364982513177001629110944517256209690868294060949059302511170180470567411558718610584711839045140500655079355264059563058009192426689160462004823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (90814287049 : Int) * (314666227599500506761383045215835592809296884796440935501250357542716464606660645339798458161745117862926313452229977062374393170401 : Int) * (16250904376481456364982513177001629110944517256209690868294060949059302511170180470567411558718610584711839045140500655079355264059563058009192426689160462004823 : Int) = (28576189117847005230049205216472639685774567611765471050184644668298135296007728723220041323308338004378127664986163286105153918883981584436649 : Int) * 2108208968503 * 7708393531795342604049417859778676326869625129018173035491005421151081444565407286490117849462673050555069311663842989265019690618856220342151465441 := rfl
  have hBridge32 : ((-q11EdgeS004G009082E2LogY) * q11EdgeS004G009082E2LogP6) = N3.frac (28576189117847005230049205216472639685774567611765471050184644668298135296007728723220041323308338004378127664986163286105153918883981584436649) (16250904376481456364982513177001629110944517256209690868294060949059302511170180470567411558718610584711839045140500655079355264059563058009192426689160462004823) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2108208968503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-90814287049 : Int) * (-90814287049 : Int) * (4444545054876483246061009 : Int) = (8247234732218169128401 : Int) * 2108208968503 * 2108208968503 := rfl
  have hBridge37 : (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogY) = N3.frac (8247234732218169128401) (4444545054876483246061009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G009082E2LogY ^ 2) = (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogY) := pow_two q11EdgeS004G009082E2LogY
  have hBridge39 : (q11EdgeS004G009082E2LogY ^ 2) = N3.frac (8247234732218169128401) (4444545054876483246061009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4444545054876483246061009 - (8247234732218169128401 : Int) * 1) * (4444545054876483246061009 : Int) = (4436297820144265076932608 : Int) * 1 * 4444545054876483246061009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G009082E2LogY ^ 2)) = N3.frac (4436297820144265076932608) (4444545054876483246061009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (16250904376481456364982513177001629110944517256209690868294060949059302511170180470567411558718610584711839045140500655079355264059563058009192426689160462004823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4444545054876483246061009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (16220749428933647389567125671563295099859870970674451548325272441077460295666464985666107560327007633783286255161863890011109560456293782651676724515917975781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4436297820144265076932608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (28576189117847005230049205216472639685774567611765471050184644668298135296007728723220041323308338004378127664986163286105153918883981584436649 : Int) * 4444545054876483246061009 * (16220749428933647389567125671563295099859870970674451548325272441077460295666464985666107560327007633783286255161863890011109560456293782651676724515917975781376 : Int) = (28576189117847005230049205216472639685774567611765471050184644668298135296007728723220041323308338004378127664986163286105153918883981584436649 : Int) * 16250904376481456364982513177001629110944517256209690868294060949059302511170180470567411558718610584711839045140500655079355264059563058009192426689160462004823 * (4436297820144265076932608 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G009082E2LogY) * q11EdgeS004G009082E2LogP6) / ((1 : Rat) - (q11EdgeS004G009082E2LogY ^ 2))) = N3.frac (28576189117847005230049205216472639685774567611765471050184644668298135296007728723220041323308338004378127664986163286105153918883981584436649) (16220749428933647389567125671563295099859870970674451548325272441077460295666464985666107560327007633783286255161863890011109560456293782651676724515917975781376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16220749428933647389567125671563295099859870970674451548325272441077460295666464985666107560327007633783286255161863890011109560456293782651676724515917975781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (8110374714466823694783562835781647549929935485337225774162636220538730147833232492833053780163503816891643127580931945005554780228146891325838362257958987890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (28576189117847005230049205216472639685774567611765471050184644668298135296007728723220041323308338004378127664986163286105153918883981584436649 : Int) * (8110374714466823694783562835781647549929935485337225774162636220538730147833232492833053780163503816891643127580931945005554780228146891325838362257958987890688 : Int) = (28576189117847005230049205216472639685774567611765471050184644668298135296007728723220041323308338004378127664986163286105153918883981584436649 : Int) * 1 * 16220749428933647389567125671563295099859870970674451548325272441077460295666464985666107560327007633783286255161863890011109560456293782651676724515917975781376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G009082E2LogY) * q11EdgeS004G009082E2LogP6) / ((1 : Rat) - (q11EdgeS004G009082E2LogY ^ 2)))) = N3.frac (28576189117847005230049205216472639685774567611765471050184644668298135296007728723220041323308338004378127664986163286105153918883981584436649) (8110374714466823694783562835781647549929935485337225774162636220538730147833232492833053780163503816891643127580931945005554780228146891325838362257958987890688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS004G009082E2LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS004G009082E2LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS004G009082E2LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hBridge66 : (q11EdgeS004G009082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((126087167591 : Int) * 1099511627776 - (1008697340727 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G009082E2LogUp - q11EdgeS004G009082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1008697340727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1008697340727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1008697340727 : Int) = (1 : Int) * 1099511627776 * (1008697340727 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G009082E2LogUp - q11EdgeS004G009082E2LogDown) / q11EdgeS004G009082E2LogDown) = N3.frac (1) (1008697340727) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (12669324524616191599062246522900097762787100475594816855343222743586610227053673790975098646638376078150812608442218340737490593296527061855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8110374714466823694783562835781647549929935485337225774162636220538730147833232492833053780163503816891643127580931945005554780228146891325838362257958987890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1040831421689909040830557230591978102241008387284943974350871648302470368971931503246908568454316323167760868039552932942379530129278851053482589823104736779304960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1092176474210530389354774658347863802634608365627664996118758262906395470843984162544715728338281397880013184142638018952291852320932228376 : Int) * 8110374714466823694783562835781647549929935485337225774162636220538730147833232492833053780163503816891643127580931945005554780228146891325838362257958987890688 - (28576189117847005230049205216472639685774567611765471050184644668298135296007728723220041323308338004378127664986163286105153918883981584436649 : Int) * 12669324524616191599062246522900097762787100475594816855343222743586610227053673790975098646638376078150812608442218340737490593296527061855) * (1040831421689909040830557230591978102241008387284943974350871648302470368971931503246908568454316323167760868039552932942379530129278851053482589823104736779304960 : Int) = (-89726298365796764971246209888532031776492996104451509587679203877634096882717964467735119742695670179373356415901486327278125020199339626837530783570839636356707 : Int) * 12669324524616191599062246522900097762787100475594816855343222743586610227053673790975098646638376078150812608442218340737490593296527061855 * 8110374714466823694783562835781647549929935485337225774162636220538730147833232492833053780163503816891643127580931945005554780228146891325838362257958987890688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082E2LogY) * q11EdgeS004G009082E2LogP6) / ((1 : Rat) - (q11EdgeS004G009082E2LogY ^ 2))))) = N3.frac (-89726298365796764971246209888532031776492996104451509587679203877634096882717964467735119742695670179373356415901486327278125020199339626837530783570839636356707) (1040831421689909040830557230591978102241008387284943974350871648302470368971931503246908568454316323167760868039552932942379530129278851053482589823104736779304960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G009082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1040831421689909040830557230591978102241008387284943974350871648302470368971931503246908568454316323167760868039552932942379530129278851053482589823104736779304960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (99261419457426933367782328662107286666966284492964169917189755277869259736245298695269448132926590267921530536608975691068604481628308396671542150793527296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-89726298365796764971246209888532031776492996104451509587679203877634096882717964467735119742695670179373356415901486327278125020199339626837530783570839636356707 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 1040831421689909040830557230591978102241008387284943974350871648302470368971931503246908568454316323167760868039552932942379530129278851053482589823104736779304960) * (99261419457426933367782328662107286666966284492964169917189755277869259736245298695269448132926590267921530536608975691068604481628308396671542150793527296000000000000000000000 : Int) = (-77359739661060020785292126313983282867410849940813080071790633019555730912771437673974556906445892183893495234078375953069432536873256858027221383371203499274118624241081295603 : Int) * 1040831421689909040830557230591978102241008387284943974350871648302470368971931503246908568454316323167760868039552932942379530129278851053482589823104736779304960 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082E2LogY) * q11EdgeS004G009082E2LogP6) / ((1 : Rat) - (q11EdgeS004G009082E2LogY ^ 2))))) + ((q11EdgeS004G009082E2LogK : Rat) * L2.hi)) = N3.frac (-77359739661060020785292126313983282867410849940813080071790633019555730912771437673974556906445892183893495234078375953069432536873256858027221383371203499274118624241081295603) (99261419457426933367782328662107286666966284492964169917189755277869259736245298695269448132926590267921530536608975691068604481628308396671542150793527296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (12669324524616191599062246522900097762787100475594816855343222743586610227053673790975098646638376078150812608442218340737490593296527061855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8110374714466823694783562835781647549929935485337225774162636220538730147833232492833053780163503816891643127580931945005554780228146891325838362257958987890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3122494265069727122491671691775934306723025161854831923052614944907411106915794509740725705362948969503282604118658798827138590387836553160447769469314210337914880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1092176474210530389354774658347863802634608365627664996118758262906395470843984162544715728338281397880013184142638018952291852320932228376 : Int) * 8110374714466823694783562835781647549929935485337225774162636220538730147833232492833053780163503816891643127580931945005554780228146891325838362257958987890688 + (28576189117847005230049205216472639685774567611765471050184644668298135296007728723220041323308338004378127664986163286105153918883981584436649 : Int) * 12669324524616191599062246522900097762787100475594816855343222743586610227053673790975098646638376078150812608442218340737490593296527061855) * (3122494265069727122491671691775934306723025161854831923052614944907411106915794509740725705362948969503282604118658798827138590387836553160447769469314210337914880 : Int) = (-269178895097390272910073008923402068191590971629421970716620550573489582005977498813641181302135893658688250300284195610676073021252288579544074810046698892850391 : Int) * 12669324524616191599062246522900097762787100475594816855343222743586610227053673790975098646638376078150812608442218340737490593296527061855 * 8110374714466823694783562835781647549929935485337225774162636220538730147833232492833053780163503816891643127580931945005554780228146891325838362257958987890688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082E2LogY) * q11EdgeS004G009082E2LogP6) / ((1 : Rat) - (q11EdgeS004G009082E2LogY ^ 2))))) = N3.frac (-269178895097390272910073008923402068191590971629421970716620550573489582005977498813641181302135893658688250300284195610676073021252288579544074810046698892850391) (3122494265069727122491671691775934306723025161854831923052614944907411106915794509740725705362948969503282604118658798827138590387836553160447769469314210337914880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3122494265069727122491671691775934306723025161854831923052614944907411106915794509740725705362948969503282604118658798827138590387836553160447769469314210337914880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1008697340727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3122494265069727122491671691775934306723025161854831923052614944907411106915794509740725705362948969503282604118658798827138590387836553160447769469314210337914880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-269178895097390272910073008923402068191590971629421970716620550573489582005977498813641181302135893658688250300284195610676073021252288579544074810046698892850391 : Int) * 1008697340727 + (1 : Int) * 3122494265069727122491671691775934306723025161854831923052614944907411106915794509740725705362948969503282604118658798827138590387836553160447769469314210337914880) * (3122494265069727122491671691775934306723025161854831923052614944907411106915794509740725705362948969503282604118658798827138590387836553160447769469314210337914880 : Int) = (-269178895094294701880987865321906328851692908840223841658296879275168020147761796930266551563816795993966575742036004730870417908482359669645196484796070962164951 : Int) * 3122494265069727122491671691775934306723025161854831923052614944907411106915794509740725705362948969503282604118658798827138590387836553160447769469314210337914880 * 1008697340727 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082E2LogY) * q11EdgeS004G009082E2LogP6) / ((1 : Rat) - (q11EdgeS004G009082E2LogY ^ 2))))) + ((q11EdgeS004G009082E2LogUp - q11EdgeS004G009082E2LogDown) / q11EdgeS004G009082E2LogDown)) = N3.frac (-269178895094294701880987865321906328851692908840223841658296879275168020147761796930266551563816795993966575742036004730870417908482359669645196484796070962164951) (3122494265069727122491671691775934306723025161854831923052614944907411106915794509740725705362948969503282604118658798827138590387836553160447769469314210337914880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G009082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3122494265069727122491671691775934306723025161854831923052614944907411106915794509740725705362948969503282604118658798827138590387836553160447769469314210337914880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (297784258372280800103346985986321860000898853478892509751569265833607779208735896085808344398779770803764591609826927073205813444884925190014626452380581888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-269178895094294701880987865321906328851692908840223841658296879275168020147761796930266551563816795993966575742036004730870417908482359669645196484796070962164951 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 3122494265069727122491671691775934306723025161854831923052614944907411106915794509740725705362948969503282604118658798827138590387836553160447769469314210337914880) * (297784258372280800103346985986321860000898853478892509751569265833607779208735896085808344398779770803764591609826927073205813444884925190014626452380581888000000000000000000000 : Int) = (-232079218982884843598640541138227515304476569219706904036452702212698078203607747983448041030007956144776816420177231891680217647294811962622453329314327994688046316766468773671 : Int) * 3122494265069727122491671691775934306723025161854831923052614944907411106915794509740725705362948969503282604118658798827138590387836553160447769469314210337914880 * 1000000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082E2LogY) * q11EdgeS004G009082E2LogP6) / ((1 : Rat) - (q11EdgeS004G009082E2LogY ^ 2))))) + ((q11EdgeS004G009082E2LogUp - q11EdgeS004G009082E2LogDown) / q11EdgeS004G009082E2LogDown)) + ((q11EdgeS004G009082E2LogK : Rat) * L2.lo)) = N3.frac (-232079218982884843598640541138227515304476569219706904036452702212698078203607747983448041030007956144776816420177231891680217647294811962622453329314327994688046316766468773671) (297784258372280800103346985986321860000898853478892509751569265833607779208735896085808344398779770803764591609826927073205813444884925190014626452380581888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (99261419457426933367782328662107286666966284492964169917189755277869259736245298695269448132926590267921530536608975691068604481628308396671542150793527296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-856908290694 : Int) * 99261419457426933367782328662107286666966284492964169917189755277869259736245298695269448132926590267921530536608975691068604481628308396671542150793527296000000000000000000000 ≤ (-77359739661060020785292126313983282867410849940813080071790633019555730912771437673974556906445892183893495234078375953069432536873256858027221383371203499274118624241081295603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64176400311648500141316689833178878406982386438902872805936630742310478105314927532148304285001758006308659169928116473929884662433388040667373003358380456971012021198438531072 rfl
  have hInt115 : (-77359739661060020785292126313983282867410849940813080071790633019555730912771437673974556906445892183893495234078375953069432536873256858027221383371203499274118624241081295603 : Int) * 1099511627776 < ((-856908290694 : Int)+1) * 99261419457426933367782328662107286666966284492964169917189755277869259736245298695269448132926590267921530536608975691068604481628308396671542150793527296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35085019145778433226465638828928408259983898054061297111253124535558781630930371163121143847924832261612871366680859217138719819194920356004169147435146839028987978801561468927 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082E2LogY) * q11EdgeS004G009082E2LogP6) / ((1 : Rat) - (q11EdgeS004G009082E2LogY ^ 2))))) + ((q11EdgeS004G009082E2LogK : Rat) * L2.hi))) = N3.frac (-856908290694) 1099511627776 := root129_rdn_cert (-856908290694 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (297784258372280800103346985986321860000898853478892509751569265833607779208735896085808344398779770803764591609826927073205813444884925190014626452380581888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-856908290692 : Int)-1) * 297784258372280800103346985986321860000898853478892509751569265833607779208735896085808344398779770803764591609826927073205813444884925190014626452380581888000000000000000000000 < (-232079218982884843598640541138227515304476569219706904036452702212698078203607747983448041030007956144776816420177231891680217647294811962622453329314327994688046316766468773671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219341398881048502214462559653699095769360851152518209152306892669919827075160555932150631425843983557807852230423061811899464675760855137359634951775081306818597805524258914303 rfl
  have hInt119 : (-232079218982884843598640541138227515304476569219706904036452702212698078203607747983448041030007956144776816420177231891680217647294811962622453329314327994688046316766468773671 : Int) * 1099511627776 ≤ (-856908290692 : Int) * 297784258372280800103346985986321860000898853478892509751569265833607779208735896085808344398779770803764591609826927073205813444884925190014626452380581888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78442859491232297888884426332622764231538002326374300599262373163687952133575340153657712972935787245956739379403865261306348769124070052654991500605500581181402194475741085696 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082E2LogY) * q11EdgeS004G009082E2LogP6) / ((1 : Rat) - (q11EdgeS004G009082E2LogY ^ 2))))) + ((q11EdgeS004G009082E2LogUp - q11EdgeS004G009082E2LogDown) / q11EdgeS004G009082E2LogDown)) + ((q11EdgeS004G009082E2LogK : Rat) * L2.lo))) = N3.frac (-856908290692) 1099511627776 := root129_rup_cert (-856908290692 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G009082E2LogPositive.lo = N3.frac (-428454145347) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G009082E2LogPositive.hi = N3.frac (-214227072673) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-856908290694 : Int) * 549755813888 = (-428454145347 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082E2LogY) * q11EdgeS004G009082E2LogP6) / ((1 : Rat) - (q11EdgeS004G009082E2LogY ^ 2))))) + ((q11EdgeS004G009082E2LogK : Rat) * L2.hi))) = q11EdgeS004G009082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-856908290692 : Int) * 274877906944 = (-214227072673 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G009082E2LogY * q11EdgeS004G009082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082E2LogY) * q11EdgeS004G009082E2LogP6) / ((1 : Rat) - (q11EdgeS004G009082E2LogY ^ 2))))) + ((q11EdgeS004G009082E2LogUp - q11EdgeS004G009082E2LogDown) / q11EdgeS004G009082E2LogDown)) + ((q11EdgeS004G009082E2LogK : Rat) * L2.lo))) = q11EdgeS004G009082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G009082E2LogValue : QI := ⟨((-428454145347 : Rat) / 549755813888), ((-214227072673 : Rat) / 274877906944)⟩
theorem q11EdgeS004G009082E2LogValue_exact : logI q11EdgeS004G009082E2LogArgument = q11EdgeS004G009082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G009082E2LogArgument q11EdgeS004G009082E2LogK q11EdgeS004G009082E2LogPositive q11EdgeS004G009082E2LogValue q11EdgeS004G009082E2LogK_exact q11EdgeS004G009082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082E2LogArgument = N3.frac (3376776504613479096424973490418886978561) (7361583859325835640989132708864025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7361583859325835640989132708864025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7361583859325835640989132708864024999999 rfl
  have hInt7 : (0 : Int) * 7361583859325835640989132708864025000000 < (3376776504613479096424973490418886978561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3376776504613479096424973490418886978560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G009082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082E2LogPositive.lo = N3.frac (-428454145347) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G009082E2LogPositive.hi = N3.frac (-214227072673) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G009082E2LogValue.lo = N3.frac (-428454145347) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G009082E2LogValue.hi = N3.frac (-214227072673) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-428454145347 : Int) * 549755813888 = (-428454145347 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G009082E2LogPositive.lo = q11EdgeS004G009082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-214227072673 : Int) * 274877906944 = (-214227072673 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G009082E2LogPositive.hi = q11EdgeS004G009082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G009082E2AtanMagnitude : Rat := ((15247918461000775169 : Rat) / 56073857431250000000)
def q11EdgeS004G009082E2AtanReduced : Rat := ((15247918461000775169 : Rat) / 56073857431250000000)
def q11EdgeS004G009082E2AtanRatio : Rat := ((4917816412753100676 : Rat) / 239543348186000775169)
def q11EdgeS004G009082E2AtanDown : Rat := ((22572934585 : Rat) / 1099511627776)
def q11EdgeS004G009082E2AtanUp : Rat := ((11286467293 : Rat) / 549755813888)
def q11EdgeS004G009082E2AtanIndex : Nat := 1
theorem q11EdgeS004G009082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G009082E2AtanArgument = q11EdgeS004G009082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G009082E2AtanArgument = N3.frac (15247918461000775169) (56073857431250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt5 : (0 : Int) * 56073857431250000000 ≤ (15247918461000775169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15247918461000775169 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G009082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G009082E2AtanMagnitude = N3.frac (15247918461000775169) (56073857431250000000) := rfl
  have hInt8 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15247918461000775169 : Int) * 56073857431250000000 = (15247918461000775169 : Int) * 56073857431250000000 := rfl
  have hBridge11 : q11EdgeS004G009082E2AtanArgument = q11EdgeS004G009082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G009082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G009082E2AtanMagnitude = q11EdgeS004G009082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G009082E2AtanMagnitude = N3.frac (15247918461000775169) (56073857431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (15247918461000775169 : Int) * 1 ≤ (1 : Int) * 56073857431250000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40825938970249224831 rfl
  have hBridge6 : q11EdgeS004G009082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G009082E2AtanReduced = N3.frac (15247918461000775169) (56073857431250000000) := rfl
  have hInt8 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15247918461000775169 : Int) * 56073857431250000000 = (15247918461000775169 : Int) * 56073857431250000000 := rfl
  have hBridge11 : q11EdgeS004G009082E2AtanMagnitude = q11EdgeS004G009082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G009082E2AtanIndex_exact : atIdx q11EdgeS004G009082E2AtanReduced = q11EdgeS004G009082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G009082E2AtanReduced = N3.frac (15247918461000775169) (56073857431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt12 : (1 : Int) * 56073857431250000000 ≤ (15247918461000775169 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65909490256756201352 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G009082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (15247918461000775169 : Int) * 8 < (3 : Int) * 56073857431250000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46238224605743798647 rfl
  have hBridge25 : q11EdgeS004G009082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G009082E2AtanIndex]
theorem q11EdgeS004G009082E2AtanRatio_exact : (q11EdgeS004G009082E2AtanReduced - (q11EdgeS004G009082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G009082E2AtanReduced * ((q11EdgeS004G009082E2AtanIndex : Rat) / 4)) = q11EdgeS004G009082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G009082E2AtanReduced = N3.frac (15247918461000775169) (56073857431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G009082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G009082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G009082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G009082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((15247918461000775169 : Int) * 4 - (1 : Int) * 56073857431250000000) * (56073857431250000000 : Int) = (1229454103188275169 : Int) * 56073857431250000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G009082E2AtanReduced - ((q11EdgeS004G009082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (1229454103188275169) (56073857431250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (224295429725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15247918461000775169 : Int) * (1 : Int) * (224295429725000000000 : Int) = (15247918461000775169 : Int) * 56073857431250000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G009082E2AtanReduced * ((q11EdgeS004G009082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (15247918461000775169) (224295429725000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (224295429725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (224295429725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 224295429725000000000 + (15247918461000775169 : Int) * 1) * (224295429725000000000 : Int) = (239543348186000775169 : Int) * 1 * 224295429725000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G009082E2AtanReduced * ((q11EdgeS004G009082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (239543348186000775169) (224295429725000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (224295429725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (239543348186000775169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (239543348186000775169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1229454103188275169 : Int) * 224295429725000000000 * (239543348186000775169 : Int) = (4917816412753100676 : Int) * 56073857431250000000 * (239543348186000775169 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G009082E2AtanReduced - ((q11EdgeS004G009082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082E2AtanReduced * ((q11EdgeS004G009082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4917816412753100676) (239543348186000775169) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G009082E2AtanRatio = N3.frac (4917816412753100676) (239543348186000775169) := rfl
  have hInt35 : (239543348186000775169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (239543348186000775169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4917816412753100676 : Int) * 239543348186000775169 = (4917816412753100676 : Int) * 239543348186000775169 := rfl
  have hBridge38 : ((q11EdgeS004G009082E2AtanReduced - ((q11EdgeS004G009082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082E2AtanReduced * ((q11EdgeS004G009082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G009082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G009082E2AtanDown_exact : rdn q11EdgeS004G009082E2AtanRatio = q11EdgeS004G009082E2AtanDown := by
  have hBridge1 : q11EdgeS004G009082E2AtanRatio = N3.frac (4917816412753100676) (239543348186000775169) := rfl
  have hInt2 : 0 < (239543348186000775169 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (22572934585 : Int) * 239543348186000775169 ≤ (4917816412753100676 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215216899210836656711 rfl
  have hInt4 : (4917816412753100676 : Int) * 1099511627776 < ((22572934585 : Int)+1) * 239543348186000775169 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24326448975164118457 rfl
  have hBridge5 : (rdn q11EdgeS004G009082E2AtanRatio) = N3.frac (22572934585) 1099511627776 := root129_rdn_cert (22572934585 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082E2AtanDown = N3.frac (22572934585) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22572934585 : Int) * 1099511627776 = (22572934585 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G009082E2AtanRatio) = q11EdgeS004G009082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G009082E2AtanUp_exact : rup q11EdgeS004G009082E2AtanRatio = q11EdgeS004G009082E2AtanUp := by
  have hBridge1 : q11EdgeS004G009082E2AtanRatio = N3.frac (4917816412753100676) (239543348186000775169) := rfl
  have hInt2 : 0 < (239543348186000775169 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((22572934586 : Int)-1) * 239543348186000775169 < (4917816412753100676 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215216899210836656710 rfl
  have hInt4 : (4917816412753100676 : Int) * 1099511627776 ≤ (22572934586 : Int) * 239543348186000775169 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24326448975164118458 rfl
  have hBridge5 : (rup q11EdgeS004G009082E2AtanRatio) = N3.frac (22572934586) 1099511627776 := root129_rup_cert (22572934586 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082E2AtanUp = N3.frac (11286467293) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22572934586 : Int) * 549755813888 = (11286467293 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G009082E2AtanRatio) = q11EdgeS004G009082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G009082E2AtanH0 : Rat := ((1789247816706284739413943817637391437849857764137467108971954943310330261329213305310350935651755667298790967984952693996593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G009082E2AtanH1 : Rat := ((493288264788809676024014880302086349339104380678185816367331265515151871141642053277137152634444671 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G009082E2AtanH2 : Rat := ((1224056515284292055583069717522535420867248692940883127993927083661967215893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G009082E2AtanH3 : Rat := ((144641246999842549267859475585723831919166695800799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G009082E2AtanH4 : Rat := ((13293598179378912719667911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G009082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082E2AtanP1 : Rat := ((509537375778689122225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G009082E2AtanP2 : Rat := ((259628337315433048165518067821540988950625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G009082E2AtanP3 : Rat := ((132290341673490064439397415014623374709139237742195605115140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G009082E2AtanP4 : Rat := ((67406873537176284559606721258909840768607306899886173089681213409720948338687890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G009082E2AtanP5 : Rat := ((34346321451578768133350421711428594095214900432108731580505355143222291774094143277397054934018056640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G009082E2AtanP6 : Rat := ((17500734500088742023188582632189774966022214613831757694329821233302087510443678308060998627000056172636006677163613525390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G009082E2AtanH6_exact : hsum (-q11EdgeS004G009082E2AtanDown ^ 2) 6 0 = q11EdgeS004G009082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G009082E2AtanDown = N3.frac (22572934585) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22572934585 : Int) * (22572934585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (509537375778689122225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanDown) = N3.frac (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082E2AtanDown ^ 2) = (q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanDown) := pow_two q11EdgeS004G009082E2AtanDown
  have hBridge8 : (q11EdgeS004G009082E2AtanDown ^ 2) = N3.frac (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082E2AtanDown ^ 2)) = N3.frac (-509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G009082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G009082E2AtanH5_exact : hsum (-q11EdgeS004G009082E2AtanDown ^ 2) 5 1 = q11EdgeS004G009082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G009082E2AtanDown = N3.frac (22572934585) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22572934585 : Int) * (22572934585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (509537375778689122225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanDown) = N3.frac (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082E2AtanDown ^ 2) = (q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanDown) := pow_two q11EdgeS004G009082E2AtanDown
  have hBridge8 : (q11EdgeS004G009082E2AtanDown ^ 2) = N3.frac (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082E2AtanDown ^ 2)) = N3.frac (-509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-509537375778689122225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082E2AtanDown ^ 2)) * q11EdgeS004G009082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082E2AtanDown ^ 2)) * q11EdgeS004G009082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082E2AtanDown ^ 2)) * q11EdgeS004G009082E2AtanH6)) = q11EdgeS004G009082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082E2AtanDown ^ 2) 5 0 q11EdgeS004G009082E2AtanH6 q11EdgeS004G009082E2AtanH5 q11EdgeS004G009082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e02b12b5da2b7669 : q11EdgeS004G009082E2AtanH4 = N3.frac (13293598179378912719667911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G009082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082E2AtanH4_exact : hsum (-q11EdgeS004G009082E2AtanDown ^ 2) 4 2 = q11EdgeS004G009082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G009082E2AtanDown = N3.frac (22572934585) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22572934585 : Int) * (22572934585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (509537375778689122225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanDown) = N3.frac (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082E2AtanDown ^ 2) = (q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanDown) := pow_two q11EdgeS004G009082E2AtanDown
  have hBridge8 : (q11EdgeS004G009082E2AtanDown ^ 2) = N3.frac (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082E2AtanDown ^ 2)) = N3.frac (-509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082E2AtanH4 = N3.frac (13293598179378912719667911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e02b12b5da2b7669
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-509537375778689122225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-509537375778689122225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082E2AtanDown ^ 2)) * q11EdgeS004G009082E2AtanH5) = N3.frac (-509537375778689122225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-509537375778689122225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293598179378912719667911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082E2AtanDown ^ 2)) * q11EdgeS004G009082E2AtanH5)) = N3.frac (13293598179378912719667911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293598179378912719667911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293598179378912719667911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082E2AtanDown ^ 2)) * q11EdgeS004G009082E2AtanH5)) = q11EdgeS004G009082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082E2AtanDown ^ 2) 4 1 q11EdgeS004G009082E2AtanH5 q11EdgeS004G009082E2AtanH4 q11EdgeS004G009082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_36a0fd66bc9aa46f : q11EdgeS004G009082E2AtanH3 = N3.frac (144641246999842549267859475585723831919166695800799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G009082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082E2AtanH3_exact : hsum (-q11EdgeS004G009082E2AtanDown ^ 2) 3 3 = q11EdgeS004G009082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G009082E2AtanDown = N3.frac (22572934585) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22572934585 : Int) * (22572934585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (509537375778689122225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanDown) = N3.frac (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082E2AtanDown ^ 2) = (q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanDown) := pow_two q11EdgeS004G009082E2AtanDown
  have hBridge8 : (q11EdgeS004G009082E2AtanDown ^ 2) = N3.frac (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082E2AtanDown ^ 2)) = N3.frac (-509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082E2AtanH3 = N3.frac (144641246999842549267859475585723831919166695800799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_36a0fd66bc9aa46f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082E2AtanH4 = N3.frac (13293598179378912719667911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e02b12b5da2b7669
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-509537375778689122225 : Int) * (13293598179378912719667911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-6773585130977090615046121884026718110089421975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082E2AtanDown ^ 2)) * q11EdgeS004G009082E2AtanH4) = N3.frac (-6773585130977090615046121884026718110089421975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-6773585130977090615046121884026718110089421975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144641246999842549267859475585723831919166695800799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082E2AtanDown ^ 2)) * q11EdgeS004G009082E2AtanH4)) = N3.frac (144641246999842549267859475585723831919166695800799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144641246999842549267859475585723831919166695800799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144641246999842549267859475585723831919166695800799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082E2AtanDown ^ 2)) * q11EdgeS004G009082E2AtanH4)) = q11EdgeS004G009082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082E2AtanDown ^ 2) 3 2 q11EdgeS004G009082E2AtanH4 q11EdgeS004G009082E2AtanH3 q11EdgeS004G009082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bbdcbdf692b988db : q11EdgeS004G009082E2AtanH2 = N3.frac (1224056515284292055583069717522535420867248692940883127993927083661967215893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G009082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082E2AtanH2_exact : hsum (-q11EdgeS004G009082E2AtanDown ^ 2) 2 4 = q11EdgeS004G009082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G009082E2AtanDown = N3.frac (22572934585) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22572934585 : Int) * (22572934585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (509537375778689122225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanDown) = N3.frac (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082E2AtanDown ^ 2) = (q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanDown) := pow_two q11EdgeS004G009082E2AtanDown
  have hBridge8 : (q11EdgeS004G009082E2AtanDown ^ 2) = N3.frac (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082E2AtanDown ^ 2)) = N3.frac (-509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082E2AtanH2 = N3.frac (1224056515284292055583069717522535420867248692940883127993927083661967215893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bbdcbdf692b988db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082E2AtanH3 = N3.frac (144641246999842549267859475585723831919166695800799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_36a0fd66bc9aa46f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-509537375778689122225 : Int) * (144641246999842549267859475585723831919166695800799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-73700121425656963631090098461422120239529518784161996869202766763657775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082E2AtanDown ^ 2)) * q11EdgeS004G009082E2AtanH3) = N3.frac (-73700121425656963631090098461422120239529518784161996869202766763657775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-73700121425656963631090098461422120239529518784161996869202766763657775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224056515284292055583069717522535420867248692940883127993927083661967215893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082E2AtanDown ^ 2)) * q11EdgeS004G009082E2AtanH3)) = N3.frac (1224056515284292055583069717522535420867248692940883127993927083661967215893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224056515284292055583069717522535420867248692940883127993927083661967215893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224056515284292055583069717522535420867248692940883127993927083661967215893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082E2AtanDown ^ 2)) * q11EdgeS004G009082E2AtanH3)) = q11EdgeS004G009082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082E2AtanDown ^ 2) 2 3 q11EdgeS004G009082E2AtanH3 q11EdgeS004G009082E2AtanH2 q11EdgeS004G009082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f1c8b8b9d83585af : q11EdgeS004G009082E2AtanH1 = N3.frac (493288264788809676024014880302086349339104380678185816367331265515151871141642053277137152634444671) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G009082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082E2AtanH1_exact : hsum (-q11EdgeS004G009082E2AtanDown ^ 2) 1 5 = q11EdgeS004G009082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G009082E2AtanDown = N3.frac (22572934585) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22572934585 : Int) * (22572934585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (509537375778689122225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanDown) = N3.frac (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082E2AtanDown ^ 2) = (q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanDown) := pow_two q11EdgeS004G009082E2AtanDown
  have hBridge8 : (q11EdgeS004G009082E2AtanDown ^ 2) = N3.frac (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082E2AtanDown ^ 2)) = N3.frac (-509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082E2AtanH1 = N3.frac (493288264788809676024014880302086349339104380678185816367331265515151871141642053277137152634444671) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f1c8b8b9d83585af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082E2AtanH2 = N3.frac (1224056515284292055583069717522535420867248692940883127993927083661967215893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bbdcbdf692b988db
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-509537375778689122225 : Int) * (1224056515284292055583069717522535420867248692940883127993927083661967215893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-124740508920553009235133823080189134120363986200973490435345891780885513685913778167089447904385 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082E2AtanDown ^ 2)) * q11EdgeS004G009082E2AtanH2) = N3.frac (-124740508920553009235133823080189134120363986200973490435345891780885513685913778167089447904385) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-124740508920553009235133823080189134120363986200973490435345891780885513685913778167089447904385 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493288264788809676024014880302086349339104380678185816367331265515151871141642053277137152634444671 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082E2AtanDown ^ 2)) * q11EdgeS004G009082E2AtanH2)) = N3.frac (493288264788809676024014880302086349339104380678185816367331265515151871141642053277137152634444671) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493288264788809676024014880302086349339104380678185816367331265515151871141642053277137152634444671 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493288264788809676024014880302086349339104380678185816367331265515151871141642053277137152634444671 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082E2AtanDown ^ 2)) * q11EdgeS004G009082E2AtanH2)) = q11EdgeS004G009082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082E2AtanDown ^ 2) 1 4 q11EdgeS004G009082E2AtanH2 q11EdgeS004G009082E2AtanH1 q11EdgeS004G009082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c85dfeee9eee1dd8 : q11EdgeS004G009082E2AtanH0 = N3.frac (1789247816706284739413943817637391437849857764137467108971954943310330261329213305310350935651755667298790967984952693996593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G009082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082E2AtanH0_exact : hsum (-q11EdgeS004G009082E2AtanDown ^ 2) 0 6 = q11EdgeS004G009082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G009082E2AtanDown = N3.frac (22572934585) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22572934585 : Int) * (22572934585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (509537375778689122225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanDown) = N3.frac (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082E2AtanDown ^ 2) = (q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanDown) := pow_two q11EdgeS004G009082E2AtanDown
  have hBridge8 : (q11EdgeS004G009082E2AtanDown ^ 2) = N3.frac (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082E2AtanDown ^ 2)) = N3.frac (-509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082E2AtanH0 = N3.frac (1789247816706284739413943817637391437849857764137467108971954943310330261329213305310350935651755667298790967984952693996593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c85dfeee9eee1dd8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082E2AtanH1 = N3.frac (493288264788809676024014880302086349339104380678185816367331265515151871141642053277137152634444671) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f1c8b8b9d83585af
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-509537375778689122225 : Int) * (493288264788809676024014880302086349339104380678185816367331265515151871141642053277137152634444671 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-251348807942913217608168560695791060628350293184785419691990772338540728457642567993294171379849886289930192161318912975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082E2AtanDown ^ 2)) * q11EdgeS004G009082E2AtanH1) = N3.frac (-251348807942913217608168560695791060628350293184785419691990772338540728457642567993294171379849886289930192161318912975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-251348807942913217608168560695791060628350293184785419691990772338540728457642567993294171379849886289930192161318912975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789247816706284739413943817637391437849857764137467108971954943310330261329213305310350935651755667298790967984952693996593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082E2AtanDown ^ 2)) * q11EdgeS004G009082E2AtanH1)) = N3.frac (1789247816706284739413943817637391437849857764137467108971954943310330261329213305310350935651755667298790967984952693996593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789247816706284739413943817637391437849857764137467108971954943310330261329213305310350935651755667298790967984952693996593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789247816706284739413943817637391437849857764137467108971954943310330261329213305310350935651755667298790967984952693996593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082E2AtanDown ^ 2)) * q11EdgeS004G009082E2AtanH1)) = q11EdgeS004G009082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082E2AtanDown ^ 2) 0 5 q11EdgeS004G009082E2AtanH1 q11EdgeS004G009082E2AtanH0 q11EdgeS004G009082E2AtanH1_exact hBridge33
theorem q11EdgeS004G009082E2AtanP0_exact : (q11EdgeS004G009082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G009082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G009082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f0741dedd2239348 : q11EdgeS004G009082E2AtanP1 = N3.frac (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G009082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082E2AtanP1_exact : (q11EdgeS004G009082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G009082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G009082E2AtanP1 = N3.frac (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f0741dedd2239348
  have hBridge2 : q11EdgeS004G009082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082E2AtanDown = N3.frac (22572934585) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22572934585 : Int) * (22572934585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (509537375778689122225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanDown) = N3.frac (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082E2AtanDown ^ 2) = (q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanDown) := pow_two q11EdgeS004G009082E2AtanDown
  have hBridge10 : (q11EdgeS004G009082E2AtanDown ^ 2) = N3.frac (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (509537375778689122225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (509537375778689122225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082E2AtanP0 * (q11EdgeS004G009082E2AtanDown ^ 2)) = N3.frac (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (509537375778689122225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (509537375778689122225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082E2AtanP0 * (q11EdgeS004G009082E2AtanDown ^ 2)) = q11EdgeS004G009082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082E2AtanDown ^ 2) 0 q11EdgeS004G009082E2AtanP0 q11EdgeS004G009082E2AtanP1 q11EdgeS004G009082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_32b380ea522840a6 : q11EdgeS004G009082E2AtanP2 = N3.frac (259628337315433048165518067821540988950625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G009082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082E2AtanP2_exact : (q11EdgeS004G009082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G009082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G009082E2AtanP2 = N3.frac (259628337315433048165518067821540988950625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_32b380ea522840a6
  have hBridge2 : q11EdgeS004G009082E2AtanP1 = N3.frac (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f0741dedd2239348
  have hBridge3 : q11EdgeS004G009082E2AtanDown = N3.frac (22572934585) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22572934585 : Int) * (22572934585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (509537375778689122225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanDown) = N3.frac (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082E2AtanDown ^ 2) = (q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanDown) := pow_two q11EdgeS004G009082E2AtanDown
  have hBridge10 : (q11EdgeS004G009082E2AtanDown ^ 2) = N3.frac (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (509537375778689122225 : Int) * (509537375778689122225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (259628337315433048165518067821540988950625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082E2AtanP1 * (q11EdgeS004G009082E2AtanDown ^ 2)) = N3.frac (259628337315433048165518067821540988950625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (259628337315433048165518067821540988950625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (259628337315433048165518067821540988950625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082E2AtanP1 * (q11EdgeS004G009082E2AtanDown ^ 2)) = q11EdgeS004G009082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082E2AtanDown ^ 2) 1 q11EdgeS004G009082E2AtanP1 q11EdgeS004G009082E2AtanP2 q11EdgeS004G009082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0127f546df0775c0 : q11EdgeS004G009082E2AtanP3 = N3.frac (132290341673490064439397415014623374709139237742195605115140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G009082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082E2AtanP3_exact : (q11EdgeS004G009082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G009082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G009082E2AtanP3 = N3.frac (132290341673490064439397415014623374709139237742195605115140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0127f546df0775c0
  have hBridge2 : q11EdgeS004G009082E2AtanP2 = N3.frac (259628337315433048165518067821540988950625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_32b380ea522840a6
  have hBridge3 : q11EdgeS004G009082E2AtanDown = N3.frac (22572934585) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22572934585 : Int) * (22572934585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (509537375778689122225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanDown) = N3.frac (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082E2AtanDown ^ 2) = (q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanDown) := pow_two q11EdgeS004G009082E2AtanDown
  have hBridge10 : (q11EdgeS004G009082E2AtanDown ^ 2) = N3.frac (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (259628337315433048165518067821540988950625 : Int) * (509537375778689122225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (132290341673490064439397415014623374709139237742195605115140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082E2AtanP2 * (q11EdgeS004G009082E2AtanDown ^ 2)) = N3.frac (132290341673490064439397415014623374709139237742195605115140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (132290341673490064439397415014623374709139237742195605115140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (132290341673490064439397415014623374709139237742195605115140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082E2AtanP2 * (q11EdgeS004G009082E2AtanDown ^ 2)) = q11EdgeS004G009082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082E2AtanDown ^ 2) 2 q11EdgeS004G009082E2AtanP2 q11EdgeS004G009082E2AtanP3 q11EdgeS004G009082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_77a97bb013b61872 : q11EdgeS004G009082E2AtanP4 = N3.frac (67406873537176284559606721258909840768607306899886173089681213409720948338687890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G009082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082E2AtanP4_exact : (q11EdgeS004G009082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G009082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G009082E2AtanP4 = N3.frac (67406873537176284559606721258909840768607306899886173089681213409720948338687890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_77a97bb013b61872
  have hBridge2 : q11EdgeS004G009082E2AtanP3 = N3.frac (132290341673490064439397415014623374709139237742195605115140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0127f546df0775c0
  have hBridge3 : q11EdgeS004G009082E2AtanDown = N3.frac (22572934585) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22572934585 : Int) * (22572934585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (509537375778689122225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanDown) = N3.frac (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082E2AtanDown ^ 2) = (q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanDown) := pow_two q11EdgeS004G009082E2AtanDown
  have hBridge10 : (q11EdgeS004G009082E2AtanDown ^ 2) = N3.frac (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (132290341673490064439397415014623374709139237742195605115140625 : Int) * (509537375778689122225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (67406873537176284559606721258909840768607306899886173089681213409720948338687890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082E2AtanP3 * (q11EdgeS004G009082E2AtanDown ^ 2)) = N3.frac (67406873537176284559606721258909840768607306899886173089681213409720948338687890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67406873537176284559606721258909840768607306899886173089681213409720948338687890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (67406873537176284559606721258909840768607306899886173089681213409720948338687890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082E2AtanP3 * (q11EdgeS004G009082E2AtanDown ^ 2)) = q11EdgeS004G009082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082E2AtanDown ^ 2) 3 q11EdgeS004G009082E2AtanP3 q11EdgeS004G009082E2AtanP4 q11EdgeS004G009082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6882c3ba6195ed63 : q11EdgeS004G009082E2AtanP5 = N3.frac (34346321451578768133350421711428594095214900432108731580505355143222291774094143277397054934018056640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G009082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082E2AtanP5_exact : (q11EdgeS004G009082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G009082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G009082E2AtanP5 = N3.frac (34346321451578768133350421711428594095214900432108731580505355143222291774094143277397054934018056640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6882c3ba6195ed63
  have hBridge2 : q11EdgeS004G009082E2AtanP4 = N3.frac (67406873537176284559606721258909840768607306899886173089681213409720948338687890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_77a97bb013b61872
  have hBridge3 : q11EdgeS004G009082E2AtanDown = N3.frac (22572934585) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22572934585 : Int) * (22572934585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (509537375778689122225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanDown) = N3.frac (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082E2AtanDown ^ 2) = (q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanDown) := pow_two q11EdgeS004G009082E2AtanDown
  have hBridge10 : (q11EdgeS004G009082E2AtanDown ^ 2) = N3.frac (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67406873537176284559606721258909840768607306899886173089681213409720948338687890625 : Int) * (509537375778689122225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (34346321451578768133350421711428594095214900432108731580505355143222291774094143277397054934018056640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082E2AtanP4 * (q11EdgeS004G009082E2AtanDown ^ 2)) = N3.frac (34346321451578768133350421711428594095214900432108731580505355143222291774094143277397054934018056640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34346321451578768133350421711428594095214900432108731580505355143222291774094143277397054934018056640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (34346321451578768133350421711428594095214900432108731580505355143222291774094143277397054934018056640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082E2AtanP4 * (q11EdgeS004G009082E2AtanDown ^ 2)) = q11EdgeS004G009082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082E2AtanDown ^ 2) 4 q11EdgeS004G009082E2AtanP4 q11EdgeS004G009082E2AtanP5 q11EdgeS004G009082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ac3d3af5b412dc11 : q11EdgeS004G009082E2AtanP6 = N3.frac (17500734500088742023188582632189774966022214613831757694329821233302087510443678308060998627000056172636006677163613525390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G009082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082E2AtanP6_exact : (q11EdgeS004G009082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G009082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G009082E2AtanP6 = N3.frac (17500734500088742023188582632189774966022214613831757694329821233302087510443678308060998627000056172636006677163613525390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ac3d3af5b412dc11
  have hBridge2 : q11EdgeS004G009082E2AtanP5 = N3.frac (34346321451578768133350421711428594095214900432108731580505355143222291774094143277397054934018056640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6882c3ba6195ed63
  have hBridge3 : q11EdgeS004G009082E2AtanDown = N3.frac (22572934585) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22572934585 : Int) * (22572934585 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (509537375778689122225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanDown) = N3.frac (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082E2AtanDown ^ 2) = (q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanDown) := pow_two q11EdgeS004G009082E2AtanDown
  have hBridge10 : (q11EdgeS004G009082E2AtanDown ^ 2) = N3.frac (509537375778689122225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34346321451578768133350421711428594095214900432108731580505355143222291774094143277397054934018056640625 : Int) * (509537375778689122225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (17500734500088742023188582632189774966022214613831757694329821233302087510443678308060998627000056172636006677163613525390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082E2AtanP5 * (q11EdgeS004G009082E2AtanDown ^ 2)) = N3.frac (17500734500088742023188582632189774966022214613831757694329821233302087510443678308060998627000056172636006677163613525390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17500734500088742023188582632189774966022214613831757694329821233302087510443678308060998627000056172636006677163613525390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (17500734500088742023188582632189774966022214613831757694329821233302087510443678308060998627000056172636006677163613525390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082E2AtanP5 * (q11EdgeS004G009082E2AtanDown ^ 2)) = q11EdgeS004G009082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082E2AtanDown ^ 2) 5 q11EdgeS004G009082E2AtanP5 q11EdgeS004G009082E2AtanP6 q11EdgeS004G009082E2AtanP5_exact hBridge19
def q11EdgeS004G009082E2AtanSeries : QI := ⟨((634748267825953473714400511437316098734461746724077586989803179887300982864378639492824233110633380893580511946988608801636763904406563190012399776627991066515 : Rat) / (9009 * 2 ^ 520)), ((634748267854077306404744814957826006986301127702987855308252756592106037363088346475289605436552444823597168253840596880837382101466237124478005186122769418349 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G009082E2AtanShifted : QI := ⟨((3914879006616983710126074592407426014056243198954189013470870138368138452720043612097011827929789676870883057470628915877098774853188206509608582685340685157037233515180628399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3914879006630394198613408493641397882177443438745026558776517949935347740807861962071771850505715764871938200879199697663536324762010039635925624749713809086986745720721598033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G009082E2AtanPositive : QI := ⟨((3914879006616983710126074592407426014056243198954189013470870138368138452720043612097011827929789676870883057470628915877098774853188206509608582685340685157037233515180628399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3914879006630394198613408493641397882177443438745026558776517949935347740807861962071771850505715764871938200879199697663536324762010039635925624749713809086986745720721598033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G009082E2AtanValue : QI := ⟨((291926652709 : Rat) / 1099511627776), ((291926652711 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bcb4fe77c034d856 : q11EdgeS004G009082E2AtanSeries.lo = N3.frac (634748267825953473714400511437316098734461746724077586989803179887300982864378639492824233110633380893580511946988608801636763904406563190012399776627991066515) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f3421717240d4b7 : q11EdgeS004G009082E2AtanSeries.hi = N3.frac (634748267854077306404744814957826006986301127702987855308252756592106037363088346475289605436552444823597168253840596880837382101466237124478005186122769418349) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082E2AtanSeries_exact : atser q11EdgeS004G009082E2AtanRatio = q11EdgeS004G009082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G009082E2AtanRatio q11EdgeS004G009082E2AtanDown q11EdgeS004G009082E2AtanUp q11EdgeS004G009082E2AtanH0 q11EdgeS004G009082E2AtanP6 q11EdgeS004G009082E2AtanSeries
    q11EdgeS004G009082E2AtanDown_exact q11EdgeS004G009082E2AtanUp_exact q11EdgeS004G009082E2AtanH0_exact q11EdgeS004G009082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082E2AtanDown = N3.frac (22572934585) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G009082E2AtanUp = N3.frac (11286467293) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G009082E2AtanH0 = N3.frac (1789247816706284739413943817637391437849857764137467108971954943310330261329213305310350935651755667298790967984952693996593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c85dfeee9eee1dd8
  have hBridge7 : q11EdgeS004G009082E2AtanP6 = N3.frac (17500734500088742023188582632189774966022214613831757694329821233302087510443678308060998627000056172636006677163613525390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ac3d3af5b412dc11
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (22572934585 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22572934585 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G009082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (22572934585 : Int) * (1789247816706284739413943817637391437849857764137467108971954943310330261329213305310350935651755667298790967984952693996593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (40388573922865035581174725032394006176623932361429403998413005534911468343730287090282184793860625018338632169913166425904616001868905 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanH0) = N3.frac (40388573922865035581174725032394006176623932361429403998413005534911468343730287090282184793860625018338632169913166425904616001868905) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22572934585 : Int) * (17500734500088742023188582632189774966022214613831757694329821233302087510443678308060998627000056172636006677163613525390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (395042935059955850384376428875286905613890048134855302629677480114072044917190654774644400197047082776238045739237461450863814697265625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanP6) = N3.frac (395042935059955850384376428875286905613890048134855302629677480114072044917190654774644400197047082776238045739237461450863814697265625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (395042935059955850384376428875286905613890048134855302629677480114072044917190654774644400197047082776238045739237461450863814697265625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (395042935059955850384376428875286905613890048134855302629677480114072044917190654774644400197047082776238045739237461450863814697265625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanP6) / (13 : Rat)) = N3.frac (395042935059955850384376428875286905613890048134855302629677480114072044917190654774644400197047082776238045739237461450863814697265625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((40388573922865035581174725032394006176623932361429403998413005534911468343730287090282184793860625018338632169913166425904616001868905 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (395042935059955850384376428875286905613890048134855302629677480114072044917190654774644400197047082776238045739237461450863814697265625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (634748267825953473714400511437316098734461746724077586989803179887300982864378639492824233110633380893580511946988608801636763904406563190012399776627991066515 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanH0) - ((q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanP6) / (13 : Rat))) = N3.frac (634748267825953473714400511437316098734461746724077586989803179887300982864378639492824233110633380893580511946988608801636763904406563190012399776627991066515) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((40388573922865035581174725032394006176623932361429403998413005534911468343730287090282184793860625018338632169913166425904616001868905 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (395042935059955850384376428875286905613890048134855302629677480114072044917190654774644400197047082776238045739237461450863814697265625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (634748267825953473714948040945309197543094492454498734640984031494015892313823372480262336964888607141098169085661716058364629835801146311583297023798401222765 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanH0) + ((q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanP6) / (13 : Rat))) = N3.frac (634748267825953473714948040945309197543094492454498734640984031494015892313823372480262336964888607141098169085661716058364629835801146311583297023798401222765) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11286467293 : Int) * 1099511627776 - (22572934585 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G009082E2AtanUp - q11EdgeS004G009082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((634748267825953473714948040945309197543094492454498734640984031494015892313823372480262336964888607141098169085661716058364629835801146311583297023798401222765 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (634748267854077306404744814957826006986301127702987855308252756592106037363088346475289605436552444823597168253840596880837382101466237124478005186122769418349 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanH0) + ((q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G009082E2AtanUp - q11EdgeS004G009082E2AtanDown)) = N3.frac (634748267854077306404744814957826006986301127702987855308252756592106037363088346475289605436552444823597168253840596880837382101466237124478005186122769418349) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G009082E2AtanSeries.lo = N3.frac (634748267825953473714400511437316098734461746724077586989803179887300982864378639492824233110633380893580511946988608801636763904406563190012399776627991066515) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcb4fe77c034d856
  have hBridge52 : q11EdgeS004G009082E2AtanSeries.hi = N3.frac (634748267854077306404744814957826006986301127702987855308252756592106037363088346475289605436552444823597168253840596880837382101466237124478005186122769418349) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f3421717240d4b7
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (634748267825953473714400511437316098734461746724077586989803179887300982864378639492824233110633380893580511946988608801636763904406563190012399776627991066515 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (634748267825953473714400511437316098734461746724077586989803179887300982864378639492824233110633380893580511946988608801636763904406563190012399776627991066515 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanH0) - ((q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanP6) / (13 : Rat))) = q11EdgeS004G009082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (634748267854077306404744814957826006986301127702987855308252756592106037363088346475289605436552444823597168253840596880837382101466237124478005186122769418349 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (634748267854077306404744814957826006986301127702987855308252756592106037363088346475289605436552444823597168253840596880837382101466237124478005186122769418349 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanH0) + ((q11EdgeS004G009082E2AtanDown * q11EdgeS004G009082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G009082E2AtanUp - q11EdgeS004G009082E2AtanDown)) = q11EdgeS004G009082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_82caffddecf5ea30 : q11EdgeS004G009082E2AtanShifted.lo = N3.frac (3914879006616983710126074592407426014056243198954189013470870138368138452720043612097011827929789676870883057470628915877098774853188206509608582685340685157037233515180628399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_64a1abfa5a23e8d4 : q11EdgeS004G009082E2AtanShifted.hi = N3.frac (3914879006630394198613408493641397882177443438745026558776517949935347740807861962071771850505715764871938200879199697663536324762010039635925624749713809086986745720721598033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082E2AtanShifted_exact : atanS q11EdgeS004G009082E2AtanReduced = q11EdgeS004G009082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G009082E2AtanReduced q11EdgeS004G009082E2AtanRatio q11EdgeS004G009082E2AtanIndex q11EdgeS004G009082E2AtanSeries q11EdgeS004G009082E2AtanShifted
    q11EdgeS004G009082E2AtanIndex_exact q11EdgeS004G009082E2AtanRatio_exact q11EdgeS004G009082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G009082E2AtanSeries.lo = N3.frac (634748267825953473714400511437316098734461746724077586989803179887300982864378639492824233110633380893580511946988608801636763904406563190012399776627991066515) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcb4fe77c034d856
  have hBridge9 : q11EdgeS004G009082E2AtanSeries.hi = N3.frac (634748267854077306404744814957826006986301127702987855308252756592106037363088346475289605436552444823597168253840596880837382101466237124478005186122769418349) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f3421717240d4b7
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (634748267825953473714400511437316098734461746724077586989803179887300982864378639492824233110633380893580511946988608801636763904406563190012399776627991066515 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3914879006616983710126074592407426014056243198954189013470870138368138452720043612097011827929789676870883057470628915877098774853188206509608582685340685157037233515180628399 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G009082E2AtanSeries.lo) = N3.frac (3914879006616983710126074592407426014056243198954189013470870138368138452720043612097011827929789676870883057470628915877098774853188206509608582685340685157037233515180628399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (634748267854077306404744814957826006986301127702987855308252756592106037363088346475289605436552444823597168253840596880837382101466237124478005186122769418349 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3914879006630394198613408493641397882177443438745026558776517949935347740807861962071771850505715764871938200879199697663536324762010039635925624749713809086986745720721598033 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G009082E2AtanSeries.hi) = N3.frac (3914879006630394198613408493641397882177443438745026558776517949935347740807861962071771850505715764871938200879199697663536324762010039635925624749713809086986745720721598033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G009082E2AtanShifted.lo = N3.frac (3914879006616983710126074592407426014056243198954189013470870138368138452720043612097011827929789676870883057470628915877098774853188206509608582685340685157037233515180628399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82caffddecf5ea30
  have hBridge21 : q11EdgeS004G009082E2AtanShifted.hi = N3.frac (3914879006630394198613408493641397882177443438745026558776517949935347740807861962071771850505715764871938200879199697663536324762010039635925624749713809086986745720721598033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_64a1abfa5a23e8d4
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3914879006616983710126074592407426014056243198954189013470870138368138452720043612097011827929789676870883057470628915877098774853188206509608582685340685157037233515180628399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3914879006616983710126074592407426014056243198954189013470870138368138452720043612097011827929789676870883057470628915877098774853188206509608582685340685157037233515180628399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G009082E2AtanSeries.lo) = q11EdgeS004G009082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3914879006630394198613408493641397882177443438745026558776517949935347740807861962071771850505715764871938200879199697663536324762010039635925624749713809086986745720721598033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3914879006630394198613408493641397882177443438745026558776517949935347740807861962071771850505715764871938200879199697663536324762010039635925624749713809086986745720721598033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G009082E2AtanSeries.hi) = q11EdgeS004G009082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G009082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3ca865c66e31c7c3 : q11EdgeS004G009082E2AtanPositive.lo = N3.frac (3914879006616983710126074592407426014056243198954189013470870138368138452720043612097011827929789676870883057470628915877098774853188206509608582685340685157037233515180628399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_11a5b8b1e4980f84 : q11EdgeS004G009082E2AtanPositive.hi = N3.frac (3914879006630394198613408493641397882177443438745026558776517949935347740807861962071771850505715764871938200879199697663536324762010039635925624749713809086986745720721598033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082E2AtanPositive_exact : atanP q11EdgeS004G009082E2AtanMagnitude = q11EdgeS004G009082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G009082E2AtanMagnitude q11EdgeS004G009082E2AtanReduced q11EdgeS004G009082E2AtanShifted q11EdgeS004G009082E2AtanPositive
    q11EdgeS004G009082E2AtanReduced_exact q11EdgeS004G009082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082E2AtanMagnitude = N3.frac (15247918461000775169) (56073857431250000000) := rfl
  have hInt5 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (15247918461000775169 : Int) * 1 ≤ (1 : Int) * 56073857431250000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40825938970249224831 rfl
  have hBridge8 : q11EdgeS004G009082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082E2AtanShifted.lo = N3.frac (3914879006616983710126074592407426014056243198954189013470870138368138452720043612097011827929789676870883057470628915877098774853188206509608582685340685157037233515180628399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82caffddecf5ea30
  have hBridge10 : q11EdgeS004G009082E2AtanShifted.hi = N3.frac (3914879006630394198613408493641397882177443438745026558776517949935347740807861962071771850505715764871938200879199697663536324762010039635925624749713809086986745720721598033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_64a1abfa5a23e8d4
  have hBridge11 : q11EdgeS004G009082E2AtanPositive.lo = N3.frac (3914879006616983710126074592407426014056243198954189013470870138368138452720043612097011827929789676870883057470628915877098774853188206509608582685340685157037233515180628399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ca865c66e31c7c3
  have hBridge12 : q11EdgeS004G009082E2AtanPositive.hi = N3.frac (3914879006630394198613408493641397882177443438745026558776517949935347740807861962071771850505715764871938200879199697663536324762010039635925624749713809086986745720721598033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11a5b8b1e4980f84
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (3914879006616983710126074592407426014056243198954189013470870138368138452720043612097011827929789676870883057470628915877098774853188206509608582685340685157037233515180628399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3914879006616983710126074592407426014056243198954189013470870138368138452720043612097011827929789676870883057470628915877098774853188206509608582685340685157037233515180628399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G009082E2AtanShifted.lo = q11EdgeS004G009082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (3914879006630394198613408493641397882177443438745026558776517949935347740807861962071771850505715764871938200879199697663536324762010039635925624749713809086986745720721598033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3914879006630394198613408493641397882177443438745026558776517949935347740807861962071771850505715764871938200879199697663536324762010039635925624749713809086986745720721598033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G009082E2AtanShifted.hi = q11EdgeS004G009082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G009082E2AtanValue_exact : atanI q11EdgeS004G009082E2AtanArgument = q11EdgeS004G009082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G009082E2AtanArgument q11EdgeS004G009082E2AtanMagnitude q11EdgeS004G009082E2AtanPositive q11EdgeS004G009082E2AtanValue
    q11EdgeS004G009082E2AtanMagnitude_exact q11EdgeS004G009082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082E2AtanArgument = N3.frac (15247918461000775169) (56073857431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt7 : (0 : Int) * 56073857431250000000 ≤ (15247918461000775169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15247918461000775169 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G009082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082E2AtanPositive.lo = N3.frac (3914879006616983710126074592407426014056243198954189013470870138368138452720043612097011827929789676870883057470628915877098774853188206509608582685340685157037233515180628399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ca865c66e31c7c3
  have hBridge10 : q11EdgeS004G009082E2AtanPositive.hi = N3.frac (3914879006630394198613408493641397882177443438745026558776517949935347740807861962071771850505715764871938200879199697663536324762010039635925624749713809086986745720721598033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11a5b8b1e4980f84
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (291926652709 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (3914879006616983710126074592407426014056243198954189013470870138368138452720043612097011827929789676870883057470628915877098774853188206509608582685340685157037233515180628399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2357433056764380716572717990520863417761237665635903443727303696451216387163133540345600026917008777067070182016197192609109099814702785826512238749914675716075137647062810624 rfl
  have hInt13 : (3914879006616983710126074592407426014056243198954189013470870138368138452720043612097011827929789676870883057470628915877098774853188206509608582685340685157037233515180628399 : Int) * 1099511627776 < ((291926652709 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12387554936503790336901694998839056963398626430765081900500182271137818298741722992126090103965026498819098886636397147251910032296237967182206113776429516283924862352937189375 rfl
  have hBridge14 : (rdn q11EdgeS004G009082E2AtanPositive.lo) = N3.frac (291926652709) 1099511627776 := root129_rdn_cert (291926652709 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((291926652711 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (3914879006630394198613408493641397882177443438745026558776517949935347740807861962071771850505715764871938200879199697663536324762010039635925624749713809086986745720721598033 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2357433089476015367291128748893421543866688778623890841934223699965462118609117945300911464738936235875678425082446553166024090788851976866150755468536846327606546583789764607 rfl
  have hInt17 : (3914879006630394198613408493641397882177443438745026558776517949935347740807861962071771850505715764871938200879199697663536324762010039635925624749713809086986745720721598033 : Int) * 1099511627776 ≤ (291926652711 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12387554903792155686183284240466498837293175317777094502293262267623572567295738587170778666143099040010490643570147786694995041322088776142567597057807345672393453416210235392 rfl
  have hBridge18 : (rup q11EdgeS004G009082E2AtanPositive.hi) = N3.frac (291926652711) 1099511627776 := root129_rup_cert (291926652711 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G009082E2AtanValue.lo = N3.frac (291926652709) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G009082E2AtanValue.hi = N3.frac (291926652711) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (291926652709 : Int) * 1099511627776 = (291926652709 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G009082E2AtanPositive.lo) = q11EdgeS004G009082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (291926652711 : Int) * 1099511627776 = (291926652711 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G009082E2AtanPositive.hi) = q11EdgeS004G009082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G009082E2 : EV := ⟨⟨((-20189016421 : Rat) / 274877906944), ((-80756065681 : Rat) / 1099511627776)⟩, ⟨((-428454145347 : Rat) / 1099511627776), ((-214227072673 : Rat) / 549755813888)⟩, ⟨((291926652709 : Rat) / 1099511627776), ((291926652711 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G009082E2AtU_exact : edge q11EdgeS004G009082E2U q11EdgeS004G009082Y = q11EdgeS004G009082E2 := by
  refine q11Edge082_exact q11EdgeS004G009082E2U q11EdgeS004G009082Y q11EdgeS004G009082E2LogArgument q11EdgeS004G009082E2AtanArgument q11EdgeS004G009082E2LogValue q11EdgeS004G009082E2AtanValue q11EdgeS004G009082E2
    q11EdgeS004G009082E2LogArgument_exact q11EdgeS004G009082E2AtanArgument_exact q11EdgeS004G009082E2LogValue_exact q11EdgeS004G009082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082E2U = N3.frac (15247918461000775169) (85799672839270405000) := rfl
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
  have hInt18 : (0 : Int) * 85799672839270405000 ≤ (15247918461000775169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15247918461000775169 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G009082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17159934567854081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17159934567854080 rfl
  have hInt22 : (0 : Int) * 17159934567854081 ≤ (11214771486250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11214771486250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G009082E2LogValue.lo = N3.frac (-428454145347) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G009082E2LogValue.hi = N3.frac (-214227072673) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-428454145347 : Int) * (1099511627776 : Int) = (-428454145347 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082E2LogValue.lo) = N3.frac (-428454145347) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-214227072673 : Int) * (549755813888 : Int) = (-214227072673 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082E2LogValue.hi) = N3.frac (-214227072673) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G009082E2AtanValue.lo = N3.frac (291926652709) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G009082E2AtanValue.hi = N3.frac (291926652711) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-428454145347 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1527965773123 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1527965773123) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (94337737946154458617772769280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15247918461000775169 : Int) * (-1527965773123 : Int) * (94337737946154458617772769280000 : Int) = (-23298297519779513755403385982787 : Int) * 85799672839270405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082E2LogValue.lo) - (1 : Rat))) = N3.frac (-23298297519779513755403385982787) (94337737946154458617772769280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11214771486250000 : Int) * (291926652709 : Int) * (1179221724326930732722159616 : Int) = (204618168804831219921953125 : Int) * 17159934567854081 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G009082Y * q11EdgeS004G009082E2AtanValue.lo) = N3.frac (204618168804831219921953125) (1179221724326930732722159616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (94337737946154458617772769280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (94337737946154458617772769280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-23298297519779513755403385982787 : Int) * 1179221724326930732722159616 + (204618168804831219921953125 : Int) * 94337737946154458617772769280000) * (94337737946154458617772769280000 : Int) = (-6928844015393016161647135982787 : Int) * 94337737946154458617772769280000 * 1179221724326930732722159616 := rfl
  have hBridge57 : ((q11EdgeS004G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082E2AtanValue.lo)) = N3.frac (-6928844015393016161647135982787) (94337737946154458617772769280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-214227072673 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-763982886561 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082E2LogValue.hi) - (1 : Rat)) = N3.frac (-763982886561) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (47168868973077229308886384640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (15247918461000775169 : Int) * (-763982886561 : Int) * (47168868973077229308886384640000 : Int) = (-11649148759882132918471192603809 : Int) * 85799672839270405000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082E2LogValue.hi) - (1 : Rat))) = N3.frac (-11649148759882132918471192603809) (47168868973077229308886384640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11214771486250000 : Int) * (291926652711 : Int) * (1179221724326930732722159616 : Int) = (204618168806233066357734375 : Int) * 17159934567854081 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G009082Y * q11EdgeS004G009082E2AtanValue.hi) = N3.frac (204618168806233066357734375) (1179221724326930732722159616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (47168868973077229308886384640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (47168868973077229308886384640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-11649148759882132918471192603809 : Int) * 1179221724326930732722159616 + (204618168806233066357734375 : Int) * 47168868973077229308886384640000) * (47168868973077229308886384640000 : Int) = (-3464422007632810264161817603809 : Int) * 47168868973077229308886384640000 * 1179221724326930732722159616 := rfl
  have hBridge77 : ((q11EdgeS004G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082E2AtanValue.hi)) = N3.frac (-3464422007632810264161817603809) (47168868973077229308886384640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (94337737946154458617772769280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-80756065684 : Int) * 94337737946154458617772769280000 ≤ (-6928844015393016161647135982787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88857515071399579999701500428288 rfl
  have hInt80 : (-6928844015393016161647135982787 : Int) * 1099511627776 < ((-80756065684 : Int)+1) * 94337737946154458617772769280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5480222874754878618071268851711 rfl
  have hBridge81 : (rdn ((q11EdgeS004G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082E2AtanValue.lo))) = N3.frac (-80756065684) 1099511627776 := root129_rdn_cert (-80756065684 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (47168868973077229308886384640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-80756065681 : Int)-1) * 47168868973077229308886384640000 < (-3464422007632810264161817603809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20127509673083714432510476681215 rfl
  have hInt84 : (-3464422007632810264161817603809 : Int) * 1099511627776 ≤ (-80756065681 : Int) * 47168868973077229308886384640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27041359299993514876375907958784 rfl
  have hBridge85 : (rup ((q11EdgeS004G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082E2AtanValue.hi))) = N3.frac (-80756065681) 1099511627776 := root129_rup_cert (-80756065681 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G009082E2.g.lo = N3.frac (-20189016421) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-80756065684 : Int) * 274877906944 = (-20189016421 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082E2AtanValue.lo))) = q11EdgeS004G009082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G009082E2.g.hi = N3.frac (-80756065681) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-80756065681 : Int) * 1099511627776 = (-80756065681 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082E2AtanValue.hi))) = q11EdgeS004G009082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G009082E2.l.lo = N3.frac (-428454145347) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-428454145347 : Int) * 1099511627776 = (-428454145347 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082E2LogValue.lo) = q11EdgeS004G009082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G009082E2.l.hi = N3.frac (-214227072673) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-214227072673 : Int) * 549755813888 = (-214227072673 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082E2LogValue.hi) = q11EdgeS004G009082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G009082E2.a.lo = N3.frac (291926652709) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (291926652709 : Int) * 1099511627776 = (291926652709 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G009082E2AtanValue.lo = q11EdgeS004G009082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G009082E2.a.hi = N3.frac (291926652711) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (291926652711 : Int) * 1099511627776 = (291926652711 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G009082E2AtanValue.hi = q11EdgeS004G009082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G009082E2_exact : edge (q11EdgeS004G009082X - 2) q11EdgeS004G009082Y = q11EdgeS004G009082E2 := by
  rw [q11EdgeS004G009082E2U_exact]
  exact q11EdgeS004G009082E2AtU_exact

end Li2Lean.P0.Q11Data
end
