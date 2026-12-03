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
def q11EdgeS004G009082F02U : Rat := ((401346446237717597669 : Rat) / 85799672839270405000)
def q11EdgeS004G009082F02LogArgument : Rat := ((164223247394865292857208287489520554233561 : Rat) / 7361583859325835640989132708864025000000)
def q11EdgeS004G009082F02AtanArgument : Rat := ((401346446237717597669 : Rat) / 56073857431250000000)
theorem q11EdgeS004G009082F02U_exact : q11EdgeS004G009082X + frequencyEdge 2 = q11EdgeS004G009082F02U := by
  have hBridge1 : q11EdgeS004G009082X = N3.frac (186847264139541585169) (85799672839270405000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186847264139541585169 : Int) * 2 + (5 : Int) * 85799672839270405000) * (85799672839270405000 : Int) = (401346446237717597669 : Int) * 85799672839270405000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G009082X + frequencyEdge 2) = N3.frac (401346446237717597669) (85799672839270405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G009082F02U = N3.frac (401346446237717597669) (85799672839270405000) := rfl
  have hInt9 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (401346446237717597669 : Int) * 85799672839270405000 = (401346446237717597669 : Int) * 85799672839270405000 := rfl
  have hBridge12 : (q11EdgeS004G009082X + frequencyEdge 2) = q11EdgeS004G009082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G009082F02LogArgument_exact : q11EdgeS004G009082F02U ^ 2 + q11EdgeS004G009082Y ^ 2 = q11EdgeS004G009082F02LogArgument := by
  have hBridge1 : q11EdgeS004G009082F02U = N3.frac (401346446237717597669) (85799672839270405000) := rfl
  have hInt2 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (401346446237717597669 : Int) * (401346446237717597669 : Int) * (7361583859325835640989132708864025000000 : Int) = (161078969907645142008731724989520554233561 : Int) * 85799672839270405000 * 85799672839270405000 := rfl
  have hBridge6 : (q11EdgeS004G009082F02U * q11EdgeS004G009082F02U) = N3.frac (161078969907645142008731724989520554233561) (7361583859325835640989132708864025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F02U ^ 2) = (q11EdgeS004G009082F02U * q11EdgeS004G009082F02U) := pow_two q11EdgeS004G009082F02U
  have hBridge8 : (q11EdgeS004G009082F02U ^ 2) = N3.frac (161078969907645142008731724989520554233561) (7361583859325835640989132708864025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((161078969907645142008731724989520554233561 : Int) * 294463354373033425639565308354561 + (125771099488806033939062500000000 : Int) * 7361583859325835640989132708864025000000) * (7361583859325835640989132708864025000000 : Int) = (164223247394865292857208287489520554233561 : Int) * 7361583859325835640989132708864025000000 * 294463354373033425639565308354561 := rfl
  have hBridge21 : ((q11EdgeS004G009082F02U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = N3.frac (164223247394865292857208287489520554233561) (7361583859325835640989132708864025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G009082F02LogArgument = N3.frac (164223247394865292857208287489520554233561) (7361583859325835640989132708864025000000) := rfl
  have hInt23 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (164223247394865292857208287489520554233561 : Int) * 7361583859325835640989132708864025000000 = (164223247394865292857208287489520554233561 : Int) * 7361583859325835640989132708864025000000 := rfl
  have hBridge26 : ((q11EdgeS004G009082F02U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = q11EdgeS004G009082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G009082F02AtanArgument_exact : q11EdgeS004G009082F02U / q11EdgeS004G009082Y = q11EdgeS004G009082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G009082F02U = N3.frac (401346446237717597669) (85799672839270405000) := rfl
  have hBridge2 : q11EdgeS004G009082Y = N3.frac (11214771486250000) (17159934567854081) := rfl
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11214771486250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (401346446237717597669 : Int) * 17159934567854081 * (56073857431250000000 : Int) = (401346446237717597669 : Int) * 85799672839270405000 * (11214771486250000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G009082F02U / q11EdgeS004G009082Y) = N3.frac (401346446237717597669) (56073857431250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G009082F02AtanArgument = N3.frac (401346446237717597669) (56073857431250000000) := rfl
  have hInt10 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (401346446237717597669 : Int) * 56073857431250000000 = (401346446237717597669 : Int) * 56073857431250000000 := rfl
  have hBridge13 : (q11EdgeS004G009082F02U / q11EdgeS004G009082Y) = q11EdgeS004G009082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G009082F02LogK : Int := 5
def q11EdgeS004G009082F02LogDown : Rat := ((766501872729 : Rat) / 1099511627776)
def q11EdgeS004G009082F02LogUp : Rat := ((383250936365 : Rat) / 549755813888)
def q11EdgeS004G009082F02LogY : Rat := ((-333009755047 : Rat) / 1866013500505)
theorem q11EdgeS004G009082F02LogK_exact : logRed q11EdgeS004G009082F02LogArgument = q11EdgeS004G009082F02LogK := by
  have hBridge1 : q11EdgeS004G009082F02LogArgument = N3.frac (164223247394865292857208287489520554233561) (7361583859325835640989132708864025000000) := rfl
  have hInt2 : (7361583859325835640989132708864025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (261449286328299505554621337769524384041 : Int) * 164223247394865292857208287489520554233561 + (-5832447425768417448180001742549316924935 : Int) * 7361583859325835640989132708864025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G009082F02LogArgument.num = (164223247394865292857208287489520554233561 : Int) ∧ q11EdgeS004G009082F02LogArgument.den = (7361583859325835640989132708864025000000 : Nat) := N3.canonical hInt2 (261449286328299505554621337769524384041) (-5832447425768417448180001742549316924935) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 164223247394865292857208287489520554233561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (164223247394865292857208287489520554233561 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 164223247394865292857208287489520554233561 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7361583859325835640989132708864025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7361583859325835640989132708864025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7361583859325835640989132708864025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (117785341749213370255826123341824400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (164223247394865292857208287489520554233561 : Int) * 1 * (117785341749213370255826123341824400000000 : Int) = (164223247394865292857208287489520554233561 : Int) * 7361583859325835640989132708864025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G009082F02LogArgument / pow2z (4 : Int)) = N3.frac (164223247394865292857208287489520554233561) (117785341749213370255826123341824400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (117785341749213370255826123341824400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117785341749213370255826123341824399999999 rfl
  have hInt41 : (4 : Int) * 117785341749213370255826123341824400000000 < (164223247394865292857208287489520554233561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21528375187742397548320369101264062700682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G009082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G009082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G009082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 164223247394865292857208287489520554233561 : Int) - (Nat.log2 7361583859325835640989132708864025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G009082F02LogArgument (4) he hBridge42
theorem q11EdgeS004G009082F02LogDown_exact : rdn (q11EdgeS004G009082F02LogArgument / pow2z q11EdgeS004G009082F02LogK) = q11EdgeS004G009082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G009082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G009082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G009082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F02LogArgument = N3.frac (164223247394865292857208287489520554233561) (7361583859325835640989132708864025000000) := rfl
  have hInt10 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (235570683498426740511652246683648800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (164223247394865292857208287489520554233561 : Int) * 1 * (235570683498426740511652246683648800000000 : Int) = (164223247394865292857208287489520554233561 : Int) * 7361583859325835640989132708864025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F02LogArgument / pow2z q11EdgeS004G009082F02LogK) = N3.frac (164223247394865292857208287489520554233561) (235570683498426740511652246683648800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (235570683498426740511652246683648800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (766501872729 : Int) * 235570683498426740511652246683648800000000 ≤ (164223247394865292857208287489520554233561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194455646283251383663036304218767998990336 rfl
  have hInt18 : (164223247394865292857208287489520554233561 : Int) * 1099511627776 < ((766501872729 : Int)+1) * 235570683498426740511652246683648800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41115037215175356848615942464880801009663 rfl
  have hBridge19 : (rdn (q11EdgeS004G009082F02LogArgument / pow2z q11EdgeS004G009082F02LogK)) = N3.frac (766501872729) 1099511627776 := root129_rdn_cert (766501872729 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G009082F02LogDown = N3.frac (766501872729) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (766501872729 : Int) * 1099511627776 = (766501872729 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G009082F02LogArgument / pow2z q11EdgeS004G009082F02LogK)) = q11EdgeS004G009082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G009082F02LogUp_exact : rup (q11EdgeS004G009082F02LogArgument / pow2z q11EdgeS004G009082F02LogK) = q11EdgeS004G009082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G009082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G009082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G009082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F02LogArgument = N3.frac (164223247394865292857208287489520554233561) (7361583859325835640989132708864025000000) := rfl
  have hInt10 : (7361583859325835640989132708864025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (235570683498426740511652246683648800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (164223247394865292857208287489520554233561 : Int) * 1 * (235570683498426740511652246683648800000000 : Int) = (164223247394865292857208287489520554233561 : Int) * 7361583859325835640989132708864025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F02LogArgument / pow2z q11EdgeS004G009082F02LogK) = N3.frac (164223247394865292857208287489520554233561) (235570683498426740511652246683648800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (235570683498426740511652246683648800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((766501872730 : Int)-1) * 235570683498426740511652246683648800000000 < (164223247394865292857208287489520554233561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194455646283251383663036304218767998990335 rfl
  have hInt18 : (164223247394865292857208287489520554233561 : Int) * 1099511627776 ≤ (766501872730 : Int) * 235570683498426740511652246683648800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41115037215175356848615942464880801009664 rfl
  have hBridge19 : (rup (q11EdgeS004G009082F02LogArgument / pow2z q11EdgeS004G009082F02LogK)) = N3.frac (766501872730) 1099511627776 := root129_rup_cert (766501872730 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G009082F02LogUp = N3.frac (383250936365) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (766501872730 : Int) * 549755813888 = (383250936365 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G009082F02LogArgument / pow2z q11EdgeS004G009082F02LogK)) = q11EdgeS004G009082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G009082F02LogY_exact : logCoordinate q11EdgeS004G009082F02LogDown = q11EdgeS004G009082F02LogY := by
  have hBridge1 : q11EdgeS004G009082F02LogDown = N3.frac (766501872729) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((766501872729 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-333009755047 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G009082F02LogDown - (1 : Rat)) = N3.frac (-333009755047) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((766501872729 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1866013500505 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G009082F02LogDown + (1 : Rat)) = N3.frac (1866013500505) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-333009755047 : Int) * 1099511627776 * (1866013500505 : Int) = (-333009755047 : Int) * 1099511627776 * (1866013500505 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G009082F02LogDown - (1 : Rat)) / (q11EdgeS004G009082F02LogDown + (1 : Rat))) = N3.frac (-333009755047) (1866013500505) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G009082F02LogDown = ((q11EdgeS004G009082F02LogDown - (1 : Rat)) / (q11EdgeS004G009082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G009082F02LogDown = N3.frac (-333009755047) (1866013500505) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G009082F02LogY = N3.frac (-333009755047) (1866013500505) := rfl
  have hInt23 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-333009755047 : Int) * 1866013500505 = (-333009755047 : Int) * 1866013500505 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G009082F02LogDown = q11EdgeS004G009082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G009082F02LogH0 : Rat := ((51222220665930329185363689483201769617914834198500249135980280490073705432045940340468033444988788923531735222153653736239716 : Rat) / 50673745950011430303271361373058299152301030942647010324895495877785760698476880580443172342779133819239705832984854482421875)
def q11EdgeS004G009082F02LogH1 : Rat := ((4945870039558301569291770739947917507902113085871116500690934426965300353545884411919822494127944449 : Rat) / 14553030741668361220919801165639486717969821820889297923840053280686959812108237750092183671601171875)
def q11EdgeS004G009082F02LogH2 : Rat := ((855398054375066377871265629879067856840429979741953492725377693944985512736 : Rat) / 4179495709215406818888338732601540602714137680878493493347375074979835921875)
def q11EdgeS004G009082F02LogH3 : Rat := ((175831418471754509226929761985580370977736421132729 : Rat) / 1200312477409598438133743333102379814884581987311875)
def q11EdgeS004G009082F02LogH4 : Rat := ((39300129697344326465555156 : Rat) / 344718632022625439890247475)
def q11EdgeS004G009082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082F02LogP1 : Rat := ((110895496956462941972209 : Rat) / 3482006384066923635255025)
def q11EdgeS004G009082F02LogP2 : Rat := ((12297811245220881626076029907461240758528339681 : Rat) / 12124368458682812506401447809114947625096787750625)
def q11EdgeS004G009082F02LogP3 : Rat := ((1363771889515548020903867277893238354392503598695048795744340413925329 : Rat) / 42217128375913200190791300329308490936506441220994883771185606817978140625)
def q11EdgeS004G009082F02LogP4 : Rat := ((151236161423081171114992160334604303098939408088634016594802983894949477488170979214519181761 : Rat) / 147000310521902638595149506723631178969392139604942403271111649299868280930386239899921047187890625)
def q11EdgeS004G009082F02LogP5 : Rat := ((16771409278800436206362048123759443310005811753947796385523771104661290132347381327074039112566354475208098281680049 : Rat) / 511856019697085154578498599727861607599000312551990003281772685634199603014917985661042144876556907265047533666513681640625)
def q11EdgeS004G009082F02LogP6 : Rat := ((1859873766632808117942346891813393593532505826499648896530383747302950793575404847297917592132479339407591712758728934659640109897987758241 : Rat) / 1782285928308335519999255572259653941010802115277091153091363794426957514381497070211346233139418320552734579805934381172016564375926040332275390625)
theorem q11EdgeS004G009082F02LogH6_exact : hsum (q11EdgeS004G009082F02LogY ^ 2) 6 0 = q11EdgeS004G009082F02LogH6 := by
  have hBridge1 : q11EdgeS004G009082F02LogY = N3.frac (-333009755047) (1866013500505) := rfl
  have hInt2 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-333009755047 : Int) * (-333009755047 : Int) * (3482006384066923635255025 : Int) = (110895496956462941972209 : Int) * 1866013500505 * 1866013500505 := rfl
  have hBridge6 : (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogY) = N3.frac (110895496956462941972209) (3482006384066923635255025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F02LogY ^ 2) = (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogY) := pow_two q11EdgeS004G009082F02LogY
  have hBridge8 : (q11EdgeS004G009082F02LogY ^ 2) = N3.frac (110895496956462941972209) (3482006384066923635255025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G009082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G009082F02LogH5_exact : hsum (q11EdgeS004G009082F02LogY ^ 2) 5 1 = q11EdgeS004G009082F02LogH5 := by
  have hBridge1 : q11EdgeS004G009082F02LogY = N3.frac (-333009755047) (1866013500505) := rfl
  have hInt2 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-333009755047 : Int) * (-333009755047 : Int) * (3482006384066923635255025 : Int) = (110895496956462941972209 : Int) * 1866013500505 * 1866013500505 := rfl
  have hBridge6 : (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogY) = N3.frac (110895496956462941972209) (3482006384066923635255025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F02LogY ^ 2) = (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogY) := pow_two q11EdgeS004G009082F02LogY
  have hBridge8 : (q11EdgeS004G009082F02LogY ^ 2) = N3.frac (110895496956462941972209) (3482006384066923635255025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (110895496956462941972209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3482006384066923635255025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G009082F02LogY ^ 2) * q11EdgeS004G009082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082F02LogY ^ 2) * q11EdgeS004G009082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082F02LogY ^ 2) * q11EdgeS004G009082F02LogH6)) = q11EdgeS004G009082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082F02LogY ^ 2) 5 0 q11EdgeS004G009082F02LogH6 q11EdgeS004G009082F02LogH5 q11EdgeS004G009082F02LogH6_exact hBridge32
theorem q11EdgeS004G009082F02LogH4_exact : hsum (q11EdgeS004G009082F02LogY ^ 2) 4 2 = q11EdgeS004G009082F02LogH4 := by
  have hBridge1 : q11EdgeS004G009082F02LogY = N3.frac (-333009755047) (1866013500505) := rfl
  have hInt2 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-333009755047 : Int) * (-333009755047 : Int) * (3482006384066923635255025 : Int) = (110895496956462941972209 : Int) * 1866013500505 * 1866013500505 := rfl
  have hBridge6 : (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogY) = N3.frac (110895496956462941972209) (3482006384066923635255025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F02LogY ^ 2) = (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogY) := pow_two q11EdgeS004G009082F02LogY
  have hBridge8 : (q11EdgeS004G009082F02LogY ^ 2) = N3.frac (110895496956462941972209) (3482006384066923635255025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F02LogH4 = N3.frac (39300129697344326465555156) (344718632022625439890247475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38302070224736159987805275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (110895496956462941972209 : Int) * (1 : Int) * (38302070224736159987805275 : Int) = (110895496956462941972209 : Int) * 3482006384066923635255025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G009082F02LogY ^ 2) * q11EdgeS004G009082F02LogH5) = N3.frac (110895496956462941972209) (38302070224736159987805275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38302070224736159987805275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (344718632022625439890247475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38302070224736159987805275 + (110895496956462941972209 : Int) * 9) * (344718632022625439890247475 : Int) = (39300129697344326465555156 : Int) * 9 * 38302070224736159987805275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082F02LogY ^ 2) * q11EdgeS004G009082F02LogH5)) = N3.frac (39300129697344326465555156) (344718632022625439890247475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (344718632022625439890247475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (344718632022625439890247475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39300129697344326465555156 : Int) * 344718632022625439890247475 = (39300129697344326465555156 : Int) * 344718632022625439890247475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082F02LogY ^ 2) * q11EdgeS004G009082F02LogH5)) = q11EdgeS004G009082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082F02LogY ^ 2) 4 1 q11EdgeS004G009082F02LogH5 q11EdgeS004G009082F02LogH4 q11EdgeS004G009082F02LogH5_exact hBridge32
theorem q11EdgeS004G009082F02LogH3_exact : hsum (q11EdgeS004G009082F02LogY ^ 2) 3 3 = q11EdgeS004G009082F02LogH3 := by
  have hBridge1 : q11EdgeS004G009082F02LogY = N3.frac (-333009755047) (1866013500505) := rfl
  have hInt2 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-333009755047 : Int) * (-333009755047 : Int) * (3482006384066923635255025 : Int) = (110895496956462941972209 : Int) * 1866013500505 * 1866013500505 := rfl
  have hBridge6 : (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogY) = N3.frac (110895496956462941972209) (3482006384066923635255025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F02LogY ^ 2) = (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogY) := pow_two q11EdgeS004G009082F02LogY
  have hBridge8 : (q11EdgeS004G009082F02LogY ^ 2) = N3.frac (110895496956462941972209) (3482006384066923635255025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F02LogH3 = N3.frac (175831418471754509226929761985580370977736421132729) (1200312477409598438133743333102379814884581987311875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082F02LogH4 = N3.frac (39300129697344326465555156) (344718632022625439890247475) := rfl
  have hInt19 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (344718632022625439890247475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1200312477409598438133743333102379814884581987311875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (110895496956462941972209 : Int) * (39300129697344326465555156 : Int) * (1200312477409598438133743333102379814884581987311875 : Int) = (4358207413240446636395000113811825994224708659604 : Int) * 3482006384066923635255025 * 344718632022625439890247475 := rfl
  have hBridge23 : ((q11EdgeS004G009082F02LogY ^ 2) * q11EdgeS004G009082F02LogH4) = N3.frac (4358207413240446636395000113811825994224708659604) (1200312477409598438133743333102379814884581987311875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1200312477409598438133743333102379814884581987311875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1200312477409598438133743333102379814884581987311875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1200312477409598438133743333102379814884581987311875 + (4358207413240446636395000113811825994224708659604 : Int) * 7) * (1200312477409598438133743333102379814884581987311875 : Int) = (175831418471754509226929761985580370977736421132729 : Int) * 7 * 1200312477409598438133743333102379814884581987311875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082F02LogY ^ 2) * q11EdgeS004G009082F02LogH4)) = N3.frac (175831418471754509226929761985580370977736421132729) (1200312477409598438133743333102379814884581987311875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1200312477409598438133743333102379814884581987311875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1200312477409598438133743333102379814884581987311875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (175831418471754509226929761985580370977736421132729 : Int) * 1200312477409598438133743333102379814884581987311875 = (175831418471754509226929761985580370977736421132729 : Int) * 1200312477409598438133743333102379814884581987311875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082F02LogY ^ 2) * q11EdgeS004G009082F02LogH4)) = q11EdgeS004G009082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082F02LogY ^ 2) 3 2 q11EdgeS004G009082F02LogH4 q11EdgeS004G009082F02LogH3 q11EdgeS004G009082F02LogH4_exact hBridge32
theorem q11EdgeS004G009082F02LogH2_exact : hsum (q11EdgeS004G009082F02LogY ^ 2) 2 4 = q11EdgeS004G009082F02LogH2 := by
  have hBridge1 : q11EdgeS004G009082F02LogY = N3.frac (-333009755047) (1866013500505) := rfl
  have hInt2 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-333009755047 : Int) * (-333009755047 : Int) * (3482006384066923635255025 : Int) = (110895496956462941972209 : Int) * 1866013500505 * 1866013500505 := rfl
  have hBridge6 : (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogY) = N3.frac (110895496956462941972209) (3482006384066923635255025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F02LogY ^ 2) = (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogY) := pow_two q11EdgeS004G009082F02LogY
  have hBridge8 : (q11EdgeS004G009082F02LogY ^ 2) = N3.frac (110895496956462941972209) (3482006384066923635255025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F02LogH2 = N3.frac (855398054375066377871265629879067856840429979741953492725377693944985512736) (4179495709215406818888338732601540602714137680878493493347375074979835921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082F02LogH3 = N3.frac (175831418471754509226929761985580370977736421132729) (1200312477409598438133743333102379814884581987311875) := rfl
  have hInt19 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1200312477409598438133743333102379814884581987311875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4179495709215406818888338732601540602714137680878493493347375074979835921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (110895496956462941972209 : Int) * (175831418471754509226929761985580370977736421132729 : Int) * (4179495709215406818888338732601540602714137680878493493347375074979835921875 : Int) = (19498912531985014093597883358759736297602443566254794055902678949018328361 : Int) * 3482006384066923635255025 * 1200312477409598438133743333102379814884581987311875 := rfl
  have hBridge23 : ((q11EdgeS004G009082F02LogY ^ 2) * q11EdgeS004G009082F02LogH3) = N3.frac (19498912531985014093597883358759736297602443566254794055902678949018328361) (4179495709215406818888338732601540602714137680878493493347375074979835921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4179495709215406818888338732601540602714137680878493493347375074979835921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4179495709215406818888338732601540602714137680878493493347375074979835921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4179495709215406818888338732601540602714137680878493493347375074979835921875 + (19498912531985014093597883358759736297602443566254794055902678949018328361 : Int) * 5) * (4179495709215406818888338732601540602714137680878493493347375074979835921875 : Int) = (855398054375066377871265629879067856840429979741953492725377693944985512736 : Int) * 5 * 4179495709215406818888338732601540602714137680878493493347375074979835921875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082F02LogY ^ 2) * q11EdgeS004G009082F02LogH3)) = N3.frac (855398054375066377871265629879067856840429979741953492725377693944985512736) (4179495709215406818888338732601540602714137680878493493347375074979835921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4179495709215406818888338732601540602714137680878493493347375074979835921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4179495709215406818888338732601540602714137680878493493347375074979835921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (855398054375066377871265629879067856840429979741953492725377693944985512736 : Int) * 4179495709215406818888338732601540602714137680878493493347375074979835921875 = (855398054375066377871265629879067856840429979741953492725377693944985512736 : Int) * 4179495709215406818888338732601540602714137680878493493347375074979835921875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082F02LogY ^ 2) * q11EdgeS004G009082F02LogH3)) = q11EdgeS004G009082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082F02LogY ^ 2) 2 3 q11EdgeS004G009082F02LogH3 q11EdgeS004G009082F02LogH2 q11EdgeS004G009082F02LogH3_exact hBridge32
theorem q11EdgeS004G009082F02LogH1_exact : hsum (q11EdgeS004G009082F02LogY ^ 2) 1 5 = q11EdgeS004G009082F02LogH1 := by
  have hBridge1 : q11EdgeS004G009082F02LogY = N3.frac (-333009755047) (1866013500505) := rfl
  have hInt2 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-333009755047 : Int) * (-333009755047 : Int) * (3482006384066923635255025 : Int) = (110895496956462941972209 : Int) * 1866013500505 * 1866013500505 := rfl
  have hBridge6 : (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogY) = N3.frac (110895496956462941972209) (3482006384066923635255025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F02LogY ^ 2) = (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogY) := pow_two q11EdgeS004G009082F02LogY
  have hBridge8 : (q11EdgeS004G009082F02LogY ^ 2) = N3.frac (110895496956462941972209) (3482006384066923635255025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F02LogH1 = N3.frac (4945870039558301569291770739947917507902113085871116500690934426965300353545884411919822494127944449) (14553030741668361220919801165639486717969821820889297923840053280686959812108237750092183671601171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082F02LogH2 = N3.frac (855398054375066377871265629879067856840429979741953492725377693944985512736) (4179495709215406818888338732601540602714137680878493493347375074979835921875) := rfl
  have hInt19 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4179495709215406818888338732601540602714137680878493493347375074979835921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14553030741668361220919801165639486717969821820889297923840053280686959812108237750092183671601171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (110895496956462941972209 : Int) * (855398054375066377871265629879067856840429979741953492725377693944985512736 : Int) * (14553030741668361220919801165639486717969821820889297923840053280686959812108237750092183671601171875 : Int) = (94859792335514495651837018068088601912172478908017192744250000069647082843138495222427936927553824 : Int) * 3482006384066923635255025 * 4179495709215406818888338732601540602714137680878493493347375074979835921875 := rfl
  have hBridge23 : ((q11EdgeS004G009082F02LogY ^ 2) * q11EdgeS004G009082F02LogH2) = N3.frac (94859792335514495651837018068088601912172478908017192744250000069647082843138495222427936927553824) (14553030741668361220919801165639486717969821820889297923840053280686959812108237750092183671601171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14553030741668361220919801165639486717969821820889297923840053280686959812108237750092183671601171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14553030741668361220919801165639486717969821820889297923840053280686959812108237750092183671601171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14553030741668361220919801165639486717969821820889297923840053280686959812108237750092183671601171875 + (94859792335514495651837018068088601912172478908017192744250000069647082843138495222427936927553824 : Int) * 3) * (14553030741668361220919801165639486717969821820889297923840053280686959812108237750092183671601171875 : Int) = (4945870039558301569291770739947917507902113085871116500690934426965300353545884411919822494127944449 : Int) * 3 * 14553030741668361220919801165639486717969821820889297923840053280686959812108237750092183671601171875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082F02LogY ^ 2) * q11EdgeS004G009082F02LogH2)) = N3.frac (4945870039558301569291770739947917507902113085871116500690934426965300353545884411919822494127944449) (14553030741668361220919801165639486717969821820889297923840053280686959812108237750092183671601171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14553030741668361220919801165639486717969821820889297923840053280686959812108237750092183671601171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14553030741668361220919801165639486717969821820889297923840053280686959812108237750092183671601171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4945870039558301569291770739947917507902113085871116500690934426965300353545884411919822494127944449 : Int) * 14553030741668361220919801165639486717969821820889297923840053280686959812108237750092183671601171875 = (4945870039558301569291770739947917507902113085871116500690934426965300353545884411919822494127944449 : Int) * 14553030741668361220919801165639486717969821820889297923840053280686959812108237750092183671601171875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082F02LogY ^ 2) * q11EdgeS004G009082F02LogH2)) = q11EdgeS004G009082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082F02LogY ^ 2) 1 4 q11EdgeS004G009082F02LogH2 q11EdgeS004G009082F02LogH1 q11EdgeS004G009082F02LogH2_exact hBridge32
theorem q11EdgeS004G009082F02LogH0_exact : hsum (q11EdgeS004G009082F02LogY ^ 2) 0 6 = q11EdgeS004G009082F02LogH0 := by
  have hBridge1 : q11EdgeS004G009082F02LogY = N3.frac (-333009755047) (1866013500505) := rfl
  have hInt2 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-333009755047 : Int) * (-333009755047 : Int) * (3482006384066923635255025 : Int) = (110895496956462941972209 : Int) * 1866013500505 * 1866013500505 := rfl
  have hBridge6 : (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogY) = N3.frac (110895496956462941972209) (3482006384066923635255025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F02LogY ^ 2) = (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogY) := pow_two q11EdgeS004G009082F02LogY
  have hBridge8 : (q11EdgeS004G009082F02LogY ^ 2) = N3.frac (110895496956462941972209) (3482006384066923635255025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082F02LogH0 = N3.frac (51222220665930329185363689483201769617914834198500249135980280490073705432045940340468033444988788923531735222153653736239716) (50673745950011430303271361373058299152301030942647010324895495877785760698476880580443172342779133819239705832984854482421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082F02LogH1 = N3.frac (4945870039558301569291770739947917507902113085871116500690934426965300353545884411919822494127944449) (14553030741668361220919801165639486717969821820889297923840053280686959812108237750092183671601171875) := rfl
  have hInt19 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14553030741668361220919801165639486717969821820889297923840053280686959812108237750092183671601171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50673745950011430303271361373058299152301030942647010324895495877785760698476880580443172342779133819239705832984854482421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (110895496956462941972209 : Int) * (4945870039558301569291770739947917507902113085871116500690934426965300353545884411919822494127944449 : Int) * (50673745950011430303271361373058299152301030942647010324895495877785760698476880580443172342779133819239705832984854482421875 : Int) = (548474715918898882092328110143470465613803255853238811084784612287944733569059760024861102209655104292029389168799253817841 : Int) * 3482006384066923635255025 * 14553030741668361220919801165639486717969821820889297923840053280686959812108237750092183671601171875 := rfl
  have hBridge23 : ((q11EdgeS004G009082F02LogY ^ 2) * q11EdgeS004G009082F02LogH1) = N3.frac (548474715918898882092328110143470465613803255853238811084784612287944733569059760024861102209655104292029389168799253817841) (50673745950011430303271361373058299152301030942647010324895495877785760698476880580443172342779133819239705832984854482421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50673745950011430303271361373058299152301030942647010324895495877785760698476880580443172342779133819239705832984854482421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50673745950011430303271361373058299152301030942647010324895495877785760698476880580443172342779133819239705832984854482421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50673745950011430303271361373058299152301030942647010324895495877785760698476880580443172342779133819239705832984854482421875 + (548474715918898882092328110143470465613803255853238811084784612287944733569059760024861102209655104292029389168799253817841 : Int) * 1) * (50673745950011430303271361373058299152301030942647010324895495877785760698476880580443172342779133819239705832984854482421875 : Int) = (51222220665930329185363689483201769617914834198500249135980280490073705432045940340468033444988788923531735222153653736239716 : Int) * 1 * 50673745950011430303271361373058299152301030942647010324895495877785760698476880580443172342779133819239705832984854482421875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082F02LogY ^ 2) * q11EdgeS004G009082F02LogH1)) = N3.frac (51222220665930329185363689483201769617914834198500249135980280490073705432045940340468033444988788923531735222153653736239716) (50673745950011430303271361373058299152301030942647010324895495877785760698476880580443172342779133819239705832984854482421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50673745950011430303271361373058299152301030942647010324895495877785760698476880580443172342779133819239705832984854482421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50673745950011430303271361373058299152301030942647010324895495877785760698476880580443172342779133819239705832984854482421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51222220665930329185363689483201769617914834198500249135980280490073705432045940340468033444988788923531735222153653736239716 : Int) * 50673745950011430303271361373058299152301030942647010324895495877785760698476880580443172342779133819239705832984854482421875 = (51222220665930329185363689483201769617914834198500249135980280490073705432045940340468033444988788923531735222153653736239716 : Int) * 50673745950011430303271361373058299152301030942647010324895495877785760698476880580443172342779133819239705832984854482421875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082F02LogY ^ 2) * q11EdgeS004G009082F02LogH1)) = q11EdgeS004G009082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082F02LogY ^ 2) 0 5 q11EdgeS004G009082F02LogH1 q11EdgeS004G009082F02LogH0 q11EdgeS004G009082F02LogH1_exact hBridge32
theorem q11EdgeS004G009082F02LogP0_exact : (q11EdgeS004G009082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G009082F02LogP0 := by
  have hBridge1 : q11EdgeS004G009082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G009082F02LogP1_exact : (q11EdgeS004G009082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G009082F02LogP1 := by
  have hBridge1 : q11EdgeS004G009082F02LogP1 = N3.frac (110895496956462941972209) (3482006384066923635255025) := rfl
  have hBridge2 : q11EdgeS004G009082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082F02LogY = N3.frac (-333009755047) (1866013500505) := rfl
  have hInt4 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-333009755047 : Int) * (-333009755047 : Int) * (3482006384066923635255025 : Int) = (110895496956462941972209 : Int) * 1866013500505 * 1866013500505 := rfl
  have hBridge8 : (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogY) = N3.frac (110895496956462941972209) (3482006384066923635255025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F02LogY ^ 2) = (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogY) := pow_two q11EdgeS004G009082F02LogY
  have hBridge10 : (q11EdgeS004G009082F02LogY ^ 2) = N3.frac (110895496956462941972209) (3482006384066923635255025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (110895496956462941972209 : Int) * (3482006384066923635255025 : Int) = (110895496956462941972209 : Int) * 1 * 3482006384066923635255025 := rfl
  have hBridge15 : (q11EdgeS004G009082F02LogP0 * (q11EdgeS004G009082F02LogY ^ 2)) = N3.frac (110895496956462941972209) (3482006384066923635255025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (110895496956462941972209 : Int) * 3482006384066923635255025 = (110895496956462941972209 : Int) * 3482006384066923635255025 := rfl
  have hBridge19 : (q11EdgeS004G009082F02LogP0 * (q11EdgeS004G009082F02LogY ^ 2)) = q11EdgeS004G009082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F02LogY ^ 2) 0 q11EdgeS004G009082F02LogP0 q11EdgeS004G009082F02LogP1 q11EdgeS004G009082F02LogP0_exact hBridge19
theorem q11EdgeS004G009082F02LogP2_exact : (q11EdgeS004G009082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G009082F02LogP2 := by
  have hBridge1 : q11EdgeS004G009082F02LogP2 = N3.frac (12297811245220881626076029907461240758528339681) (12124368458682812506401447809114947625096787750625) := rfl
  have hBridge2 : q11EdgeS004G009082F02LogP1 = N3.frac (110895496956462941972209) (3482006384066923635255025) := rfl
  have hBridge3 : q11EdgeS004G009082F02LogY = N3.frac (-333009755047) (1866013500505) := rfl
  have hInt4 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-333009755047 : Int) * (-333009755047 : Int) * (3482006384066923635255025 : Int) = (110895496956462941972209 : Int) * 1866013500505 * 1866013500505 := rfl
  have hBridge8 : (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogY) = N3.frac (110895496956462941972209) (3482006384066923635255025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F02LogY ^ 2) = (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogY) := pow_two q11EdgeS004G009082F02LogY
  have hBridge10 : (q11EdgeS004G009082F02LogY ^ 2) = N3.frac (110895496956462941972209) (3482006384066923635255025) := hBridge9.trans hBridge8
  have hInt11 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12124368458682812506401447809114947625096787750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (110895496956462941972209 : Int) * (110895496956462941972209 : Int) * (12124368458682812506401447809114947625096787750625 : Int) = (12297811245220881626076029907461240758528339681 : Int) * 3482006384066923635255025 * 3482006384066923635255025 := rfl
  have hBridge15 : (q11EdgeS004G009082F02LogP1 * (q11EdgeS004G009082F02LogY ^ 2)) = N3.frac (12297811245220881626076029907461240758528339681) (12124368458682812506401447809114947625096787750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12124368458682812506401447809114947625096787750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12124368458682812506401447809114947625096787750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12297811245220881626076029907461240758528339681 : Int) * 12124368458682812506401447809114947625096787750625 = (12297811245220881626076029907461240758528339681 : Int) * 12124368458682812506401447809114947625096787750625 := rfl
  have hBridge19 : (q11EdgeS004G009082F02LogP1 * (q11EdgeS004G009082F02LogY ^ 2)) = q11EdgeS004G009082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F02LogY ^ 2) 1 q11EdgeS004G009082F02LogP1 q11EdgeS004G009082F02LogP2 q11EdgeS004G009082F02LogP1_exact hBridge19
theorem q11EdgeS004G009082F02LogP3_exact : (q11EdgeS004G009082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G009082F02LogP3 := by
  have hBridge1 : q11EdgeS004G009082F02LogP3 = N3.frac (1363771889515548020903867277893238354392503598695048795744340413925329) (42217128375913200190791300329308490936506441220994883771185606817978140625) := rfl
  have hBridge2 : q11EdgeS004G009082F02LogP2 = N3.frac (12297811245220881626076029907461240758528339681) (12124368458682812506401447809114947625096787750625) := rfl
  have hBridge3 : q11EdgeS004G009082F02LogY = N3.frac (-333009755047) (1866013500505) := rfl
  have hInt4 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-333009755047 : Int) * (-333009755047 : Int) * (3482006384066923635255025 : Int) = (110895496956462941972209 : Int) * 1866013500505 * 1866013500505 := rfl
  have hBridge8 : (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogY) = N3.frac (110895496956462941972209) (3482006384066923635255025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F02LogY ^ 2) = (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogY) := pow_two q11EdgeS004G009082F02LogY
  have hBridge10 : (q11EdgeS004G009082F02LogY ^ 2) = N3.frac (110895496956462941972209) (3482006384066923635255025) := hBridge9.trans hBridge8
  have hInt11 : (12124368458682812506401447809114947625096787750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42217128375913200190791300329308490936506441220994883771185606817978140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12297811245220881626076029907461240758528339681 : Int) * (110895496956462941972209 : Int) * (42217128375913200190791300329308490936506441220994883771185606817978140625 : Int) = (1363771889515548020903867277893238354392503598695048795744340413925329 : Int) * 12124368458682812506401447809114947625096787750625 * 3482006384066923635255025 := rfl
  have hBridge15 : (q11EdgeS004G009082F02LogP2 * (q11EdgeS004G009082F02LogY ^ 2)) = N3.frac (1363771889515548020903867277893238354392503598695048795744340413925329) (42217128375913200190791300329308490936506441220994883771185606817978140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42217128375913200190791300329308490936506441220994883771185606817978140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42217128375913200190791300329308490936506441220994883771185606817978140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1363771889515548020903867277893238354392503598695048795744340413925329 : Int) * 42217128375913200190791300329308490936506441220994883771185606817978140625 = (1363771889515548020903867277893238354392503598695048795744340413925329 : Int) * 42217128375913200190791300329308490936506441220994883771185606817978140625 := rfl
  have hBridge19 : (q11EdgeS004G009082F02LogP2 * (q11EdgeS004G009082F02LogY ^ 2)) = q11EdgeS004G009082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F02LogY ^ 2) 2 q11EdgeS004G009082F02LogP2 q11EdgeS004G009082F02LogP3 q11EdgeS004G009082F02LogP2_exact hBridge19
theorem q11EdgeS004G009082F02LogP4_exact : (q11EdgeS004G009082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G009082F02LogP4 := by
  have hBridge1 : q11EdgeS004G009082F02LogP4 = N3.frac (151236161423081171114992160334604303098939408088634016594802983894949477488170979214519181761) (147000310521902638595149506723631178969392139604942403271111649299868280930386239899921047187890625) := rfl
  have hBridge2 : q11EdgeS004G009082F02LogP3 = N3.frac (1363771889515548020903867277893238354392503598695048795744340413925329) (42217128375913200190791300329308490936506441220994883771185606817978140625) := rfl
  have hBridge3 : q11EdgeS004G009082F02LogY = N3.frac (-333009755047) (1866013500505) := rfl
  have hInt4 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-333009755047 : Int) * (-333009755047 : Int) * (3482006384066923635255025 : Int) = (110895496956462941972209 : Int) * 1866013500505 * 1866013500505 := rfl
  have hBridge8 : (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogY) = N3.frac (110895496956462941972209) (3482006384066923635255025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F02LogY ^ 2) = (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogY) := pow_two q11EdgeS004G009082F02LogY
  have hBridge10 : (q11EdgeS004G009082F02LogY ^ 2) = N3.frac (110895496956462941972209) (3482006384066923635255025) := hBridge9.trans hBridge8
  have hInt11 : (42217128375913200190791300329308490936506441220994883771185606817978140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (147000310521902638595149506723631178969392139604942403271111649299868280930386239899921047187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1363771889515548020903867277893238354392503598695048795744340413925329 : Int) * (110895496956462941972209 : Int) * (147000310521902638595149506723631178969392139604942403271111649299868280930386239899921047187890625 : Int) = (151236161423081171114992160334604303098939408088634016594802983894949477488170979214519181761 : Int) * 42217128375913200190791300329308490936506441220994883771185606817978140625 * 3482006384066923635255025 := rfl
  have hBridge15 : (q11EdgeS004G009082F02LogP3 * (q11EdgeS004G009082F02LogY ^ 2)) = N3.frac (151236161423081171114992160334604303098939408088634016594802983894949477488170979214519181761) (147000310521902638595149506723631178969392139604942403271111649299868280930386239899921047187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (147000310521902638595149506723631178969392139604942403271111649299868280930386239899921047187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (147000310521902638595149506723631178969392139604942403271111649299868280930386239899921047187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (151236161423081171114992160334604303098939408088634016594802983894949477488170979214519181761 : Int) * 147000310521902638595149506723631178969392139604942403271111649299868280930386239899921047187890625 = (151236161423081171114992160334604303098939408088634016594802983894949477488170979214519181761 : Int) * 147000310521902638595149506723631178969392139604942403271111649299868280930386239899921047187890625 := rfl
  have hBridge19 : (q11EdgeS004G009082F02LogP3 * (q11EdgeS004G009082F02LogY ^ 2)) = q11EdgeS004G009082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F02LogY ^ 2) 3 q11EdgeS004G009082F02LogP3 q11EdgeS004G009082F02LogP4 q11EdgeS004G009082F02LogP3_exact hBridge19
theorem q11EdgeS004G009082F02LogP5_exact : (q11EdgeS004G009082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G009082F02LogP5 := by
  have hBridge1 : q11EdgeS004G009082F02LogP5 = N3.frac (16771409278800436206362048123759443310005811753947796385523771104661290132347381327074039112566354475208098281680049) (511856019697085154578498599727861607599000312551990003281772685634199603014917985661042144876556907265047533666513681640625) := rfl
  have hBridge2 : q11EdgeS004G009082F02LogP4 = N3.frac (151236161423081171114992160334604303098939408088634016594802983894949477488170979214519181761) (147000310521902638595149506723631178969392139604942403271111649299868280930386239899921047187890625) := rfl
  have hBridge3 : q11EdgeS004G009082F02LogY = N3.frac (-333009755047) (1866013500505) := rfl
  have hInt4 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-333009755047 : Int) * (-333009755047 : Int) * (3482006384066923635255025 : Int) = (110895496956462941972209 : Int) * 1866013500505 * 1866013500505 := rfl
  have hBridge8 : (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogY) = N3.frac (110895496956462941972209) (3482006384066923635255025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F02LogY ^ 2) = (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogY) := pow_two q11EdgeS004G009082F02LogY
  have hBridge10 : (q11EdgeS004G009082F02LogY ^ 2) = N3.frac (110895496956462941972209) (3482006384066923635255025) := hBridge9.trans hBridge8
  have hInt11 : (147000310521902638595149506723631178969392139604942403271111649299868280930386239899921047187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (511856019697085154578498599727861607599000312551990003281772685634199603014917985661042144876556907265047533666513681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (151236161423081171114992160334604303098939408088634016594802983894949477488170979214519181761 : Int) * (110895496956462941972209 : Int) * (511856019697085154578498599727861607599000312551990003281772685634199603014917985661042144876556907265047533666513681640625 : Int) = (16771409278800436206362048123759443310005811753947796385523771104661290132347381327074039112566354475208098281680049 : Int) * 147000310521902638595149506723631178969392139604942403271111649299868280930386239899921047187890625 * 3482006384066923635255025 := rfl
  have hBridge15 : (q11EdgeS004G009082F02LogP4 * (q11EdgeS004G009082F02LogY ^ 2)) = N3.frac (16771409278800436206362048123759443310005811753947796385523771104661290132347381327074039112566354475208098281680049) (511856019697085154578498599727861607599000312551990003281772685634199603014917985661042144876556907265047533666513681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (511856019697085154578498599727861607599000312551990003281772685634199603014917985661042144876556907265047533666513681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (511856019697085154578498599727861607599000312551990003281772685634199603014917985661042144876556907265047533666513681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16771409278800436206362048123759443310005811753947796385523771104661290132347381327074039112566354475208098281680049 : Int) * 511856019697085154578498599727861607599000312551990003281772685634199603014917985661042144876556907265047533666513681640625 = (16771409278800436206362048123759443310005811753947796385523771104661290132347381327074039112566354475208098281680049 : Int) * 511856019697085154578498599727861607599000312551990003281772685634199603014917985661042144876556907265047533666513681640625 := rfl
  have hBridge19 : (q11EdgeS004G009082F02LogP4 * (q11EdgeS004G009082F02LogY ^ 2)) = q11EdgeS004G009082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F02LogY ^ 2) 4 q11EdgeS004G009082F02LogP4 q11EdgeS004G009082F02LogP5 q11EdgeS004G009082F02LogP4_exact hBridge19
theorem q11EdgeS004G009082F02LogP6_exact : (q11EdgeS004G009082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G009082F02LogP6 := by
  have hBridge1 : q11EdgeS004G009082F02LogP6 = N3.frac (1859873766632808117942346891813393593532505826499648896530383747302950793575404847297917592132479339407591712758728934659640109897987758241) (1782285928308335519999255572259653941010802115277091153091363794426957514381497070211346233139418320552734579805934381172016564375926040332275390625) := rfl
  have hBridge2 : q11EdgeS004G009082F02LogP5 = N3.frac (16771409278800436206362048123759443310005811753947796385523771104661290132347381327074039112566354475208098281680049) (511856019697085154578498599727861607599000312551990003281772685634199603014917985661042144876556907265047533666513681640625) := rfl
  have hBridge3 : q11EdgeS004G009082F02LogY = N3.frac (-333009755047) (1866013500505) := rfl
  have hInt4 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-333009755047 : Int) * (-333009755047 : Int) * (3482006384066923635255025 : Int) = (110895496956462941972209 : Int) * 1866013500505 * 1866013500505 := rfl
  have hBridge8 : (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogY) = N3.frac (110895496956462941972209) (3482006384066923635255025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F02LogY ^ 2) = (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogY) := pow_two q11EdgeS004G009082F02LogY
  have hBridge10 : (q11EdgeS004G009082F02LogY ^ 2) = N3.frac (110895496956462941972209) (3482006384066923635255025) := hBridge9.trans hBridge8
  have hInt11 : (511856019697085154578498599727861607599000312551990003281772685634199603014917985661042144876556907265047533666513681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1782285928308335519999255572259653941010802115277091153091363794426957514381497070211346233139418320552734579805934381172016564375926040332275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16771409278800436206362048123759443310005811753947796385523771104661290132347381327074039112566354475208098281680049 : Int) * (110895496956462941972209 : Int) * (1782285928308335519999255572259653941010802115277091153091363794426957514381497070211346233139418320552734579805934381172016564375926040332275390625 : Int) = (1859873766632808117942346891813393593532505826499648896530383747302950793575404847297917592132479339407591712758728934659640109897987758241 : Int) * 511856019697085154578498599727861607599000312551990003281772685634199603014917985661042144876556907265047533666513681640625 * 3482006384066923635255025 := rfl
  have hBridge15 : (q11EdgeS004G009082F02LogP5 * (q11EdgeS004G009082F02LogY ^ 2)) = N3.frac (1859873766632808117942346891813393593532505826499648896530383747302950793575404847297917592132479339407591712758728934659640109897987758241) (1782285928308335519999255572259653941010802115277091153091363794426957514381497070211346233139418320552734579805934381172016564375926040332275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1782285928308335519999255572259653941010802115277091153091363794426957514381497070211346233139418320552734579805934381172016564375926040332275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1782285928308335519999255572259653941010802115277091153091363794426957514381497070211346233139418320552734579805934381172016564375926040332275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1859873766632808117942346891813393593532505826499648896530383747302950793575404847297917592132479339407591712758728934659640109897987758241 : Int) * 1782285928308335519999255572259653941010802115277091153091363794426957514381497070211346233139418320552734579805934381172016564375926040332275390625 = (1859873766632808117942346891813393593532505826499648896530383747302950793575404847297917592132479339407591712758728934659640109897987758241 : Int) * 1782285928308335519999255572259653941010802115277091153091363794426957514381497070211346233139418320552734579805934381172016564375926040332275390625 := rfl
  have hBridge19 : (q11EdgeS004G009082F02LogP5 * (q11EdgeS004G009082F02LogY ^ 2)) = q11EdgeS004G009082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F02LogY ^ 2) 5 q11EdgeS004G009082F02LogP5 q11EdgeS004G009082F02LogP6 q11EdgeS004G009082F02LogP5_exact hBridge19
def q11EdgeS004G009082F02LogPositive : QI := ⟨((853482613057 : Rat) / 274877906944), ((853482613269 : Rat) / 274877906944)⟩
theorem q11EdgeS004G009082F02LogPositive_exact : logPos q11EdgeS004G009082F02LogArgument q11EdgeS004G009082F02LogK = q11EdgeS004G009082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G009082F02LogArgument q11EdgeS004G009082F02LogK q11EdgeS004G009082F02LogDown q11EdgeS004G009082F02LogUp q11EdgeS004G009082F02LogY q11EdgeS004G009082F02LogH0 q11EdgeS004G009082F02LogP6 q11EdgeS004G009082F02LogPositive
    q11EdgeS004G009082F02LogDown_exact q11EdgeS004G009082F02LogUp_exact q11EdgeS004G009082F02LogY_exact q11EdgeS004G009082F02LogH0_exact q11EdgeS004G009082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F02LogDown = N3.frac (766501872729) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G009082F02LogUp = N3.frac (383250936365) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G009082F02LogY = N3.frac (-333009755047) (1866013500505) := rfl
  have hBridge7 : q11EdgeS004G009082F02LogH0 = N3.frac (51222220665930329185363689483201769617914834198500249135980280490073705432045940340468033444988788923531735222153653736239716) (50673745950011430303271361373058299152301030942647010324895495877785760698476880580443172342779133819239705832984854482421875) := rfl
  have hBridge8 : q11EdgeS004G009082F02LogP6 = N3.frac (1859873766632808117942346891813393593532505826499648896530383747302950793575404847297917592132479339407591712758728934659640109897987758241) (1782285928308335519999255572259653941010802115277091153091363794426957514381497070211346233139418320552734579805934381172016564375926040332275390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (766501872729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 766501872728 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G009082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1866013500505 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1866013500504 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-333009755047 : Int) * 1 < (0 : Int) * 1866013500505 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 333009755046 rfl
  have hBridge16 : q11EdgeS004G009082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G009082F02LogY) = N3.frac (333009755047) (1866013500505) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-333009755047) (1866013500505))
  have hInt18 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50673745950011430303271361373058299152301030942647010324895495877785760698476880580443172342779133819239705832984854482421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94557894063881895804969226788657359998626720874809067626931121611214804989409097753725620267576293258111313399094535205392082958935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-333009755047 : Int) * (51222220665930329185363689483201769617914834198500249135980280490073705432045940340468033444988788923531735222153653736239716 : Int) * (94557894063881895804969226788657359998626720874809067626931121611214804989409097753725620267576293258111313399094535205392082958935546875 : Int) = (-17057499156924840140386037292409191321738745719350186539541266600221797760901251896830035598849520149086489960460250358501244172032846652 : Int) * 1866013500505 * 50673745950011430303271361373058299152301030942647010324895495877785760698476880580443172342779133819239705832984854482421875 := rfl
  have hBridge22 : (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogH0) = N3.frac (-17057499156924840140386037292409191321738745719350186539541266600221797760901251896830035598849520149086489960460250358501244172032846652) (94557894063881895804969226788657359998626720874809067626931121611214804989409097753725620267576293258111313399094535205392082958935546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (94557894063881895804969226788657359998626720874809067626931121611214804989409097753725620267576293258111313399094535205392082958935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94557894063881895804969226788657359998626720874809067626931121611214804989409097753725620267576293258111313399094535205392082958935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-17057499156924840140386037292409191321738745719350186539541266600221797760901251896830035598849520149086489960460250358501244172032846652 : Int) * (94557894063881895804969226788657359998626720874809067626931121611214804989409097753725620267576293258111313399094535205392082958935546875 : Int) = (-34114998313849680280772074584818382643477491438700373079082533200443595521802503793660071197699040298172979920920500717002488344065693304 : Int) * 1 * 94557894063881895804969226788657359998626720874809067626931121611214804989409097753725620267576293258111313399094535205392082958935546875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogH0)) = N3.frac (-34114998313849680280772074584818382643477491438700373079082533200443595521802503793660071197699040298172979920920500717002488344065693304) (94557894063881895804969226788657359998626720874809067626931121611214804989409097753725620267576293258111313399094535205392082958935546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1782285928308335519999255572259653941010802115277091153091363794426957514381497070211346233139418320552734579805934381172016564375926040332275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3325769603983440636643840325386363823245485633146063400613982606123066201947931227987475944669031816034136439713831898183125593840965431271413014991822509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (333009755047 : Int) * (1859873766632808117942346891813393593532505826499648896530383747302950793575404847297917592132479339407591712758728934659640109897987758241 : Int) * (3325769603983440636643840325386363823245485633146063400613982606123066201947931227987475944669031816034136439713831898183125593840965431271413014991822509765625 : Int) = (619356107444732673349734024111080010216058848714748360465086939882265590668839829522535977189228999188910490357971507142078021314305063530040065592327 : Int) * 1866013500505 * 1782285928308335519999255572259653941010802115277091153091363794426957514381497070211346233139418320552734579805934381172016564375926040332275390625 := rfl
  have hBridge32 : ((-q11EdgeS004G009082F02LogY) * q11EdgeS004G009082F02LogP6) = N3.frac (619356107444732673349734024111080010216058848714748360465086939882265590668839829522535977189228999188910490357971507142078021314305063530040065592327) (3325769603983440636643840325386363823245485633146063400613982606123066201947931227987475944669031816034136439713831898183125593840965431271413014991822509765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1866013500505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-333009755047 : Int) * (-333009755047 : Int) * (3482006384066923635255025 : Int) = (110895496956462941972209 : Int) * 1866013500505 * 1866013500505 := rfl
  have hBridge37 : (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogY) = N3.frac (110895496956462941972209) (3482006384066923635255025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G009082F02LogY ^ 2) = (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogY) := pow_two q11EdgeS004G009082F02LogY
  have hBridge39 : (q11EdgeS004G009082F02LogY ^ 2) = N3.frac (110895496956462941972209) (3482006384066923635255025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3482006384066923635255025 - (110895496956462941972209 : Int) * 1) * (3482006384066923635255025 : Int) = (3371110887110460693282816 : Int) * 1 * 3482006384066923635255025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G009082F02LogY ^ 2)) = N3.frac (3371110887110460693282816) (3482006384066923635255025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3325769603983440636643840325386363823245485633146063400613982606123066201947931227987475944669031816034136439713831898183125593840965431271413014991822509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3482006384066923635255025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3219849961020099625898897525005620103866427042006451701868559080872443321432314597525444405869901960024775125887006303801941506141955786773909156659200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3371110887110460693282816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (619356107444732673349734024111080010216058848714748360465086939882265590668839829522535977189228999188910490357971507142078021314305063530040065592327 : Int) * 3482006384066923635255025 * (3219849961020099625898897525005620103866427042006451701868559080872443321432314597525444405869901960024775125887006303801941506141955786773909156659200000000000 : Int) = (619356107444732673349734024111080010216058848714748360465086939882265590668839829522535977189228999188910490357971507142078021314305063530040065592327 : Int) * 3325769603983440636643840325386363823245485633146063400613982606123066201947931227987475944669031816034136439713831898183125593840965431271413014991822509765625 * (3371110887110460693282816 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G009082F02LogY) * q11EdgeS004G009082F02LogP6) / ((1 : Rat) - (q11EdgeS004G009082F02LogY ^ 2))) = N3.frac (619356107444732673349734024111080010216058848714748360465086939882265590668839829522535977189228999188910490357971507142078021314305063530040065592327) (3219849961020099625898897525005620103866427042006451701868559080872443321432314597525444405869901960024775125887006303801941506141955786773909156659200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3219849961020099625898897525005620103866427042006451701868559080872443321432314597525444405869901960024775125887006303801941506141955786773909156659200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1609924980510049812949448762502810051933213521003225850934279540436221660716157298762722202934950980012387562943503151900970753070977893386954578329600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (619356107444732673349734024111080010216058848714748360465086939882265590668839829522535977189228999188910490357971507142078021314305063530040065592327 : Int) * (1609924980510049812949448762502810051933213521003225850934279540436221660716157298762722202934950980012387562943503151900970753070977893386954578329600000000000 : Int) = (619356107444732673349734024111080010216058848714748360465086939882265590668839829522535977189228999188910490357971507142078021314305063530040065592327 : Int) * 1 * 3219849961020099625898897525005620103866427042006451701868559080872443321432314597525444405869901960024775125887006303801941506141955786773909156659200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G009082F02LogY) * q11EdgeS004G009082F02LogP6) / ((1 : Rat) - (q11EdgeS004G009082F02LogY ^ 2)))) = N3.frac (619356107444732673349734024111080010216058848714748360465086939882265590668839829522535977189228999188910490357971507142078021314305063530040065592327) (1609924980510049812949448762502810051933213521003225850934279540436221660716157298762722202934950980012387562943503151900970753070977893386954578329600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G009082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G009082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G009082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G009082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((383250936365 : Int) * 1099511627776 - (766501872729 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G009082F02LogUp - q11EdgeS004G009082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (766501872729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (766501872729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (766501872729 : Int) = (1 : Int) * 1099511627776 * (766501872729 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G009082F02LogUp - q11EdgeS004G009082F02LogDown) / q11EdgeS004G009082F02LogDown) = N3.frac (1) (766501872729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (94557894063881895804969226788657359998626720874809067626931121611214804989409097753725620267576293258111313399094535205392082958935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1609924980510049812949448762502810051933213521003225850934279540436221660716157298762722202934950980012387562943503151900970753070977893386954578329600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (10625504871366328765466361832518546342759209238621290616166244966879062960726638171833966539370676468081757915427120802546406970268454096353900216975360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-34114998313849680280772074584818382643477491438700373079082533200443595521802503793660071197699040298172979920920500717002488344065693304 : Int) * 1609924980510049812949448762502810051933213521003225850934279540436221660716157298762722202934950980012387562943503151900970753070977893386954578329600000000000 - (619356107444732673349734024111080010216058848714748360465086939882265590668839829522535977189228999188910490357971507142078021314305063530040065592327 : Int) * 94557894063881895804969226788657359998626720874809067626931121611214804989409097753725620267576293258111313399094535205392082958935546875) * (10625504871366328765466361832518546342759209238621290616166244966879062960726638171833966539370676468081757915427120802546406970268454096353900216975360000000000 : Int) = (-3833514745073539190504232042215894017770873794098315473443171848801435244130392217782107030883246832197498111755711396545493535777468427884649929678283859224827 : Int) * 94557894063881895804969226788657359998626720874809067626931121611214804989409097753725620267576293258111313399094535205392082958935546875 * 1609924980510049812949448762502810051933213521003225850934279540436221660716157298762722202934950980012387562943503151900970753070977893386954578329600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082F02LogY) * q11EdgeS004G009082F02LogP6) / ((1 : Rat) - (q11EdgeS004G009082F02LogY ^ 2))))) = N3.frac (-3833514745073539190504232042215894017770873794098315473443171848801435244130392217782107030883246832197498111755711396545493535777468427884649929678283859224827) (10625504871366328765466361832518546342759209238621290616166244966879062960726638171833966539370676468081757915427120802546406970268454096353900216975360000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G009082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (10625504871366328765466361832518546342759209238621290616166244966879062960726638171833966539370676468081757915427120802546406970268454096353900216975360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (103764696009436804350257439770688929128507902720911041173498486004678349225846075896816079486041762383610917142842976587367255569027872034706056806400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3833514745073539190504232042215894017770873794098315473443171848801435244130392217782107030883246832197498111755711396545493535777468427884649929678283859224827 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 10625504871366328765466361832518546342759209238621290616166244966879062960726638171833966539370676468081757915427120802546406970268454096353900216975360000000000) * (103764696009436804350257439770688929128507902720911041173498486004678349225846075896816079486041762383610917142842976587367255569027872034706056806400000000000000000000 : Int) = (322184364970645864528520675037162768175955132238671422778979702186240989440144403442077610306849004411233839528636995161250399361021207360292933593718160652775683157469 : Int) * 10625504871366328765466361832518546342759209238621290616166244966879062960726638171833966539370676468081757915427120802546406970268454096353900216975360000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082F02LogY) * q11EdgeS004G009082F02LogP6) / ((1 : Rat) - (q11EdgeS004G009082F02LogY ^ 2))))) + ((q11EdgeS004G009082F02LogK : Rat) * L2.lo)) = N3.frac (322184364970645864528520675037162768175955132238671422778979702186240989440144403442077610306849004411233839528636995161250399361021207360292933593718160652775683157469) (103764696009436804350257439770688929128507902720911041173498486004678349225846075896816079486041762383610917142842976587367255569027872034706056806400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (94557894063881895804969226788657359998626720874809067626931121611214804989409097753725620267576293258111313399094535205392082958935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1609924980510049812949448762502810051933213521003225850934279540436221660716157298762722202934950980012387562943503151900970753070977893386954578329600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (53127524356831643827331809162592731713796046193106453080831224834395314803633190859169832696853382340408789577135604012732034851342270481769501084876800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-34114998313849680280772074584818382643477491438700373079082533200443595521802503793660071197699040298172979920920500717002488344065693304 : Int) * 1609924980510049812949448762502810051933213521003225850934279540436221660716157298762722202934950980012387562943503151900970753070977893386954578329600000000000 + (619356107444732673349734024111080010216058848714748360465086939882265590668839829522535977189228999188910490357971507142078021314305063530040065592327 : Int) * 94557894063881895804969226788657359998626720874809067626931121611214804989409097753725620267576293258111313399094535205392082958935546875) * (53127524356831643827331809162592731713796046193106453080831224834395314803633190859169832696853382340408789577135604012732034851342270481769501084876800000000000 : Int) = (-19167573684490192861168803769997024497523088296231693352042467453311438188422432104767106405928859666498376612310464619101348207510192732679115455408774967030553 : Int) * 94557894063881895804969226788657359998626720874809067626931121611214804989409097753725620267576293258111313399094535205392082958935546875 * 1609924980510049812949448762502810051933213521003225850934279540436221660716157298762722202934950980012387562943503151900970753070977893386954578329600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082F02LogY) * q11EdgeS004G009082F02LogP6) / ((1 : Rat) - (q11EdgeS004G009082F02LogY ^ 2))))) = N3.frac (-19167573684490192861168803769997024497523088296231693352042467453311438188422432104767106405928859666498376612310464619101348207510192732679115455408774967030553) (53127524356831643827331809162592731713796046193106453080831224834395314803633190859169832696853382340408789577135604012732034851342270481769501084876800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (53127524356831643827331809162592731713796046193106453080831224834395314803633190859169832696853382340408789577135604012732034851342270481769501084876800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (766501872729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (53127524356831643827331809162592731713796046193106453080831224834395314803633190859169832696853382340408789577135604012732034851342270481769501084876800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-19167573684490192861168803769997024497523088296231693352042467453311438188422432104767106405928859666498376612310464619101348207510192732679115455408774967030553 : Int) * 766501872729 + (1 : Int) * 53127524356831643827331809162592731713796046193106453080831224834395314803633190859169832696853382340408789577135604012732034851342270481769501084876800000000000) * (53127524356831643827331809162592731713796046193106453080831224834395314803633190859169832696853382340408789577135604012732034851342270481769501084876800000000000 : Int) = (-19167573684420881191821304202673065470605765123547951422046687108871643586410311970066642670254471425225791234394135082627455066224734874261460486269574967030553 : Int) * 53127524356831643827331809162592731713796046193106453080831224834395314803633190859169832696853382340408789577135604012732034851342270481769501084876800000000000 * 766501872729 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082F02LogY) * q11EdgeS004G009082F02LogP6) / ((1 : Rat) - (q11EdgeS004G009082F02LogY ^ 2))))) + ((q11EdgeS004G009082F02LogUp - q11EdgeS004G009082F02LogDown) / q11EdgeS004G009082F02LogDown)) = N3.frac (-19167573684420881191821304202673065470605765123547951422046687108871643586410311970066642670254471425225791234394135082627455066224734874261460486269574967030553) (53127524356831643827331809162592731713796046193106453080831224834395314803633190859169832696853382340408789577135604012732034851342270481769501084876800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G009082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (53127524356831643827331809162592731713796046193106453080831224834395314803633190859169832696853382340408789577135604012732034851342270481769501084876800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (103764696009436804350257439770688929128507902720911041173498486004678349225846075896816079486041762383610917142842976587367255569027872034706056806400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-19167573684420881191821304202673065470605765123547951422046687108871643586410311970066642670254471425225791234394135082627455066224734874261460486269574967030553 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 53127524356831643827331809162592731713796046193106453080831224834395314803633190859169832696853382340408789577135604012732034851342270481769501084876800000000000) * (103764696009436804350257439770688929128507902720911041173498486004678349225846075896816079486041762383610917142842976587367255569027872034706056806400000000000000000000 : Int) = (322184365050620112108531404783628711217723223826086636848780781026282131822265116807342979561106677634002488919005527996801291080842077057998889328832527218210115785251 : Int) * 53127524356831643827331809162592731713796046193106453080831224834395314803633190859169832696853382340408789577135604012732034851342270481769501084876800000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082F02LogY) * q11EdgeS004G009082F02LogP6) / ((1 : Rat) - (q11EdgeS004G009082F02LogY ^ 2))))) + ((q11EdgeS004G009082F02LogUp - q11EdgeS004G009082F02LogDown) / q11EdgeS004G009082F02LogDown)) + ((q11EdgeS004G009082F02LogK : Rat) * L2.hi)) = N3.frac (322184365050620112108531404783628711217723223826086636848780781026282131822265116807342979561106677634002488919005527996801291080842077057998889328832527218210115785251) (103764696009436804350257439770688929128507902720911041173498486004678349225846075896816079486041762383610917142842976587367255569027872034706056806400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (103764696009436804350257439770688929128507902720911041173498486004678349225846075896816079486041762383610917142842976587367255569027872034706056806400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3413930452228 : Int) * 103764696009436804350257439770688929128507902720911041173498486004678349225846075896816079486041762383610917142842976587367255569027872034706056806400000000000000000000 ≤ (322184364970645864528520675037162768175955132238671422778979702186240989440144403442077610306849004411233839528636995161250399361021207360292933593718160652775683157469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54172534735007122811636091006531568411288529729843692432650513672792356758681734683196013665785823642274381855551244275923344591952499695518822846866121059167522258944 rfl
  have hInt115 : (322184364970645864528520675037162768175955132238671422778979702186240989440144403442077610306849004411233839528636995161250399361021207360292933593718160652775683157469 : Int) * 1099511627776 < ((3413930452228 : Int)+1) * 103764696009436804350257439770688929128507902720911041173498486004678349225846075896816079486041762383610917142842976587367255569027872034706056806400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49592161274429681538621348764157360717219372991067348740847972331885992467164341213620065820255938741336535287291732311443910977075372339187233959533878940832477741055 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082F02LogY) * q11EdgeS004G009082F02LogP6) / ((1 : Rat) - (q11EdgeS004G009082F02LogY ^ 2))))) + ((q11EdgeS004G009082F02LogK : Rat) * L2.lo))) = N3.frac (3413930452228) 1099511627776 := root129_rdn_cert (3413930452228 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (103764696009436804350257439770688929128507902720911041173498486004678349225846075896816079486041762383610917142842976587367255569027872034706056806400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3413930453076 : Int)-1) * 103764696009436804350257439770688929128507902720911041173498486004678349225846075896816079486041762383610917142842976587367255569027872034706056806400000000000000000000 < (322184365050620112108531404783628711217723223826086636848780781026282131822265116807342979561106677634002488919005527996801291080842077057998889328832527218210115785251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98090151600460101225977422434343734941048743392673698413979255086358313636300457030534192693058641388963156413015951324422442086013329624888571710029556230759462731775 rfl
  have hInt119 : (322184365050620112108531404783628711217723223826086636848780781026282131822265116807342979561106677634002488919005527996801291080842077057998889328832527218210115785251 : Int) * 1099511627776 ≤ (3413930453076 : Int) * 103764696009436804350257439770688929128507902720911041173498486004678349225846075896816079486041762383610917142842976587367255569027872034706056806400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5674544408976703124280017336345194187459159328237342759519230918320035589545618866281886792983120994647760729827025262944813483014542409817485096370443769240537268224 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082F02LogY) * q11EdgeS004G009082F02LogP6) / ((1 : Rat) - (q11EdgeS004G009082F02LogY ^ 2))))) + ((q11EdgeS004G009082F02LogUp - q11EdgeS004G009082F02LogDown) / q11EdgeS004G009082F02LogDown)) + ((q11EdgeS004G009082F02LogK : Rat) * L2.hi))) = N3.frac (3413930453076) 1099511627776 := root129_rup_cert (3413930453076 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G009082F02LogPositive.lo = N3.frac (853482613057) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G009082F02LogPositive.hi = N3.frac (853482613269) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3413930452228 : Int) * 274877906944 = (853482613057 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082F02LogY) * q11EdgeS004G009082F02LogP6) / ((1 : Rat) - (q11EdgeS004G009082F02LogY ^ 2))))) + ((q11EdgeS004G009082F02LogK : Rat) * L2.lo))) = q11EdgeS004G009082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3413930453076 : Int) * 274877906944 = (853482613269 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G009082F02LogY * q11EdgeS004G009082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082F02LogY) * q11EdgeS004G009082F02LogP6) / ((1 : Rat) - (q11EdgeS004G009082F02LogY ^ 2))))) + ((q11EdgeS004G009082F02LogUp - q11EdgeS004G009082F02LogDown) / q11EdgeS004G009082F02LogDown)) + ((q11EdgeS004G009082F02LogK : Rat) * L2.hi))) = q11EdgeS004G009082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G009082F02LogValue : QI := ⟨((853482613057 : Rat) / 274877906944), ((853482613269 : Rat) / 274877906944)⟩
theorem q11EdgeS004G009082F02LogValue_exact : logI q11EdgeS004G009082F02LogArgument = q11EdgeS004G009082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G009082F02LogArgument q11EdgeS004G009082F02LogK q11EdgeS004G009082F02LogPositive q11EdgeS004G009082F02LogValue q11EdgeS004G009082F02LogK_exact q11EdgeS004G009082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F02LogArgument = N3.frac (164223247394865292857208287489520554233561) (7361583859325835640989132708864025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7361583859325835640989132708864025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7361583859325835640989132708864024999999 rfl
  have hInt7 : (0 : Int) * 7361583859325835640989132708864025000000 < (164223247394865292857208287489520554233561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164223247394865292857208287489520554233560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G009082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082F02LogPositive.lo = N3.frac (853482613057) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G009082F02LogPositive.hi = N3.frac (853482613269) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G009082F02LogValue.lo = N3.frac (853482613057) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G009082F02LogValue.hi = N3.frac (853482613269) (274877906944) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (853482613057 : Int) * 274877906944 = (853482613057 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G009082F02LogPositive.lo = q11EdgeS004G009082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (853482613269 : Int) * 274877906944 = (853482613269 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G009082F02LogPositive.hi = q11EdgeS004G009082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G009082F02AtanMagnitude : Rat := ((401346446237717597669 : Rat) / 56073857431250000000)
def q11EdgeS004G009082F02AtanReduced : Rat := ((56073857431250000000 : Rat) / 401346446237717597669)
def q11EdgeS004G009082F02AtanRatio : Rat := ((-177051016512717597669 : Rat) / 1661459642382120390676)
def q11EdgeS004G009082F02AtanDown : Rat := ((-117167848319 : Rat) / 1099511627776)
def q11EdgeS004G009082F02AtanUp : Rat := ((-58583924159 : Rat) / 549755813888)
def q11EdgeS004G009082F02AtanIndex : Nat := 1
theorem q11EdgeS004G009082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G009082F02AtanArgument = q11EdgeS004G009082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G009082F02AtanArgument = N3.frac (401346446237717597669) (56073857431250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt5 : (0 : Int) * 56073857431250000000 ≤ (401346446237717597669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 401346446237717597669 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G009082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G009082F02AtanMagnitude = N3.frac (401346446237717597669) (56073857431250000000) := rfl
  have hInt8 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (401346446237717597669 : Int) * 56073857431250000000 = (401346446237717597669 : Int) * 56073857431250000000 := rfl
  have hBridge11 : q11EdgeS004G009082F02AtanArgument = q11EdgeS004G009082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G009082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G009082F02AtanMagnitude = q11EdgeS004G009082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G009082F02AtanMagnitude = N3.frac (401346446237717597669) (56073857431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt5 : (1 : Int) * 56073857431250000000 < (401346446237717597669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345272588806467597668 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G009082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (56073857431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (401346446237717597669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (401346446237717597669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 56073857431250000000 * (401346446237717597669 : Int) = (56073857431250000000 : Int) * 1 * (401346446237717597669 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G009082F02AtanMagnitude) = N3.frac (56073857431250000000) (401346446237717597669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G009082F02AtanReduced = N3.frac (56073857431250000000) (401346446237717597669) := rfl
  have hInt14 : (401346446237717597669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (401346446237717597669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (56073857431250000000 : Int) * 401346446237717597669 = (56073857431250000000 : Int) * 401346446237717597669 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G009082F02AtanMagnitude) = q11EdgeS004G009082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G009082F02AtanIndex_exact : atIdx q11EdgeS004G009082F02AtanReduced = q11EdgeS004G009082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G009082F02AtanReduced = N3.frac (56073857431250000000) (401346446237717597669) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (401346446237717597669 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401346446237717597668 rfl
  have hInt12 : (1 : Int) * 401346446237717597669 ≤ (56073857431250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47244413212282402331 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G009082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (401346446237717597669 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401346446237717597668 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (56073857431250000000 : Int) * 8 < (3 : Int) * 401346446237717597669 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 755448479263152793006 rfl
  have hBridge25 : q11EdgeS004G009082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G009082F02AtanIndex]
theorem q11EdgeS004G009082F02AtanRatio_exact : (q11EdgeS004G009082F02AtanReduced - (q11EdgeS004G009082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G009082F02AtanReduced * ((q11EdgeS004G009082F02AtanIndex : Rat) / 4)) = q11EdgeS004G009082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G009082F02AtanReduced = N3.frac (56073857431250000000) (401346446237717597669) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G009082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G009082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G009082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G009082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (401346446237717597669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1605385784950870390676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((56073857431250000000 : Int) * 4 - (1 : Int) * 401346446237717597669) * (1605385784950870390676 : Int) = (-177051016512717597669 : Int) * 401346446237717597669 * 4 := rfl
  have hBridge16 : (q11EdgeS004G009082F02AtanReduced - ((q11EdgeS004G009082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-177051016512717597669) (1605385784950870390676) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (401346446237717597669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (401346446237717597669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56073857431250000000 : Int) * (1 : Int) * (401346446237717597669 : Int) = (14018464357812500000 : Int) * 401346446237717597669 * 4 := rfl
  have hBridge22 : (q11EdgeS004G009082F02AtanReduced * ((q11EdgeS004G009082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (14018464357812500000) (401346446237717597669) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (401346446237717597669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (401346446237717597669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 401346446237717597669 + (14018464357812500000 : Int) * 1) * (401346446237717597669 : Int) = (415364910595530097669 : Int) * 1 * 401346446237717597669 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G009082F02AtanReduced * ((q11EdgeS004G009082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (415364910595530097669) (401346446237717597669) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1605385784950870390676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (401346446237717597669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1661459642382120390676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (415364910595530097669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-177051016512717597669 : Int) * 401346446237717597669 * (1661459642382120390676 : Int) = (-177051016512717597669 : Int) * 1605385784950870390676 * (415364910595530097669 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G009082F02AtanReduced - ((q11EdgeS004G009082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082F02AtanReduced * ((q11EdgeS004G009082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-177051016512717597669) (1661459642382120390676) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G009082F02AtanRatio = N3.frac (-177051016512717597669) (1661459642382120390676) := rfl
  have hInt35 : (1661459642382120390676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1661459642382120390676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-177051016512717597669 : Int) * 1661459642382120390676 = (-177051016512717597669 : Int) * 1661459642382120390676 := rfl
  have hBridge38 : ((q11EdgeS004G009082F02AtanReduced - ((q11EdgeS004G009082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082F02AtanReduced * ((q11EdgeS004G009082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G009082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G009082F02AtanDown_exact : rdn q11EdgeS004G009082F02AtanRatio = q11EdgeS004G009082F02AtanDown := by
  have hBridge1 : q11EdgeS004G009082F02AtanRatio = N3.frac (-177051016512717597669) (1661459642382120390676) := rfl
  have hInt2 : 0 < (1661459642382120390676 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-117167848319 : Int) * 1661459642382120390676 ≤ (-177051016512717597669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1474684953880136619500 rfl
  have hInt4 : (-177051016512717597669 : Int) * 1099511627776 < ((-117167848319 : Int)+1) * 1661459642382120390676 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186774688501983771175 rfl
  have hBridge5 : (rdn q11EdgeS004G009082F02AtanRatio) = N3.frac (-117167848319) 1099511627776 := root129_rdn_cert (-117167848319 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082F02AtanDown = N3.frac (-117167848319) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-117167848319 : Int) * 1099511627776 = (-117167848319 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G009082F02AtanRatio) = q11EdgeS004G009082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G009082F02AtanUp_exact : rup q11EdgeS004G009082F02AtanRatio = q11EdgeS004G009082F02AtanUp := by
  have hBridge1 : q11EdgeS004G009082F02AtanRatio = N3.frac (-177051016512717597669) (1661459642382120390676) := rfl
  have hInt2 : 0 < (1661459642382120390676 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-117167848318 : Int)-1) * 1661459642382120390676 < (-177051016512717597669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1474684953880136619499 rfl
  have hInt4 : (-177051016512717597669 : Int) * 1099511627776 ≤ (-117167848318 : Int) * 1661459642382120390676 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186774688501983771176 rfl
  have hBridge5 : (rup q11EdgeS004G009082F02AtanRatio) = N3.frac (-117167848318) 1099511627776 := root129_rup_cert (-117167848318 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082F02AtanUp = N3.frac (-58583924159) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-117167848318 : Int) * 549755813888 = (-58583924159 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G009082F02AtanRatio) = q11EdgeS004G009082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G009082F02AtanH0 : Rat := ((8913856114732337522733962388304377231556075425346780373403763078125081084534841682345635968490022706379628110024424487247813 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G009082F02AtanH1 : Rat := ((2450390898486788814256154126513614325078980796767087460119275534648730017702502849094168307361467707 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G009082F02AtanH2 : Rat := ((1214580269806600368398899451687155329425064766413681224419038529548207293893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G009082F02AtanH3 : Rat := ((143422604822784285680509536679523323541606311194175 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G009082F02AtanH4 : Rat := ((13174629273643583201636087 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G009082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082F02AtanP1 : Rat := ((13728304679704191125761 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G009082F02AtanP2 : Rat := ((188466349378787993694885912613038544517829121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G009082F02AtanP3 : Rat := ((2587323466143580287927639432790514447862898802577652162652819086081 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G009082F02AtanP4 : Rat := ((35519564848167381576900680010821778451297383048653189493753141077025061025426646555632641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G009082F02AtanP5 : Rat := ((487623408326152751434315835181243732998154255157636101255389215663139526767685299617275734528765241581347564801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G009082F02AtanP6 : Rat := ((6694242718457230452441051327973039628181096713256431920118265750013025970300704882241516480218069708035538507289280273395632087938561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G009082F02AtanH6_exact : hsum (-q11EdgeS004G009082F02AtanDown ^ 2) 6 0 = q11EdgeS004G009082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G009082F02AtanDown = N3.frac (-117167848319) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117167848319 : Int) * (-117167848319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13728304679704191125761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanDown) = N3.frac (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F02AtanDown ^ 2) = (q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanDown) := pow_two q11EdgeS004G009082F02AtanDown
  have hBridge8 : (q11EdgeS004G009082F02AtanDown ^ 2) = N3.frac (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F02AtanDown ^ 2)) = N3.frac (-13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G009082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G009082F02AtanH5_exact : hsum (-q11EdgeS004G009082F02AtanDown ^ 2) 5 1 = q11EdgeS004G009082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G009082F02AtanDown = N3.frac (-117167848319) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117167848319 : Int) * (-117167848319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13728304679704191125761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanDown) = N3.frac (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F02AtanDown ^ 2) = (q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanDown) := pow_two q11EdgeS004G009082F02AtanDown
  have hBridge8 : (q11EdgeS004G009082F02AtanDown ^ 2) = N3.frac (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F02AtanDown ^ 2)) = N3.frac (-13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13728304679704191125761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082F02AtanDown ^ 2)) * q11EdgeS004G009082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082F02AtanDown ^ 2)) * q11EdgeS004G009082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082F02AtanDown ^ 2)) * q11EdgeS004G009082F02AtanH6)) = q11EdgeS004G009082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082F02AtanDown ^ 2) 5 0 q11EdgeS004G009082F02AtanH6 q11EdgeS004G009082F02AtanH5 q11EdgeS004G009082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_10c39ad63a0b4ffc : q11EdgeS004G009082F02AtanH4 = N3.frac (13174629273643583201636087) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G009082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F02AtanH4_exact : hsum (-q11EdgeS004G009082F02AtanDown ^ 2) 4 2 = q11EdgeS004G009082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G009082F02AtanDown = N3.frac (-117167848319) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117167848319 : Int) * (-117167848319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13728304679704191125761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanDown) = N3.frac (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F02AtanDown ^ 2) = (q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanDown) := pow_two q11EdgeS004G009082F02AtanDown
  have hBridge8 : (q11EdgeS004G009082F02AtanDown ^ 2) = N3.frac (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F02AtanDown ^ 2)) = N3.frac (-13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F02AtanH4 = N3.frac (13174629273643583201636087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_10c39ad63a0b4ffc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13728304679704191125761 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13728304679704191125761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082F02AtanDown ^ 2)) * q11EdgeS004G009082F02AtanH5) = N3.frac (-13728304679704191125761) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13728304679704191125761 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13174629273643583201636087 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082F02AtanDown ^ 2)) * q11EdgeS004G009082F02AtanH5)) = N3.frac (13174629273643583201636087) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13174629273643583201636087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13174629273643583201636087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082F02AtanDown ^ 2)) * q11EdgeS004G009082F02AtanH5)) = q11EdgeS004G009082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082F02AtanDown ^ 2) 4 1 q11EdgeS004G009082F02AtanH5 q11EdgeS004G009082F02AtanH4 q11EdgeS004G009082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f811619022714723 : q11EdgeS004G009082F02AtanH3 = N3.frac (143422604822784285680509536679523323541606311194175) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G009082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F02AtanH3_exact : hsum (-q11EdgeS004G009082F02AtanDown ^ 2) 3 3 = q11EdgeS004G009082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G009082F02AtanDown = N3.frac (-117167848319) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117167848319 : Int) * (-117167848319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13728304679704191125761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanDown) = N3.frac (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F02AtanDown ^ 2) = (q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanDown) := pow_two q11EdgeS004G009082F02AtanDown
  have hBridge8 : (q11EdgeS004G009082F02AtanDown ^ 2) = N3.frac (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F02AtanDown ^ 2)) = N3.frac (-13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F02AtanH3 = N3.frac (143422604822784285680509536679523323541606311194175) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f811619022714723
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082F02AtanH4 = N3.frac (13174629273643583201636087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_10c39ad63a0b4ffc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13728304679704191125761 : Int) * (13174629273643583201636087 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-180865324710729031665037394198385057761572937207 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082F02AtanDown ^ 2)) * q11EdgeS004G009082F02AtanH4) = N3.frac (-180865324710729031665037394198385057761572937207) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-180865324710729031665037394198385057761572937207 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143422604822784285680509536679523323541606311194175 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082F02AtanDown ^ 2)) * q11EdgeS004G009082F02AtanH4)) = N3.frac (143422604822784285680509536679523323541606311194175) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143422604822784285680509536679523323541606311194175 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143422604822784285680509536679523323541606311194175 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082F02AtanDown ^ 2)) * q11EdgeS004G009082F02AtanH4)) = q11EdgeS004G009082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082F02AtanDown ^ 2) 3 2 q11EdgeS004G009082F02AtanH4 q11EdgeS004G009082F02AtanH3 q11EdgeS004G009082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b1b8fe785455b32c : q11EdgeS004G009082F02AtanH2 = N3.frac (1214580269806600368398899451687155329425064766413681224419038529548207293893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G009082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F02AtanH2_exact : hsum (-q11EdgeS004G009082F02AtanDown ^ 2) 2 4 = q11EdgeS004G009082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G009082F02AtanDown = N3.frac (-117167848319) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117167848319 : Int) * (-117167848319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13728304679704191125761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanDown) = N3.frac (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F02AtanDown ^ 2) = (q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanDown) := pow_two q11EdgeS004G009082F02AtanDown
  have hBridge8 : (q11EdgeS004G009082F02AtanDown ^ 2) = N3.frac (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F02AtanDown ^ 2)) = N3.frac (-13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F02AtanH2 = N3.frac (1214580269806600368398899451687155329425064766413681224419038529548207293893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b1b8fe785455b32c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082F02AtanH3 = N3.frac (143422604822784285680509536679523323541606311194175) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f811619022714723
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13728304679704191125761 : Int) * (143422604822784285680509536679523323541606311194175 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1968949216963994400465143265537440408676314824224542711846913589515642175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082F02AtanDown ^ 2)) * q11EdgeS004G009082F02AtanH3) = N3.frac (-1968949216963994400465143265537440408676314824224542711846913589515642175) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1968949216963994400465143265537440408676314824224542711846913589515642175 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1214580269806600368398899451687155329425064766413681224419038529548207293893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082F02AtanDown ^ 2)) * q11EdgeS004G009082F02AtanH3)) = N3.frac (1214580269806600368398899451687155329425064766413681224419038529548207293893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1214580269806600368398899451687155329425064766413681224419038529548207293893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1214580269806600368398899451687155329425064766413681224419038529548207293893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082F02AtanDown ^ 2)) * q11EdgeS004G009082F02AtanH3)) = q11EdgeS004G009082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082F02AtanDown ^ 2) 2 3 q11EdgeS004G009082F02AtanH3 q11EdgeS004G009082F02AtanH2 q11EdgeS004G009082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3f5c159ba5758283 : q11EdgeS004G009082F02AtanH1 = N3.frac (2450390898486788814256154126513614325078980796767087460119275534648730017702502849094168307361467707) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G009082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F02AtanH1_exact : hsum (-q11EdgeS004G009082F02AtanDown ^ 2) 1 5 = q11EdgeS004G009082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G009082F02AtanDown = N3.frac (-117167848319) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117167848319 : Int) * (-117167848319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13728304679704191125761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanDown) = N3.frac (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F02AtanDown ^ 2) = (q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanDown) := pow_two q11EdgeS004G009082F02AtanDown
  have hBridge8 : (q11EdgeS004G009082F02AtanDown ^ 2) = N3.frac (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F02AtanDown ^ 2)) = N3.frac (-13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F02AtanH1 = N3.frac (2450390898486788814256154126513614325078980796767087460119275534648730017702502849094168307361467707) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3f5c159ba5758283
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082F02AtanH2 = N3.frac (1214580269806600368398899451687155329425064766413681224419038529548207293893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b1b8fe785455b32c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13728304679704191125761 : Int) * (1214580269806600368398899451687155329425064766413681224419038529548207293893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-16674128001862330910095944112218367287142926554846489169557522385933765574136986182352903050277573 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082F02AtanDown ^ 2)) * q11EdgeS004G009082F02AtanH2) = N3.frac (-16674128001862330910095944112218367287142926554846489169557522385933765574136986182352903050277573) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-16674128001862330910095944112218367287142926554846489169557522385933765574136986182352903050277573 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2450390898486788814256154126513614325078980796767087460119275534648730017702502849094168307361467707 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082F02AtanDown ^ 2)) * q11EdgeS004G009082F02AtanH2)) = N3.frac (2450390898486788814256154126513614325078980796767087460119275534648730017702502849094168307361467707) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2450390898486788814256154126513614325078980796767087460119275534648730017702502849094168307361467707 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2450390898486788814256154126513614325078980796767087460119275534648730017702502849094168307361467707 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082F02AtanDown ^ 2)) * q11EdgeS004G009082F02AtanH2)) = q11EdgeS004G009082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082F02AtanDown ^ 2) 1 4 q11EdgeS004G009082F02AtanH2 q11EdgeS004G009082F02AtanH1 q11EdgeS004G009082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d2a7faf4e68d7bf1 : q11EdgeS004G009082F02AtanH0 = N3.frac (8913856114732337522733962388304377231556075425346780373403763078125081084534841682345635968490022706379628110024424487247813) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G009082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F02AtanH0_exact : hsum (-q11EdgeS004G009082F02AtanDown ^ 2) 0 6 = q11EdgeS004G009082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G009082F02AtanDown = N3.frac (-117167848319) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117167848319 : Int) * (-117167848319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13728304679704191125761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanDown) = N3.frac (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082F02AtanDown ^ 2) = (q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanDown) := pow_two q11EdgeS004G009082F02AtanDown
  have hBridge8 : (q11EdgeS004G009082F02AtanDown ^ 2) = N3.frac (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082F02AtanDown ^ 2)) = N3.frac (-13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082F02AtanH0 = N3.frac (8913856114732337522733962388304377231556075425346780373403763078125081084534841682345635968490022706379628110024424487247813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d2a7faf4e68d7bf1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082F02AtanH1 = N3.frac (2450390898486788814256154126513614325078980796767087460119275534648730017702502849094168307361467707) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3f5c159ba5758283
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13728304679704191125761 : Int) * (2450390898486788814256154126513614325078980796767087460119275534648730017702502849094168307361467707 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-33639712838800740423797542686058912996355146806479098554471592288262925753513057046085180625654879545776380861145577300027 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082F02AtanDown ^ 2)) * q11EdgeS004G009082F02AtanH1) = N3.frac (-33639712838800740423797542686058912996355146806479098554471592288262925753513057046085180625654879545776380861145577300027) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-33639712838800740423797542686058912996355146806479098554471592288262925753513057046085180625654879545776380861145577300027 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8913856114732337522733962388304377231556075425346780373403763078125081084534841682345635968490022706379628110024424487247813 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082F02AtanDown ^ 2)) * q11EdgeS004G009082F02AtanH1)) = N3.frac (8913856114732337522733962388304377231556075425346780373403763078125081084534841682345635968490022706379628110024424487247813) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8913856114732337522733962388304377231556075425346780373403763078125081084534841682345635968490022706379628110024424487247813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8913856114732337522733962388304377231556075425346780373403763078125081084534841682345635968490022706379628110024424487247813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082F02AtanDown ^ 2)) * q11EdgeS004G009082F02AtanH1)) = q11EdgeS004G009082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082F02AtanDown ^ 2) 0 5 q11EdgeS004G009082F02AtanH1 q11EdgeS004G009082F02AtanH0 q11EdgeS004G009082F02AtanH1_exact hBridge33
theorem q11EdgeS004G009082F02AtanP0_exact : (q11EdgeS004G009082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G009082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G009082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4d12fa0381c049c4 : q11EdgeS004G009082F02AtanP1 = N3.frac (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G009082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F02AtanP1_exact : (q11EdgeS004G009082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G009082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G009082F02AtanP1 = N3.frac (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4d12fa0381c049c4
  have hBridge2 : q11EdgeS004G009082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082F02AtanDown = N3.frac (-117167848319) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-117167848319 : Int) * (-117167848319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13728304679704191125761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanDown) = N3.frac (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F02AtanDown ^ 2) = (q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanDown) := pow_two q11EdgeS004G009082F02AtanDown
  have hBridge10 : (q11EdgeS004G009082F02AtanDown ^ 2) = N3.frac (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13728304679704191125761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13728304679704191125761 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F02AtanP0 * (q11EdgeS004G009082F02AtanDown ^ 2)) = N3.frac (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13728304679704191125761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13728304679704191125761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082F02AtanP0 * (q11EdgeS004G009082F02AtanDown ^ 2)) = q11EdgeS004G009082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F02AtanDown ^ 2) 0 q11EdgeS004G009082F02AtanP0 q11EdgeS004G009082F02AtanP1 q11EdgeS004G009082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5ca51c8d94eaf7b2 : q11EdgeS004G009082F02AtanP2 = N3.frac (188466349378787993694885912613038544517829121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G009082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F02AtanP2_exact : (q11EdgeS004G009082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G009082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G009082F02AtanP2 = N3.frac (188466349378787993694885912613038544517829121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5ca51c8d94eaf7b2
  have hBridge2 : q11EdgeS004G009082F02AtanP1 = N3.frac (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4d12fa0381c049c4
  have hBridge3 : q11EdgeS004G009082F02AtanDown = N3.frac (-117167848319) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-117167848319 : Int) * (-117167848319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13728304679704191125761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanDown) = N3.frac (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F02AtanDown ^ 2) = (q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanDown) := pow_two q11EdgeS004G009082F02AtanDown
  have hBridge10 : (q11EdgeS004G009082F02AtanDown ^ 2) = N3.frac (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13728304679704191125761 : Int) * (13728304679704191125761 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (188466349378787993694885912613038544517829121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F02AtanP1 * (q11EdgeS004G009082F02AtanDown ^ 2)) = N3.frac (188466349378787993694885912613038544517829121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (188466349378787993694885912613038544517829121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (188466349378787993694885912613038544517829121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082F02AtanP1 * (q11EdgeS004G009082F02AtanDown ^ 2)) = q11EdgeS004G009082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F02AtanDown ^ 2) 1 q11EdgeS004G009082F02AtanP1 q11EdgeS004G009082F02AtanP2 q11EdgeS004G009082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b24316494b310029 : q11EdgeS004G009082F02AtanP3 = N3.frac (2587323466143580287927639432790514447862898802577652162652819086081) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G009082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F02AtanP3_exact : (q11EdgeS004G009082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G009082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G009082F02AtanP3 = N3.frac (2587323466143580287927639432790514447862898802577652162652819086081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b24316494b310029
  have hBridge2 : q11EdgeS004G009082F02AtanP2 = N3.frac (188466349378787993694885912613038544517829121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5ca51c8d94eaf7b2
  have hBridge3 : q11EdgeS004G009082F02AtanDown = N3.frac (-117167848319) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-117167848319 : Int) * (-117167848319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13728304679704191125761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanDown) = N3.frac (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F02AtanDown ^ 2) = (q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanDown) := pow_two q11EdgeS004G009082F02AtanDown
  have hBridge10 : (q11EdgeS004G009082F02AtanDown ^ 2) = N3.frac (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (188466349378787993694885912613038544517829121 : Int) * (13728304679704191125761 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2587323466143580287927639432790514447862898802577652162652819086081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F02AtanP2 * (q11EdgeS004G009082F02AtanDown ^ 2)) = N3.frac (2587323466143580287927639432790514447862898802577652162652819086081) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2587323466143580287927639432790514447862898802577652162652819086081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2587323466143580287927639432790514447862898802577652162652819086081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082F02AtanP2 * (q11EdgeS004G009082F02AtanDown ^ 2)) = q11EdgeS004G009082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F02AtanDown ^ 2) 2 q11EdgeS004G009082F02AtanP2 q11EdgeS004G009082F02AtanP3 q11EdgeS004G009082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dbd66a83287bb5ca : q11EdgeS004G009082F02AtanP4 = N3.frac (35519564848167381576900680010821778451297383048653189493753141077025061025426646555632641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G009082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F02AtanP4_exact : (q11EdgeS004G009082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G009082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G009082F02AtanP4 = N3.frac (35519564848167381576900680010821778451297383048653189493753141077025061025426646555632641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dbd66a83287bb5ca
  have hBridge2 : q11EdgeS004G009082F02AtanP3 = N3.frac (2587323466143580287927639432790514447862898802577652162652819086081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b24316494b310029
  have hBridge3 : q11EdgeS004G009082F02AtanDown = N3.frac (-117167848319) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-117167848319 : Int) * (-117167848319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13728304679704191125761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanDown) = N3.frac (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F02AtanDown ^ 2) = (q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanDown) := pow_two q11EdgeS004G009082F02AtanDown
  have hBridge10 : (q11EdgeS004G009082F02AtanDown ^ 2) = N3.frac (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2587323466143580287927639432790514447862898802577652162652819086081 : Int) * (13728304679704191125761 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (35519564848167381576900680010821778451297383048653189493753141077025061025426646555632641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F02AtanP3 * (q11EdgeS004G009082F02AtanDown ^ 2)) = N3.frac (35519564848167381576900680010821778451297383048653189493753141077025061025426646555632641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35519564848167381576900680010821778451297383048653189493753141077025061025426646555632641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (35519564848167381576900680010821778451297383048653189493753141077025061025426646555632641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082F02AtanP3 * (q11EdgeS004G009082F02AtanDown ^ 2)) = q11EdgeS004G009082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F02AtanDown ^ 2) 3 q11EdgeS004G009082F02AtanP3 q11EdgeS004G009082F02AtanP4 q11EdgeS004G009082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dd29768029efc91a : q11EdgeS004G009082F02AtanP5 = N3.frac (487623408326152751434315835181243732998154255157636101255389215663139526767685299617275734528765241581347564801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G009082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F02AtanP5_exact : (q11EdgeS004G009082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G009082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G009082F02AtanP5 = N3.frac (487623408326152751434315835181243732998154255157636101255389215663139526767685299617275734528765241581347564801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dd29768029efc91a
  have hBridge2 : q11EdgeS004G009082F02AtanP4 = N3.frac (35519564848167381576900680010821778451297383048653189493753141077025061025426646555632641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dbd66a83287bb5ca
  have hBridge3 : q11EdgeS004G009082F02AtanDown = N3.frac (-117167848319) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-117167848319 : Int) * (-117167848319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13728304679704191125761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanDown) = N3.frac (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F02AtanDown ^ 2) = (q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanDown) := pow_two q11EdgeS004G009082F02AtanDown
  have hBridge10 : (q11EdgeS004G009082F02AtanDown ^ 2) = N3.frac (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35519564848167381576900680010821778451297383048653189493753141077025061025426646555632641 : Int) * (13728304679704191125761 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (487623408326152751434315835181243732998154255157636101255389215663139526767685299617275734528765241581347564801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F02AtanP4 * (q11EdgeS004G009082F02AtanDown ^ 2)) = N3.frac (487623408326152751434315835181243732998154255157636101255389215663139526767685299617275734528765241581347564801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (487623408326152751434315835181243732998154255157636101255389215663139526767685299617275734528765241581347564801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (487623408326152751434315835181243732998154255157636101255389215663139526767685299617275734528765241581347564801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082F02AtanP4 * (q11EdgeS004G009082F02AtanDown ^ 2)) = q11EdgeS004G009082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F02AtanDown ^ 2) 4 q11EdgeS004G009082F02AtanP4 q11EdgeS004G009082F02AtanP5 q11EdgeS004G009082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_09d8e2194f5463bd : q11EdgeS004G009082F02AtanP6 = N3.frac (6694242718457230452441051327973039628181096713256431920118265750013025970300704882241516480218069708035538507289280273395632087938561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G009082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F02AtanP6_exact : (q11EdgeS004G009082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G009082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G009082F02AtanP6 = N3.frac (6694242718457230452441051327973039628181096713256431920118265750013025970300704882241516480218069708035538507289280273395632087938561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_09d8e2194f5463bd
  have hBridge2 : q11EdgeS004G009082F02AtanP5 = N3.frac (487623408326152751434315835181243732998154255157636101255389215663139526767685299617275734528765241581347564801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dd29768029efc91a
  have hBridge3 : q11EdgeS004G009082F02AtanDown = N3.frac (-117167848319) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-117167848319 : Int) * (-117167848319 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13728304679704191125761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanDown) = N3.frac (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082F02AtanDown ^ 2) = (q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanDown) := pow_two q11EdgeS004G009082F02AtanDown
  have hBridge10 : (q11EdgeS004G009082F02AtanDown ^ 2) = N3.frac (13728304679704191125761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (487623408326152751434315835181243732998154255157636101255389215663139526767685299617275734528765241581347564801 : Int) * (13728304679704191125761 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6694242718457230452441051327973039628181096713256431920118265750013025970300704882241516480218069708035538507289280273395632087938561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082F02AtanP5 * (q11EdgeS004G009082F02AtanDown ^ 2)) = N3.frac (6694242718457230452441051327973039628181096713256431920118265750013025970300704882241516480218069708035538507289280273395632087938561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6694242718457230452441051327973039628181096713256431920118265750013025970300704882241516480218069708035538507289280273395632087938561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6694242718457230452441051327973039628181096713256431920118265750013025970300704882241516480218069708035538507289280273395632087938561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082F02AtanP5 * (q11EdgeS004G009082F02AtanDown ^ 2)) = q11EdgeS004G009082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082F02AtanDown ^ 2) 5 q11EdgeS004G009082F02AtanP5 q11EdgeS004G009082F02AtanP6 q11EdgeS004G009082F02AtanP5_exact hBridge19
def q11EdgeS004G009082F02AtanSeries : QI := ⟨((-16414100172808856681981316898049725522606870837722833354898895976179837321524249178190239529441796416644522453284796008976431683362287704746783371749467722490871 : Rat) / (45045 * 2 ^ 520)), ((-16414100172662801972925286932681712220333013729782276386202448390260637357758368015350907749619440718887453861623634654086472892350151915660421798866296717827081 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G009082F02AtanShifted : QI := ⟨((2046836870239780336164309355053499735343095122768655366901817263267397806753881657631683545097170646766014644211147576137812781002068161734900276312449480530625223322309534649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2046836870253709198675491641885221672225611681361945536252283924626627386291469278305658972011242980542958737026046694114851269710446480935095944803109026513398755913592691783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G009082F02AtanPositive : QI := ⟨((21114536108206787731297476985980176784703821132569981021635498402045989767893232374302946975688644370943718088971806400295377945749285614472007827175505917630086163818553320377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21114536108220716593882384212778239576853709756110070792891764383887224274151957424814867576032240987383020632441115694651847279800926905371508591326720167377903288172468198471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G009082F02AtanValue : QI := ⟨((393619818081 : Rat) / 274877906944), ((787239636163 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_213f48d0a100d559 : q11EdgeS004G009082F02AtanSeries.lo = N3.frac (-16414100172808856681981316898049725522606870837722833354898895976179837321524249178190239529441796416644522453284796008976431683362287704746783371749467722490871) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_72392631e49fc849 : q11EdgeS004G009082F02AtanSeries.hi = N3.frac (-16414100172662801972925286932681712220333013729782276386202448390260637357758368015350907749619440718887453861623634654086472892350151915660421798866296717827081) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F02AtanSeries_exact : atser q11EdgeS004G009082F02AtanRatio = q11EdgeS004G009082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G009082F02AtanRatio q11EdgeS004G009082F02AtanDown q11EdgeS004G009082F02AtanUp q11EdgeS004G009082F02AtanH0 q11EdgeS004G009082F02AtanP6 q11EdgeS004G009082F02AtanSeries
    q11EdgeS004G009082F02AtanDown_exact q11EdgeS004G009082F02AtanUp_exact q11EdgeS004G009082F02AtanH0_exact q11EdgeS004G009082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F02AtanDown = N3.frac (-117167848319) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G009082F02AtanUp = N3.frac (-58583924159) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G009082F02AtanH0 = N3.frac (8913856114732337522733962388304377231556075425346780373403763078125081084534841682345635968490022706379628110024424487247813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d2a7faf4e68d7bf1
  have hBridge7 : q11EdgeS004G009082F02AtanP6 = N3.frac (6694242718457230452441051327973039628181096713256431920118265750013025970300704882241516480218069708035538507289280273395632087938561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_09d8e2194f5463bd
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-117167848319 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117167848318 rfl
  have hBridge11 : q11EdgeS004G009082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-117167848319 : Int) * (8913856114732337522733962388304377231556075425346780373403763078125081084534841682345635968490022706379628110024424487247813 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1044417341188349184148005119302698251070719385779954970765978294081572047422354346907752255287629643925954140026970411707121103348476347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanH0) = N3.frac (-1044417341188349184148005119302698251070719385779954970765978294081572047422354346907752255287629643925954140026970411707121103348476347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G009082F02AtanDown) = N3.frac (117167848319) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-117167848319) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (117167848319 : Int) * (6694242718457230452441051327973039628181096713256431920118265750013025970300704882241516480218069708035538507289280273395632087938561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (784350015446766999340440845284838628876098897561899051767566885938858999162400788461256759678729555594076591283554066927898271556714584639128959 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G009082F02AtanDown) * q11EdgeS004G009082F02AtanP6) = N3.frac (784350015446766999340440845284838628876098897561899051767566885938858999162400788461256759678729555594076591283554066927898271556714584639128959) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (784350015446766999340440845284838628876098897561899051767566885938858999162400788461256759678729555594076591283554066927898271556714584639128959 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (784350015446766999340440845284838628876098897561899051767566885938858999162400788461256759678729555594076591283554066927898271556714584639128959 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G009082F02AtanDown) * q11EdgeS004G009082F02AtanP6) / (13 : Rat)) = N3.frac (784350015446766999340440845284838628876098897561899051767566885938858999162400788461256759678729555594076591283554066927898271556714584639128959) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1044417341188349184148005119302698251070719385779954970765978294081572047422354346907752255287629643925954140026970411707121103348476347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (784350015446766999340440845284838628876098897561899051767566885938858999162400788461256759678729555594076591283554066927898271556714584639128959 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-16414100172808856681981316898049725522606870837722833354898895976179837321524249178190239529441796416644522453284796008976431683362287704746783371749467722490871 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanH0) - (((-q11EdgeS004G009082F02AtanDown) * q11EdgeS004G009082F02AtanP6) / (13 : Rat))) = N3.frac (-16414100172808856681981316898049725522606870837722833354898895976179837321524249178190239529441796416644522453284796008976431683362287704746783371749467722490871) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1044417341188349184148005119302698251070719385779954970765978294081572047422354346907752255287629643925954140026970411707121103348476347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (784350015446766999340440845284838628876098897561899051767566885938858999162400788461256759678729555594076591283554066927898271556714584639128959 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-16414100172803421136374270802744296267549046906024721989538792015751088083004692885326044091977759907299948857464529058198836653678477369724895339677918558805001 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanH0) + (((-q11EdgeS004G009082F02AtanDown) * q11EdgeS004G009082F02AtanP6) / (13 : Rat))) = N3.frac (-16414100172803421136374270802744296267549046906024721989538792015751088083004692885326044091977759907299948857464529058198836653678477369724895339677918558805001) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-58583924159 : Int) * 1099511627776 - (-117167848319 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G009082F02AtanUp - q11EdgeS004G009082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-16414100172803421136374270802744296267549046906024721989538792015751088083004692885326044091977759907299948857464529058198836653678477369724895339677918558805001 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-16414100172662801972925286932681712220333013729782276386202448390260637357758368015350907749619440718887453861623634654086472892350151915660421798866296717827081 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanH0) + (((-q11EdgeS004G009082F02AtanDown) * q11EdgeS004G009082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G009082F02AtanUp - q11EdgeS004G009082F02AtanDown)) = N3.frac (-16414100172662801972925286932681712220333013729782276386202448390260637357758368015350907749619440718887453861623634654086472892350151915660421798866296717827081) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G009082F02AtanSeries.lo = N3.frac (-16414100172808856681981316898049725522606870837722833354898895976179837321524249178190239529441796416644522453284796008976431683362287704746783371749467722490871) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_213f48d0a100d559
  have hBridge53 : q11EdgeS004G009082F02AtanSeries.hi = N3.frac (-16414100172662801972925286932681712220333013729782276386202448390260637357758368015350907749619440718887453861623634654086472892350151915660421798866296717827081) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72392631e49fc849
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-16414100172808856681981316898049725522606870837722833354898895976179837321524249178190239529441796416644522453284796008976431683362287704746783371749467722490871 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-16414100172808856681981316898049725522606870837722833354898895976179837321524249178190239529441796416644522453284796008976431683362287704746783371749467722490871 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanH0) - (((-q11EdgeS004G009082F02AtanDown) * q11EdgeS004G009082F02AtanP6) / (13 : Rat))) = q11EdgeS004G009082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-16414100172662801972925286932681712220333013729782276386202448390260637357758368015350907749619440718887453861623634654086472892350151915660421798866296717827081 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-16414100172662801972925286932681712220333013729782276386202448390260637357758368015350907749619440718887453861623634654086472892350151915660421798866296717827081 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G009082F02AtanDown * q11EdgeS004G009082F02AtanH0) + (((-q11EdgeS004G009082F02AtanDown) * q11EdgeS004G009082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G009082F02AtanUp - q11EdgeS004G009082F02AtanDown)) = q11EdgeS004G009082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_01e0337ec78ed742 : q11EdgeS004G009082F02AtanShifted.lo = N3.frac (2046836870239780336164309355053499735343095122768655366901817263267397806753881657631683545097170646766014644211147576137812781002068161734900276312449480530625223322309534649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a9fda43e54f348ba : q11EdgeS004G009082F02AtanShifted.hi = N3.frac (2046836870253709198675491641885221672225611681361945536252283924626627386291469278305658972011242980542958737026046694114851269710446480935095944803109026513398755913592691783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F02AtanShifted_exact : atanS q11EdgeS004G009082F02AtanReduced = q11EdgeS004G009082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G009082F02AtanReduced q11EdgeS004G009082F02AtanRatio q11EdgeS004G009082F02AtanIndex q11EdgeS004G009082F02AtanSeries q11EdgeS004G009082F02AtanShifted
    q11EdgeS004G009082F02AtanIndex_exact q11EdgeS004G009082F02AtanRatio_exact q11EdgeS004G009082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G009082F02AtanSeries.lo = N3.frac (-16414100172808856681981316898049725522606870837722833354898895976179837321524249178190239529441796416644522453284796008976431683362287704746783371749467722490871) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_213f48d0a100d559
  have hBridge9 : q11EdgeS004G009082F02AtanSeries.hi = N3.frac (-16414100172662801972925286932681712220333013729782276386202448390260637357758368015350907749619440718887453861623634654086472892350151915660421798866296717827081) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_72392631e49fc849
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-16414100172808856681981316898049725522606870837722833354898895976179837321524249178190239529441796416644522453284796008976431683362287704746783371749467722490871 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2046836870239780336164309355053499735343095122768655366901817263267397806753881657631683545097170646766014644211147576137812781002068161734900276312449480530625223322309534649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G009082F02AtanSeries.lo) = N3.frac (2046836870239780336164309355053499735343095122768655366901817263267397806753881657631683545097170646766014644211147576137812781002068161734900276312449480530625223322309534649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-16414100172662801972925286932681712220333013729782276386202448390260637357758368015350907749619440718887453861623634654086472892350151915660421798866296717827081 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2046836870253709198675491641885221672225611681361945536252283924626627386291469278305658972011242980542958737026046694114851269710446480935095944803109026513398755913592691783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G009082F02AtanSeries.hi) = N3.frac (2046836870253709198675491641885221672225611681361945536252283924626627386291469278305658972011242980542958737026046694114851269710446480935095944803109026513398755913592691783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G009082F02AtanShifted.lo = N3.frac (2046836870239780336164309355053499735343095122768655366901817263267397806753881657631683545097170646766014644211147576137812781002068161734900276312449480530625223322309534649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01e0337ec78ed742
  have hBridge21 : q11EdgeS004G009082F02AtanShifted.hi = N3.frac (2046836870253709198675491641885221672225611681361945536252283924626627386291469278305658972011242980542958737026046694114851269710446480935095944803109026513398755913592691783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9fda43e54f348ba
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2046836870239780336164309355053499735343095122768655366901817263267397806753881657631683545097170646766014644211147576137812781002068161734900276312449480530625223322309534649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2046836870239780336164309355053499735343095122768655366901817263267397806753881657631683545097170646766014644211147576137812781002068161734900276312449480530625223322309534649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G009082F02AtanSeries.lo) = q11EdgeS004G009082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2046836870253709198675491641885221672225611681361945536252283924626627386291469278305658972011242980542958737026046694114851269710446480935095944803109026513398755913592691783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2046836870253709198675491641885221672225611681361945536252283924626627386291469278305658972011242980542958737026046694114851269710446480935095944803109026513398755913592691783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G009082F02AtanSeries.hi) = q11EdgeS004G009082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G009082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2d34f4f4d6955ac9 : q11EdgeS004G009082F02AtanPositive.lo = N3.frac (21114536108206787731297476985980176784703821132569981021635498402045989767893232374302946975688644370943718088971806400295377945749285614472007827175505917630086163818553320377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_39005486ff2acdb2 : q11EdgeS004G009082F02AtanPositive.hi = N3.frac (21114536108220716593882384212778239576853709756110070792891764383887224274151957424814867576032240987383020632441115694651847279800926905371508591326720167377903288172468198471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082F02AtanPositive_exact : atanP q11EdgeS004G009082F02AtanMagnitude = q11EdgeS004G009082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G009082F02AtanMagnitude q11EdgeS004G009082F02AtanReduced q11EdgeS004G009082F02AtanShifted q11EdgeS004G009082F02AtanPositive
    q11EdgeS004G009082F02AtanReduced_exact q11EdgeS004G009082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F02AtanMagnitude = N3.frac (401346446237717597669) (56073857431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt7 : (1 : Int) * 56073857431250000000 < (401346446237717597669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345272588806467597668 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G009082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G009082F02AtanShifted.lo = N3.frac (2046836870239780336164309355053499735343095122768655366901817263267397806753881657631683545097170646766014644211147576137812781002068161734900276312449480530625223322309534649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01e0337ec78ed742
  have hBridge24 : q11EdgeS004G009082F02AtanShifted.hi = N3.frac (2046836870253709198675491641885221672225611681361945536252283924626627386291469278305658972011242980542958737026046694114851269710446480935095944803109026513398755913592691783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9fda43e54f348ba
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2046836870253709198675491641885221672225611681361945536252283924626627386291469278305658972011242980542958737026046694114851269710446480935095944803109026513398755913592691783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21114536108206787731297476985980176784703821132569981021635498402045989767893232374302946975688644370943718088971806400295377945749285614472007827175505917630086163818553320377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G009082F02AtanShifted.hi) = N3.frac (21114536108206787731297476985980176784703821132569981021635498402045989767893232374302946975688644370943718088971806400295377945749285614472007827175505917630086163818553320377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2046836870239780336164309355053499735343095122768655366901817263267397806753881657631683545097170646766014644211147576137812781002068161734900276312449480530625223322309534649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21114536108220716593882384212778239576853709756110070792891764383887224274151957424814867576032240987383020632441115694651847279800926905371508591326720167377903288172468198471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G009082F02AtanShifted.lo) = N3.frac (21114536108220716593882384212778239576853709756110070792891764383887224274151957424814867576032240987383020632441115694651847279800926905371508591326720167377903288172468198471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G009082F02AtanPositive.lo = N3.frac (21114536108206787731297476985980176784703821132569981021635498402045989767893232374302946975688644370943718088971806400295377945749285614472007827175505917630086163818553320377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d34f4f4d6955ac9
  have hBridge46 : q11EdgeS004G009082F02AtanPositive.hi = N3.frac (21114536108220716593882384212778239576853709756110070792891764383887224274151957424814867576032240987383020632441115694651847279800926905371508591326720167377903288172468198471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39005486ff2acdb2
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21114536108206787731297476985980176784703821132569981021635498402045989767893232374302946975688644370943718088971806400295377945749285614472007827175505917630086163818553320377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21114536108206787731297476985980176784703821132569981021635498402045989767893232374302946975688644370943718088971806400295377945749285614472007827175505917630086163818553320377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G009082F02AtanShifted.hi) = q11EdgeS004G009082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21114536108220716593882384212778239576853709756110070792891764383887224274151957424814867576032240987383020632441115694651847279800926905371508591326720167377903288172468198471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21114536108220716593882384212778239576853709756110070792891764383887224274151957424814867576032240987383020632441115694651847279800926905371508591326720167377903288172468198471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G009082F02AtanShifted.lo) = q11EdgeS004G009082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G009082F02AtanValue_exact : atanI q11EdgeS004G009082F02AtanArgument = q11EdgeS004G009082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G009082F02AtanArgument q11EdgeS004G009082F02AtanMagnitude q11EdgeS004G009082F02AtanPositive q11EdgeS004G009082F02AtanValue
    q11EdgeS004G009082F02AtanMagnitude_exact q11EdgeS004G009082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F02AtanArgument = N3.frac (401346446237717597669) (56073857431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (56073857431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56073857431249999999 rfl
  have hInt7 : (0 : Int) * 56073857431250000000 ≤ (401346446237717597669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 401346446237717597669 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G009082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082F02AtanPositive.lo = N3.frac (21114536108206787731297476985980176784703821132569981021635498402045989767893232374302946975688644370943718088971806400295377945749285614472007827175505917630086163818553320377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d34f4f4d6955ac9
  have hBridge10 : q11EdgeS004G009082F02AtanPositive.hi = N3.frac (21114536108220716593882384212778239576853709756110070792891764383887224274151957424814867576032240987383020632441115694651847279800926905371508591326720167377903288172468198471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39005486ff2acdb2
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1574479272324 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21114536108206787731297476985980176784703821132569981021635498402045989767893232374302946975688644370943718088971806400295377945749285614472007827175505917630086163818553320377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2586279986240765896501511158784729903010531235993561609128717564253937300409988191678449393752973818873313980767501920852027121014223531210889469652872003272957197164899991552 rfl
  have hInt13 : (21114536108206787731297476985980176784703821132569981021635498402045989767893232374302946975688644370943718088971806400295377945749285614472007827175505917630086163818553320377 : Int) * 1099511627776 < ((1574479272324 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12158708007027405156972901830575190478149332860407423735098768403335097385494868340793240737129061457012855087885092419008992011096717221797828882873472188727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G009082F02AtanPositive.lo) = N3.frac (1574479272324) 1099511627776 := root129_rdn_cert (1574479272324 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1574479272326 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21114536108220716593882384212778239576853709756110070792891764383887224274151957424814867576032240987383020632441115694651847279800926905371508591326720167377903288172468198471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3156238366772162789711127209608404567518843126737082398771841170535342705294773035061819902374399215064405448402435460337828990267303195859617864275531712413317128443444330495 rfl
  have hInt17 : (21114536108220716593882384212778239576853709756110070792891764383887224274151957424814867576032240987383020632441115694651847279800926905371508591326720167377903288172468198471 : Int) * 1099511627776 ≤ (1574479272326 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11588749626496008263763285779751515813641020969663902945455644797053691980610083497409870228507636060821763620250158879523190141843637557149100488250812479586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G009082F02AtanPositive.hi) = N3.frac (1574479272326) 1099511627776 := root129_rup_cert (1574479272326 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G009082F02AtanValue.lo = N3.frac (393619818081) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G009082F02AtanValue.hi = N3.frac (787239636163) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1574479272324 : Int) * 274877906944 = (393619818081 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G009082F02AtanPositive.lo) = q11EdgeS004G009082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1574479272326 : Int) * 549755813888 = (787239636163 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G009082F02AtanPositive.hi) = q11EdgeS004G009082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G009082F02 : EV := ⟨⟨((3870486427309 : Rat) / 1099511627776), ((3870486429295 : Rat) / 1099511627776)⟩, ⟨((853482613057 : Rat) / 549755813888), ((853482613269 : Rat) / 549755813888)⟩, ⟨((393619818081 : Rat) / 274877906944), ((787239636163 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G009082F02AtU_exact : edge q11EdgeS004G009082F02U q11EdgeS004G009082Y = q11EdgeS004G009082F02 := by
  refine q11Edge082_exact q11EdgeS004G009082F02U q11EdgeS004G009082Y q11EdgeS004G009082F02LogArgument q11EdgeS004G009082F02AtanArgument q11EdgeS004G009082F02LogValue q11EdgeS004G009082F02AtanValue q11EdgeS004G009082F02
    q11EdgeS004G009082F02LogArgument_exact q11EdgeS004G009082F02AtanArgument_exact q11EdgeS004G009082F02LogValue_exact q11EdgeS004G009082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082F02U = N3.frac (401346446237717597669) (85799672839270405000) := rfl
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
  have hInt18 : (0 : Int) * 85799672839270405000 ≤ (401346446237717597669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 401346446237717597669 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G009082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17159934567854081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17159934567854080 rfl
  have hInt22 : (0 : Int) * 17159934567854081 ≤ (11214771486250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11214771486250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G009082F02LogValue.lo = N3.frac (853482613057) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G009082F02LogValue.hi = N3.frac (853482613269) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (853482613057 : Int) * (549755813888 : Int) = (853482613057 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F02LogValue.lo) = N3.frac (853482613057) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (853482613269 : Int) * (549755813888 : Int) = (853482613269 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F02LogValue.hi) = N3.frac (853482613269) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G009082F02AtanValue.lo = N3.frac (393619818081) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G009082F02AtanValue.hi = N3.frac (787239636163) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((853482613057 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (303726799169 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F02LogValue.lo) - (1 : Rat)) = N3.frac (303726799169) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (47168868973077229308886384640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (401346446237717597669 : Int) * (303726799169 : Int) * (47168868973077229308886384640000 : Int) = (121899671473635108420149505537061 : Int) * 85799672839270405000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F02LogValue.lo) - (1 : Rat))) = N3.frac (121899671473635108420149505537061) (47168868973077229308886384640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (294805431081732683180539904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11214771486250000 : Int) * (393619818081 : Int) * (294805431081732683180539904 : Int) = (275897269514856937055390625 : Int) * 17159934567854081 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G009082Y * q11EdgeS004G009082F02AtanValue.lo) = N3.frac (275897269514856937055390625) (294805431081732683180539904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (47168868973077229308886384640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (294805431081732683180539904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (47168868973077229308886384640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((121899671473635108420149505537061 : Int) * 294805431081732683180539904 + (275897269514856937055390625 : Int) * 47168868973077229308886384640000) * (47168868973077229308886384640000 : Int) = (166043234596012218349012005537061 : Int) * 47168868973077229308886384640000 * 294805431081732683180539904 := rfl
  have hBridge57 : ((q11EdgeS004G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082F02AtanValue.lo)) = N3.frac (166043234596012218349012005537061) (47168868973077229308886384640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((853482613269 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (303726799381 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F02LogValue.hi) - (1 : Rat)) = N3.frac (303726799381) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (47168868973077229308886384640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (401346446237717597669 : Int) * (303726799381 : Int) * (47168868973077229308886384640000 : Int) = (121899671558720555022545636242889 : Int) * 85799672839270405000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F02LogValue.hi) - (1 : Rat))) = N3.frac (121899671558720555022545636242889) (47168868973077229308886384640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (589610862163465366361079808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11214771486250000 : Int) * (787239636163 : Int) * (589610862163465366361079808 : Int) = (551794539030414797328671875 : Int) * 17159934567854081 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G009082Y * q11EdgeS004G009082F02AtanValue.hi) = N3.frac (551794539030414797328671875) (589610862163465366361079808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (47168868973077229308886384640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (589610862163465366361079808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (47168868973077229308886384640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((121899671558720555022545636242889 : Int) * 589610862163465366361079808 + (551794539030414797328671875 : Int) * 47168868973077229308886384640000) * (47168868973077229308886384640000 : Int) = (166043234681153738808839386242889 : Int) * 47168868973077229308886384640000 * 589610862163465366361079808 := rfl
  have hBridge77 : ((q11EdgeS004G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082F02AtanValue.hi)) = N3.frac (166043234681153738808839386242889) (47168868973077229308886384640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (47168868973077229308886384640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3870486427309 : Int) * 47168868973077229308886384640000 ≤ (166043234596012218349012005537061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41606979814719398753091071246336 rfl
  have hInt80 : (166043234596012218349012005537061 : Int) * 1099511627776 < ((3870486427309 : Int)+1) * 47168868973077229308886384640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5561889158357830555795313393663 rfl
  have hBridge81 : (rdn ((q11EdgeS004G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082F02AtanValue.lo))) = N3.frac (3870486427309) 1099511627776 := root129_rdn_cert (3870486427309 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (47168868973077229308886384640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3870486429295 : Int)-1) * 47168868973077229308886384640000 < (166043234681153738808839386242889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25493820364830596453017650724863 rfl
  have hInt84 : (166043234681153738808839386242889 : Int) * 1099511627776 ≤ (3870486429295 : Int) * 47168868973077229308886384640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21675048608246632855868733915136 rfl
  have hBridge85 : (rup ((q11EdgeS004G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082F02AtanValue.hi))) = N3.frac (3870486429295) 1099511627776 := root129_rup_cert (3870486429295 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G009082F02.g.lo = N3.frac (3870486427309) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3870486427309 : Int) * 1099511627776 = (3870486427309 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082F02AtanValue.lo))) = q11EdgeS004G009082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G009082F02.g.hi = N3.frac (3870486429295) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3870486429295 : Int) * 1099511627776 = (3870486429295 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G009082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082F02AtanValue.hi))) = q11EdgeS004G009082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G009082F02.l.lo = N3.frac (853482613057) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (853482613057 : Int) * 549755813888 = (853482613057 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F02LogValue.lo) = q11EdgeS004G009082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G009082F02.l.hi = N3.frac (853482613269) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (853482613269 : Int) * 549755813888 = (853482613269 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082F02LogValue.hi) = q11EdgeS004G009082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G009082F02.a.lo = N3.frac (393619818081) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (393619818081 : Int) * 274877906944 = (393619818081 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G009082F02AtanValue.lo = q11EdgeS004G009082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G009082F02.a.hi = N3.frac (787239636163) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (787239636163 : Int) * 549755813888 = (787239636163 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G009082F02AtanValue.hi = q11EdgeS004G009082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G009082F02_exact : edge (q11EdgeS004G009082X + frequencyEdge 2) q11EdgeS004G009082Y = q11EdgeS004G009082F02 := by
  rw [q11EdgeS004G009082F02U_exact]
  exact q11EdgeS004G009082F02AtU_exact

end Li2Lean.P0.Q11Data
end
