/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G011.Coordinates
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
def q11EdgeS004G011082P05U : Rat := ((3554514672322712620517 : Rat) / 2767250612248622102500)
def q11EdgeS004G011082P05LogArgument : Rat := ((16138296894989938992339257886288949249347289 : Rat) / 7657675950990373874661516409851520506250000)
def q11EdgeS004G011082P05AtanArgument : Rat := ((3554514672322712620517 : Rat) / 1871823266025000000000)
theorem q11EdgeS004G011082P05U_exact : q11EdgeS004G011082X - pinnedEdge 5 = q11EdgeS004G011082P05U := by
  have hBridge1 : q11EdgeS004G011082X = N3.frac (11951717916080513920409) (5534501224497244205000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5534501224497244205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2767250612248622102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11951717916080513920409 : Int) * 32 - (28 : Int) * 5534501224497244205000) * (2767250612248622102500 : Int) = (3554514672322712620517 : Int) * 5534501224497244205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G011082X - pinnedEdge 5) = N3.frac (3554514672322712620517) (2767250612248622102500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G011082P05U = N3.frac (3554514672322712620517) (2767250612248622102500) := rfl
  have hInt9 : (2767250612248622102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2767250612248622102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3554514672322712620517 : Int) * 2767250612248622102500 = (3554514672322712620517 : Int) * 2767250612248622102500 := rfl
  have hBridge12 : (q11EdgeS004G011082X - pinnedEdge 5) = q11EdgeS004G011082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G011082P05LogArgument_exact : q11EdgeS004G011082P05U ^ 2 + q11EdgeS004G011082Y ^ 2 = q11EdgeS004G011082P05LogArgument := by
  have hBridge1 : q11EdgeS004G011082P05U = N3.frac (3554514672322712620517) (2767250612248622102500) := rfl
  have hInt2 : (2767250612248622102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2767250612248622102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7657675950990373874661516409851520506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3554514672322712620517 : Int) * (3554514672322712620517 : Int) * (7657675950990373874661516409851520506250000 : Int) = (12634574555757441073038632886288949249347289 : Int) * 2767250612248622102500 * 2767250612248622102500 := rfl
  have hBridge6 : (q11EdgeS004G011082P05U * q11EdgeS004G011082P05U) = N3.frac (12634574555757441073038632886288949249347289) (7657675950990373874661516409851520506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P05U ^ 2) = (q11EdgeS004G011082P05U * q11EdgeS004G011082P05U) := pow_two q11EdgeS004G011082P05U
  have hBridge8 : (q11EdgeS004G011082P05U ^ 2) = N3.frac (12634574555757441073038632886288949249347289) (7657675950990373874661516409851520506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082Y = N3.frac (748729306410000000) (1106900244899448841) := rfl
  have hInt10 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1225228152158459819945842625576243281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (748729306410000000 : Int) * (748729306410000000 : Int) * (1225228152158459819945842625576243281 : Int) = (560595574277199667088100000000000000 : Int) * 1106900244899448841 * 1106900244899448841 := rfl
  have hBridge14 : (q11EdgeS004G011082Y * q11EdgeS004G011082Y) = N3.frac (560595574277199667088100000000000000) (1225228152158459819945842625576243281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G011082Y ^ 2) = (q11EdgeS004G011082Y * q11EdgeS004G011082Y) := pow_two q11EdgeS004G011082Y
  have hBridge16 : (q11EdgeS004G011082Y ^ 2) = N3.frac (560595574277199667088100000000000000) (1225228152158459819945842625576243281) := hBridge15.trans hBridge14
  have hInt17 : (7657675950990373874661516409851520506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1225228152158459819945842625576243281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7657675950990373874661516409851520506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((12634574555757441073038632886288949249347289 : Int) * 1225228152158459819945842625576243281 + (560595574277199667088100000000000000 : Int) * 7657675950990373874661516409851520506250000) * (7657675950990373874661516409851520506250000 : Int) = (16138296894989938992339257886288949249347289 : Int) * 7657675950990373874661516409851520506250000 * 1225228152158459819945842625576243281 := rfl
  have hBridge21 : ((q11EdgeS004G011082P05U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = N3.frac (16138296894989938992339257886288949249347289) (7657675950990373874661516409851520506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G011082P05LogArgument = N3.frac (16138296894989938992339257886288949249347289) (7657675950990373874661516409851520506250000) := rfl
  have hInt23 : (7657675950990373874661516409851520506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7657675950990373874661516409851520506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16138296894989938992339257886288949249347289 : Int) * 7657675950990373874661516409851520506250000 = (16138296894989938992339257886288949249347289 : Int) * 7657675950990373874661516409851520506250000 := rfl
  have hBridge26 : ((q11EdgeS004G011082P05U ^ 2) + (q11EdgeS004G011082Y ^ 2)) = q11EdgeS004G011082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G011082P05AtanArgument_exact : q11EdgeS004G011082P05U / q11EdgeS004G011082Y = q11EdgeS004G011082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G011082P05U = N3.frac (3554514672322712620517) (2767250612248622102500) := rfl
  have hBridge2 : q11EdgeS004G011082Y = N3.frac (748729306410000000) (1106900244899448841) := rfl
  have hInt3 : (2767250612248622102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1871823266025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (748729306410000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3554514672322712620517 : Int) * 1106900244899448841 * (1871823266025000000000 : Int) = (3554514672322712620517 : Int) * 2767250612248622102500 * (748729306410000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G011082P05U / q11EdgeS004G011082Y) = N3.frac (3554514672322712620517) (1871823266025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G011082P05AtanArgument = N3.frac (3554514672322712620517) (1871823266025000000000) := rfl
  have hInt10 : (1871823266025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1871823266025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3554514672322712620517 : Int) * 1871823266025000000000 = (3554514672322712620517 : Int) * 1871823266025000000000 := rfl
  have hBridge13 : (q11EdgeS004G011082P05U / q11EdgeS004G011082Y) = q11EdgeS004G011082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G011082P05LogK : Int := 1
def q11EdgeS004G011082P05LogDown : Rat := ((1158592058615 : Rat) / 1099511627776)
def q11EdgeS004G011082P05LogUp : Rat := ((144824007327 : Rat) / 137438953472)
def q11EdgeS004G011082P05LogY : Rat := ((59080430839 : Rat) / 2258103686391)
theorem q11EdgeS004G011082P05LogK_exact : logRed q11EdgeS004G011082P05LogArgument = q11EdgeS004G011082P05LogK := by
  have hBridge1 : q11EdgeS004G011082P05LogArgument = N3.frac (16138296894989938992339257886288949249347289) (7657675950990373874661516409851520506250000) := rfl
  have hInt2 : (7657675950990373874661516409851520506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3539961394826982688626262034832318731640391 : Int) * 16138296894989938992339257886288949249347289 + (7460350679781900642882987492882922959863603 : Int) * 7657675950990373874661516409851520506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G011082P05LogArgument.num = (16138296894989938992339257886288949249347289 : Int) ∧ q11EdgeS004G011082P05LogArgument.den = (7657675950990373874661516409851520506250000 : Nat) := N3.canonical hInt2 (-3539961394826982688626262034832318731640391) (7460350679781900642882987492882922959863603) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 16138296894989938992339257886288949249347289 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16138296894989938992339257886288949249347289 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16138296894989938992339257886288949249347289 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 7657675950990373874661516409851520506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7657675950990373874661516409851520506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7657675950990373874661516409851520506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (7657675950990373874661516409851520506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (15315351901980747749323032819703041012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16138296894989938992339257886288949249347289 : Int) * 1 * (15315351901980747749323032819703041012500000 : Int) = (16138296894989938992339257886288949249347289 : Int) * 7657675950990373874661516409851520506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G011082P05LogArgument / pow2z (1 : Int)) = N3.frac (16138296894989938992339257886288949249347289) (15315351901980747749323032819703041012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (15315351901980747749323032819703041012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15315351901980747749323032819703041012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (16138296894989938992339257886288949249347289 : Int) * 3 ≤ (4 : Int) * 15315351901980747749323032819703041012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12846516922953174020274357619945316301958133 rfl
  have hBridge42 : (q11EdgeS004G011082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (15315351901980747749323032819703041012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15315351901980747749323032819703041012499999 rfl
  have hInt45 : (2 : Int) * 15315351901980747749323032819703041012500000 ≤ (16138296894989938992339257886288949249347289 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17784186881008321478371708019460765723041867 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G011082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G011082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G011082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16138296894989938992339257886288949249347289 : Int) - (Nat.log2 7657675950990373874661516409851520506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G011082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G011082P05LogDown_exact : rdn (q11EdgeS004G011082P05LogArgument / pow2z q11EdgeS004G011082P05LogK) = q11EdgeS004G011082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G011082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G011082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G011082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P05LogArgument = N3.frac (16138296894989938992339257886288949249347289) (7657675950990373874661516409851520506250000) := rfl
  have hInt10 : (7657675950990373874661516409851520506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15315351901980747749323032819703041012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16138296894989938992339257886288949249347289 : Int) * 1 * (15315351901980747749323032819703041012500000 : Int) = (16138296894989938992339257886288949249347289 : Int) * 7657675950990373874661516409851520506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P05LogArgument / pow2z q11EdgeS004G011082P05LogK) = N3.frac (16138296894989938992339257886288949249347289) (15315351901980747749323032819703041012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (15315351901980747749323032819703041012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1158592058615 : Int) * 15315351901980747749323032819703041012500000 ≤ (16138296894989938992339257886288949249347289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13724129624670065366453281382342086235199264 rfl
  have hInt18 : (16138296894989938992339257886288949249347289 : Int) * 1099511627776 < ((1158592058615 : Int)+1) * 15315351901980747749323032819703041012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1591222277310682382869751437360954777300735 rfl
  have hBridge19 : (rdn (q11EdgeS004G011082P05LogArgument / pow2z q11EdgeS004G011082P05LogK)) = N3.frac (1158592058615) 1099511627776 := root129_rdn_cert (1158592058615 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G011082P05LogDown = N3.frac (1158592058615) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1158592058615 : Int) * 1099511627776 = (1158592058615 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G011082P05LogArgument / pow2z q11EdgeS004G011082P05LogK)) = q11EdgeS004G011082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G011082P05LogUp_exact : rup (q11EdgeS004G011082P05LogArgument / pow2z q11EdgeS004G011082P05LogK) = q11EdgeS004G011082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G011082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G011082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G011082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P05LogArgument = N3.frac (16138296894989938992339257886288949249347289) (7657675950990373874661516409851520506250000) := rfl
  have hInt10 : (7657675950990373874661516409851520506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15315351901980747749323032819703041012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16138296894989938992339257886288949249347289 : Int) * 1 * (15315351901980747749323032819703041012500000 : Int) = (16138296894989938992339257886288949249347289 : Int) * 7657675950990373874661516409851520506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P05LogArgument / pow2z q11EdgeS004G011082P05LogK) = N3.frac (16138296894989938992339257886288949249347289) (15315351901980747749323032819703041012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (15315351901980747749323032819703041012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1158592058616 : Int)-1) * 15315351901980747749323032819703041012500000 < (16138296894989938992339257886288949249347289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13724129624670065366453281382342086235199263 rfl
  have hInt18 : (16138296894989938992339257886288949249347289 : Int) * 1099511627776 ≤ (1158592058616 : Int) * 15315351901980747749323032819703041012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1591222277310682382869751437360954777300736 rfl
  have hBridge19 : (rup (q11EdgeS004G011082P05LogArgument / pow2z q11EdgeS004G011082P05LogK)) = N3.frac (1158592058616) 1099511627776 := root129_rup_cert (1158592058616 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G011082P05LogUp = N3.frac (144824007327) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1158592058616 : Int) * 137438953472 = (144824007327 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G011082P05LogArgument / pow2z q11EdgeS004G011082P05LogK)) = q11EdgeS004G011082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G011082P05LogY_exact : logCoordinate q11EdgeS004G011082P05LogDown = q11EdgeS004G011082P05LogY := by
  have hBridge1 : q11EdgeS004G011082P05LogDown = N3.frac (1158592058615) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1158592058615 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (59080430839 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G011082P05LogDown - (1 : Rat)) = N3.frac (59080430839) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1158592058615 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2258103686391 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G011082P05LogDown + (1 : Rat)) = N3.frac (2258103686391) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59080430839 : Int) * 1099511627776 * (2258103686391 : Int) = (59080430839 : Int) * 1099511627776 * (2258103686391 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G011082P05LogDown - (1 : Rat)) / (q11EdgeS004G011082P05LogDown + (1 : Rat))) = N3.frac (59080430839) (2258103686391) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G011082P05LogDown = ((q11EdgeS004G011082P05LogDown - (1 : Rat)) / (q11EdgeS004G011082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G011082P05LogDown = N3.frac (59080430839) (2258103686391) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G011082P05LogY = N3.frac (59080430839) (2258103686391) := rfl
  have hInt23 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59080430839 : Int) * 2258103686391 = (59080430839 : Int) * 2258103686391 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G011082P05LogDown = q11EdgeS004G011082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G011082P05LogH0 : Rat := ((189627191909609412097906391418898833121718756110778282617945346876507628352539330160545408033381590393920052412077556589085396 : Rat) / 189583914804103734251893906473109982471559882175930249947079129212423998885862831000385694756999131596419030373712527811862055)
def q11EdgeS004G011082P05LogH1 : Rat := ((12398550030386366619256329882842557731910370441937921350808489591889846748248713994399930050912581021 : Rat) / 37180371724133501796970659412918169907570999164816099259223600043347493306266037550130059168176465655)
def q11EdgeS004G011082P05LogH2 : Rat := ((1459043958201180358008450191301514923570834243757161224265883133792970528416 : Rat) / 7291652580194651727933115974104508567037814624197482809380345739273724141255)
def q11EdgeS004G011082P05LogH3 : Rat := ((40879112588910457906537216014838362229099098757873 : Rat) / 286001429704632252828409537391472811993415687265771)
def q11EdgeS004G011082P05LogH4 : Rat := ((6235641035465773024983220 : Rat) / 56089354843418860464653691)
def q11EdgeS004G011082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082P05LogP1 : Rat := ((3490497308121862243921 : Rat) / 5099032258492623678604881)
def q11EdgeS004G011082P05LogP2 : Rat := ((12183571458005966532721030135829461301454241 : Rat) / 26000129973148386620764503399224801090310517024161)
def q11EdgeS004G011082P05LogP3 : Rat := ((42526723377480178587245306305983421822075046270459074828761918961 : Rat) / 132575501458084576871511199529172883037051174985408778352369922532249529841)
def q11EdgeS004G011082P05LogP4 : Rat := ((148439413472337633119526367278012086859103515192876784164942084219715233262861416886081 : Rat) / 676006758620609123581284716598512180137654530269383622894974546242681696477564319093273803057753921)
def q11EdgeS004G011082P05LogP5 : Rat := ((518127373144382600882854609452200007090387136822883827231250252978431544794630894730969703864939271091763601 : Rat) / 3446980269165522440943525572238363317664725130471459089946893258407709070652051472734285359218166029025800552249318687488401)
def q11EdgeS004G011082P05LogP6 : Rat := ((1808522201224719128031910174908030297790420403212230358509247171424234929570191132575845283514995625054533436156522547919131319521 : Rat) / 17576263586862585768068699376933571559179812590886621354550768884064516294550388360326017434339310158840912746196078556772223508509246819965549485281)
theorem q11EdgeS004G011082P05LogH6_exact : hsum (q11EdgeS004G011082P05LogY ^ 2) 6 0 = q11EdgeS004G011082P05LogH6 := by
  have hBridge1 : q11EdgeS004G011082P05LogY = N3.frac (59080430839) (2258103686391) := rfl
  have hInt2 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59080430839 : Int) * (59080430839 : Int) * (5099032258492623678604881 : Int) = (3490497308121862243921 : Int) * 2258103686391 * 2258103686391 := rfl
  have hBridge6 : (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogY) = N3.frac (3490497308121862243921) (5099032258492623678604881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P05LogY ^ 2) = (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogY) := pow_two q11EdgeS004G011082P05LogY
  have hBridge8 : (q11EdgeS004G011082P05LogY ^ 2) = N3.frac (3490497308121862243921) (5099032258492623678604881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G011082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G011082P05LogH5_exact : hsum (q11EdgeS004G011082P05LogY ^ 2) 5 1 = q11EdgeS004G011082P05LogH5 := by
  have hBridge1 : q11EdgeS004G011082P05LogY = N3.frac (59080430839) (2258103686391) := rfl
  have hInt2 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59080430839 : Int) * (59080430839 : Int) * (5099032258492623678604881 : Int) = (3490497308121862243921 : Int) * 2258103686391 * 2258103686391 := rfl
  have hBridge6 : (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogY) = N3.frac (3490497308121862243921) (5099032258492623678604881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P05LogY ^ 2) = (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogY) := pow_two q11EdgeS004G011082P05LogY
  have hBridge8 : (q11EdgeS004G011082P05LogY ^ 2) = N3.frac (3490497308121862243921) (5099032258492623678604881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3490497308121862243921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5099032258492623678604881 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G011082P05LogY ^ 2) * q11EdgeS004G011082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082P05LogY ^ 2) * q11EdgeS004G011082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G011082P05LogY ^ 2) * q11EdgeS004G011082P05LogH6)) = q11EdgeS004G011082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P05LogY ^ 2) 5 0 q11EdgeS004G011082P05LogH6 q11EdgeS004G011082P05LogH5 q11EdgeS004G011082P05LogH6_exact hBridge32
theorem q11EdgeS004G011082P05LogH4_exact : hsum (q11EdgeS004G011082P05LogY ^ 2) 4 2 = q11EdgeS004G011082P05LogH4 := by
  have hBridge1 : q11EdgeS004G011082P05LogY = N3.frac (59080430839) (2258103686391) := rfl
  have hInt2 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59080430839 : Int) * (59080430839 : Int) * (5099032258492623678604881 : Int) = (3490497308121862243921 : Int) * 2258103686391 * 2258103686391 := rfl
  have hBridge6 : (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogY) = N3.frac (3490497308121862243921) (5099032258492623678604881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P05LogY ^ 2) = (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogY) := pow_two q11EdgeS004G011082P05LogY
  have hBridge8 : (q11EdgeS004G011082P05LogY ^ 2) = N3.frac (3490497308121862243921) (5099032258492623678604881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P05LogH4 = N3.frac (6235641035465773024983220) (56089354843418860464653691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56089354843418860464653691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3490497308121862243921 : Int) * (1 : Int) * (56089354843418860464653691 : Int) = (3490497308121862243921 : Int) * 5099032258492623678604881 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G011082P05LogY ^ 2) * q11EdgeS004G011082P05LogH5) = N3.frac (3490497308121862243921) (56089354843418860464653691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56089354843418860464653691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56089354843418860464653691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56089354843418860464653691 + (3490497308121862243921 : Int) * 9) * (56089354843418860464653691 : Int) = (6235641035465773024983220 : Int) * 9 * 56089354843418860464653691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082P05LogY ^ 2) * q11EdgeS004G011082P05LogH5)) = N3.frac (6235641035465773024983220) (56089354843418860464653691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56089354843418860464653691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56089354843418860464653691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6235641035465773024983220 : Int) * 56089354843418860464653691 = (6235641035465773024983220 : Int) * 56089354843418860464653691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G011082P05LogY ^ 2) * q11EdgeS004G011082P05LogH5)) = q11EdgeS004G011082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P05LogY ^ 2) 4 1 q11EdgeS004G011082P05LogH5 q11EdgeS004G011082P05LogH4 q11EdgeS004G011082P05LogH5_exact hBridge32
theorem q11EdgeS004G011082P05LogH3_exact : hsum (q11EdgeS004G011082P05LogY ^ 2) 3 3 = q11EdgeS004G011082P05LogH3 := by
  have hBridge1 : q11EdgeS004G011082P05LogY = N3.frac (59080430839) (2258103686391) := rfl
  have hInt2 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59080430839 : Int) * (59080430839 : Int) * (5099032258492623678604881 : Int) = (3490497308121862243921 : Int) * 2258103686391 * 2258103686391 := rfl
  have hBridge6 : (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogY) = N3.frac (3490497308121862243921) (5099032258492623678604881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P05LogY ^ 2) = (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogY) := pow_two q11EdgeS004G011082P05LogY
  have hBridge8 : (q11EdgeS004G011082P05LogY ^ 2) = N3.frac (3490497308121862243921) (5099032258492623678604881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P05LogH3 = N3.frac (40879112588910457906537216014838362229099098757873) (286001429704632252828409537391472811993415687265771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P05LogH4 = N3.frac (6235641035465773024983220) (56089354843418860464653691) := rfl
  have hInt19 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56089354843418860464653691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (286001429704632252828409537391472811993415687265771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3490497308121862243921 : Int) * (6235641035465773024983220 : Int) * (286001429704632252828409537391472811993415687265771 : Int) = (21765488248707502478710673199389087182572005620 : Int) * 5099032258492623678604881 * 56089354843418860464653691 := rfl
  have hBridge23 : ((q11EdgeS004G011082P05LogY ^ 2) * q11EdgeS004G011082P05LogH4) = N3.frac (21765488248707502478710673199389087182572005620) (286001429704632252828409537391472811993415687265771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (286001429704632252828409537391472811993415687265771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (286001429704632252828409537391472811993415687265771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 286001429704632252828409537391472811993415687265771 + (21765488248707502478710673199389087182572005620 : Int) * 7) * (286001429704632252828409537391472811993415687265771 : Int) = (40879112588910457906537216014838362229099098757873 : Int) * 7 * 286001429704632252828409537391472811993415687265771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082P05LogY ^ 2) * q11EdgeS004G011082P05LogH4)) = N3.frac (40879112588910457906537216014838362229099098757873) (286001429704632252828409537391472811993415687265771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (286001429704632252828409537391472811993415687265771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (286001429704632252828409537391472811993415687265771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40879112588910457906537216014838362229099098757873 : Int) * 286001429704632252828409537391472811993415687265771 = (40879112588910457906537216014838362229099098757873 : Int) * 286001429704632252828409537391472811993415687265771 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G011082P05LogY ^ 2) * q11EdgeS004G011082P05LogH4)) = q11EdgeS004G011082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P05LogY ^ 2) 3 2 q11EdgeS004G011082P05LogH4 q11EdgeS004G011082P05LogH3 q11EdgeS004G011082P05LogH4_exact hBridge32
theorem q11EdgeS004G011082P05LogH2_exact : hsum (q11EdgeS004G011082P05LogY ^ 2) 2 4 = q11EdgeS004G011082P05LogH2 := by
  have hBridge1 : q11EdgeS004G011082P05LogY = N3.frac (59080430839) (2258103686391) := rfl
  have hInt2 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59080430839 : Int) * (59080430839 : Int) * (5099032258492623678604881 : Int) = (3490497308121862243921 : Int) * 2258103686391 * 2258103686391 := rfl
  have hBridge6 : (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogY) = N3.frac (3490497308121862243921) (5099032258492623678604881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P05LogY ^ 2) = (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogY) := pow_two q11EdgeS004G011082P05LogY
  have hBridge8 : (q11EdgeS004G011082P05LogY ^ 2) = N3.frac (3490497308121862243921) (5099032258492623678604881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P05LogH2 = N3.frac (1459043958201180358008450191301514923570834243757161224265883133792970528416) (7291652580194651727933115974104508567037814624197482809380345739273724141255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P05LogH3 = N3.frac (40879112588910457906537216014838362229099098757873) (286001429704632252828409537391472811993415687265771) := rfl
  have hInt19 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (286001429704632252828409537391472811993415687265771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1458330516038930345586623194820901713407562924839496561876069147854744828251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3490497308121862243921 : Int) * (40879112588910457906537216014838362229099098757873 : Int) * (1458330516038930345586623194820901713407562924839496561876069147854744828251 : Int) = (142688432450002484365399296122642032654263783532932477962797187645140033 : Int) * 5099032258492623678604881 * 286001429704632252828409537391472811993415687265771 := rfl
  have hBridge23 : ((q11EdgeS004G011082P05LogY ^ 2) * q11EdgeS004G011082P05LogH3) = N3.frac (142688432450002484365399296122642032654263783532932477962797187645140033) (1458330516038930345586623194820901713407562924839496561876069147854744828251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1458330516038930345586623194820901713407562924839496561876069147854744828251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7291652580194651727933115974104508567037814624197482809380345739273724141255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1458330516038930345586623194820901713407562924839496561876069147854744828251 + (142688432450002484365399296122642032654263783532932477962797187645140033 : Int) * 5) * (7291652580194651727933115974104508567037814624197482809380345739273724141255 : Int) = (1459043958201180358008450191301514923570834243757161224265883133792970528416 : Int) * 5 * 1458330516038930345586623194820901713407562924839496561876069147854744828251 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082P05LogY ^ 2) * q11EdgeS004G011082P05LogH3)) = N3.frac (1459043958201180358008450191301514923570834243757161224265883133792970528416) (7291652580194651727933115974104508567037814624197482809380345739273724141255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7291652580194651727933115974104508567037814624197482809380345739273724141255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7291652580194651727933115974104508567037814624197482809380345739273724141255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1459043958201180358008450191301514923570834243757161224265883133792970528416 : Int) * 7291652580194651727933115974104508567037814624197482809380345739273724141255 = (1459043958201180358008450191301514923570834243757161224265883133792970528416 : Int) * 7291652580194651727933115974104508567037814624197482809380345739273724141255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G011082P05LogY ^ 2) * q11EdgeS004G011082P05LogH3)) = q11EdgeS004G011082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P05LogY ^ 2) 2 3 q11EdgeS004G011082P05LogH3 q11EdgeS004G011082P05LogH2 q11EdgeS004G011082P05LogH3_exact hBridge32
theorem q11EdgeS004G011082P05LogH1_exact : hsum (q11EdgeS004G011082P05LogY ^ 2) 1 5 = q11EdgeS004G011082P05LogH1 := by
  have hBridge1 : q11EdgeS004G011082P05LogY = N3.frac (59080430839) (2258103686391) := rfl
  have hInt2 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59080430839 : Int) * (59080430839 : Int) * (5099032258492623678604881 : Int) = (3490497308121862243921 : Int) * 2258103686391 * 2258103686391 := rfl
  have hBridge6 : (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogY) = N3.frac (3490497308121862243921) (5099032258492623678604881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P05LogY ^ 2) = (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogY) := pow_two q11EdgeS004G011082P05LogY
  have hBridge8 : (q11EdgeS004G011082P05LogY ^ 2) = N3.frac (3490497308121862243921) (5099032258492623678604881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P05LogH1 = N3.frac (12398550030386366619256329882842557731910370441937921350808489591889846748248713994399930050912581021) (37180371724133501796970659412918169907570999164816099259223600043347493306266037550130059168176465655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P05LogH2 = N3.frac (1459043958201180358008450191301514923570834243757161224265883133792970528416) (7291652580194651727933115974104508567037814624197482809380345739273724141255) := rfl
  have hInt19 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7291652580194651727933115974104508567037814624197482809380345739273724141255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37180371724133501796970659412918169907570999164816099259223600043347493306266037550130059168176465655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3490497308121862243921 : Int) * (1459043958201180358008450191301514923570834243757161224265883133792970528416 : Int) * (37180371724133501796970659412918169907570999164816099259223600043347493306266037550130059168176465655 : Int) = (5092789008532686932776745203167762720037386999221597733956244107348979493368144356576994853759136 : Int) * 5099032258492623678604881 * 7291652580194651727933115974104508567037814624197482809380345739273724141255 := rfl
  have hBridge23 : ((q11EdgeS004G011082P05LogY ^ 2) * q11EdgeS004G011082P05LogH2) = N3.frac (5092789008532686932776745203167762720037386999221597733956244107348979493368144356576994853759136) (37180371724133501796970659412918169907570999164816099259223600043347493306266037550130059168176465655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37180371724133501796970659412918169907570999164816099259223600043347493306266037550130059168176465655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37180371724133501796970659412918169907570999164816099259223600043347493306266037550130059168176465655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37180371724133501796970659412918169907570999164816099259223600043347493306266037550130059168176465655 + (5092789008532686932776745203167762720037386999221597733956244107348979493368144356576994853759136 : Int) * 3) * (37180371724133501796970659412918169907570999164816099259223600043347493306266037550130059168176465655 : Int) = (12398550030386366619256329882842557731910370441937921350808489591889846748248713994399930050912581021 : Int) * 3 * 37180371724133501796970659412918169907570999164816099259223600043347493306266037550130059168176465655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082P05LogY ^ 2) * q11EdgeS004G011082P05LogH2)) = N3.frac (12398550030386366619256329882842557731910370441937921350808489591889846748248713994399930050912581021) (37180371724133501796970659412918169907570999164816099259223600043347493306266037550130059168176465655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37180371724133501796970659412918169907570999164816099259223600043347493306266037550130059168176465655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37180371724133501796970659412918169907570999164816099259223600043347493306266037550130059168176465655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12398550030386366619256329882842557731910370441937921350808489591889846748248713994399930050912581021 : Int) * 37180371724133501796970659412918169907570999164816099259223600043347493306266037550130059168176465655 = (12398550030386366619256329882842557731910370441937921350808489591889846748248713994399930050912581021 : Int) * 37180371724133501796970659412918169907570999164816099259223600043347493306266037550130059168176465655 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G011082P05LogY ^ 2) * q11EdgeS004G011082P05LogH2)) = q11EdgeS004G011082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P05LogY ^ 2) 1 4 q11EdgeS004G011082P05LogH2 q11EdgeS004G011082P05LogH1 q11EdgeS004G011082P05LogH2_exact hBridge32
theorem q11EdgeS004G011082P05LogH0_exact : hsum (q11EdgeS004G011082P05LogY ^ 2) 0 6 = q11EdgeS004G011082P05LogH0 := by
  have hBridge1 : q11EdgeS004G011082P05LogY = N3.frac (59080430839) (2258103686391) := rfl
  have hInt2 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59080430839 : Int) * (59080430839 : Int) * (5099032258492623678604881 : Int) = (3490497308121862243921 : Int) * 2258103686391 * 2258103686391 := rfl
  have hBridge6 : (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogY) = N3.frac (3490497308121862243921) (5099032258492623678604881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P05LogY ^ 2) = (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogY) := pow_two q11EdgeS004G011082P05LogY
  have hBridge8 : (q11EdgeS004G011082P05LogY ^ 2) = N3.frac (3490497308121862243921) (5099032258492623678604881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G011082P05LogH0 = N3.frac (189627191909609412097906391418898833121718756110778282617945346876507628352539330160545408033381590393920052412077556589085396) (189583914804103734251893906473109982471559882175930249947079129212423998885862831000385694756999131596419030373712527811862055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G011082P05LogH1 = N3.frac (12398550030386366619256329882842557731910370441937921350808489591889846748248713994399930050912581021) (37180371724133501796970659412918169907570999164816099259223600043347493306266037550130059168176465655) := rfl
  have hInt19 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37180371724133501796970659412918169907570999164816099259223600043347493306266037550130059168176465655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (189583914804103734251893906473109982471559882175930249947079129212423998885862831000385694756999131596419030373712527811862055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3490497308121862243921 : Int) * (12398550030386366619256329882842557731910370441937921350808489591889846748248713994399930050912581021 : Int) * (189583914804103734251893906473109982471559882175930249947079129212423998885862831000385694756999131596419030373712527811862055 : Int) = (43277105505677846012484945788850650158873934848032670866217664083629466676499160159713276382458797501022038365028777223341 : Int) * 5099032258492623678604881 * 37180371724133501796970659412918169907570999164816099259223600043347493306266037550130059168176465655 := rfl
  have hBridge23 : ((q11EdgeS004G011082P05LogY ^ 2) * q11EdgeS004G011082P05LogH1) = N3.frac (43277105505677846012484945788850650158873934848032670866217664083629466676499160159713276382458797501022038365028777223341) (189583914804103734251893906473109982471559882175930249947079129212423998885862831000385694756999131596419030373712527811862055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189583914804103734251893906473109982471559882175930249947079129212423998885862831000385694756999131596419030373712527811862055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (189583914804103734251893906473109982471559882175930249947079129212423998885862831000385694756999131596419030373712527811862055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 189583914804103734251893906473109982471559882175930249947079129212423998885862831000385694756999131596419030373712527811862055 + (43277105505677846012484945788850650158873934848032670866217664083629466676499160159713276382458797501022038365028777223341 : Int) * 1) * (189583914804103734251893906473109982471559882175930249947079129212423998885862831000385694756999131596419030373712527811862055 : Int) = (189627191909609412097906391418898833121718756110778282617945346876507628352539330160545408033381590393920052412077556589085396 : Int) * 1 * 189583914804103734251893906473109982471559882175930249947079129212423998885862831000385694756999131596419030373712527811862055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082P05LogY ^ 2) * q11EdgeS004G011082P05LogH1)) = N3.frac (189627191909609412097906391418898833121718756110778282617945346876507628352539330160545408033381590393920052412077556589085396) (189583914804103734251893906473109982471559882175930249947079129212423998885862831000385694756999131596419030373712527811862055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (189583914804103734251893906473109982471559882175930249947079129212423998885862831000385694756999131596419030373712527811862055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189583914804103734251893906473109982471559882175930249947079129212423998885862831000385694756999131596419030373712527811862055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (189627191909609412097906391418898833121718756110778282617945346876507628352539330160545408033381590393920052412077556589085396 : Int) * 189583914804103734251893906473109982471559882175930249947079129212423998885862831000385694756999131596419030373712527811862055 = (189627191909609412097906391418898833121718756110778282617945346876507628352539330160545408033381590393920052412077556589085396 : Int) * 189583914804103734251893906473109982471559882175930249947079129212423998885862831000385694756999131596419030373712527811862055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G011082P05LogY ^ 2) * q11EdgeS004G011082P05LogH1)) = q11EdgeS004G011082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G011082P05LogY ^ 2) 0 5 q11EdgeS004G011082P05LogH1 q11EdgeS004G011082P05LogH0 q11EdgeS004G011082P05LogH1_exact hBridge32
theorem q11EdgeS004G011082P05LogP0_exact : (q11EdgeS004G011082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G011082P05LogP0 := by
  have hBridge1 : q11EdgeS004G011082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G011082P05LogP1_exact : (q11EdgeS004G011082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G011082P05LogP1 := by
  have hBridge1 : q11EdgeS004G011082P05LogP1 = N3.frac (3490497308121862243921) (5099032258492623678604881) := rfl
  have hBridge2 : q11EdgeS004G011082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082P05LogY = N3.frac (59080430839) (2258103686391) := rfl
  have hInt4 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59080430839 : Int) * (59080430839 : Int) * (5099032258492623678604881 : Int) = (3490497308121862243921 : Int) * 2258103686391 * 2258103686391 := rfl
  have hBridge8 : (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogY) = N3.frac (3490497308121862243921) (5099032258492623678604881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P05LogY ^ 2) = (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogY) := pow_two q11EdgeS004G011082P05LogY
  have hBridge10 : (q11EdgeS004G011082P05LogY ^ 2) = N3.frac (3490497308121862243921) (5099032258492623678604881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3490497308121862243921 : Int) * (5099032258492623678604881 : Int) = (3490497308121862243921 : Int) * 1 * 5099032258492623678604881 := rfl
  have hBridge15 : (q11EdgeS004G011082P05LogP0 * (q11EdgeS004G011082P05LogY ^ 2)) = N3.frac (3490497308121862243921) (5099032258492623678604881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3490497308121862243921 : Int) * 5099032258492623678604881 = (3490497308121862243921 : Int) * 5099032258492623678604881 := rfl
  have hBridge19 : (q11EdgeS004G011082P05LogP0 * (q11EdgeS004G011082P05LogY ^ 2)) = q11EdgeS004G011082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P05LogY ^ 2) 0 q11EdgeS004G011082P05LogP0 q11EdgeS004G011082P05LogP1 q11EdgeS004G011082P05LogP0_exact hBridge19
theorem q11EdgeS004G011082P05LogP2_exact : (q11EdgeS004G011082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G011082P05LogP2 := by
  have hBridge1 : q11EdgeS004G011082P05LogP2 = N3.frac (12183571458005966532721030135829461301454241) (26000129973148386620764503399224801090310517024161) := rfl
  have hBridge2 : q11EdgeS004G011082P05LogP1 = N3.frac (3490497308121862243921) (5099032258492623678604881) := rfl
  have hBridge3 : q11EdgeS004G011082P05LogY = N3.frac (59080430839) (2258103686391) := rfl
  have hInt4 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59080430839 : Int) * (59080430839 : Int) * (5099032258492623678604881 : Int) = (3490497308121862243921 : Int) * 2258103686391 * 2258103686391 := rfl
  have hBridge8 : (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogY) = N3.frac (3490497308121862243921) (5099032258492623678604881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P05LogY ^ 2) = (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogY) := pow_two q11EdgeS004G011082P05LogY
  have hBridge10 : (q11EdgeS004G011082P05LogY ^ 2) = N3.frac (3490497308121862243921) (5099032258492623678604881) := hBridge9.trans hBridge8
  have hInt11 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26000129973148386620764503399224801090310517024161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3490497308121862243921 : Int) * (3490497308121862243921 : Int) * (26000129973148386620764503399224801090310517024161 : Int) = (12183571458005966532721030135829461301454241 : Int) * 5099032258492623678604881 * 5099032258492623678604881 := rfl
  have hBridge15 : (q11EdgeS004G011082P05LogP1 * (q11EdgeS004G011082P05LogY ^ 2)) = N3.frac (12183571458005966532721030135829461301454241) (26000129973148386620764503399224801090310517024161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26000129973148386620764503399224801090310517024161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26000129973148386620764503399224801090310517024161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12183571458005966532721030135829461301454241 : Int) * 26000129973148386620764503399224801090310517024161 = (12183571458005966532721030135829461301454241 : Int) * 26000129973148386620764503399224801090310517024161 := rfl
  have hBridge19 : (q11EdgeS004G011082P05LogP1 * (q11EdgeS004G011082P05LogY ^ 2)) = q11EdgeS004G011082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P05LogY ^ 2) 1 q11EdgeS004G011082P05LogP1 q11EdgeS004G011082P05LogP2 q11EdgeS004G011082P05LogP1_exact hBridge19
theorem q11EdgeS004G011082P05LogP3_exact : (q11EdgeS004G011082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G011082P05LogP3 := by
  have hBridge1 : q11EdgeS004G011082P05LogP3 = N3.frac (42526723377480178587245306305983421822075046270459074828761918961) (132575501458084576871511199529172883037051174985408778352369922532249529841) := rfl
  have hBridge2 : q11EdgeS004G011082P05LogP2 = N3.frac (12183571458005966532721030135829461301454241) (26000129973148386620764503399224801090310517024161) := rfl
  have hBridge3 : q11EdgeS004G011082P05LogY = N3.frac (59080430839) (2258103686391) := rfl
  have hInt4 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59080430839 : Int) * (59080430839 : Int) * (5099032258492623678604881 : Int) = (3490497308121862243921 : Int) * 2258103686391 * 2258103686391 := rfl
  have hBridge8 : (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogY) = N3.frac (3490497308121862243921) (5099032258492623678604881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P05LogY ^ 2) = (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogY) := pow_two q11EdgeS004G011082P05LogY
  have hBridge10 : (q11EdgeS004G011082P05LogY ^ 2) = N3.frac (3490497308121862243921) (5099032258492623678604881) := hBridge9.trans hBridge8
  have hInt11 : (26000129973148386620764503399224801090310517024161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132575501458084576871511199529172883037051174985408778352369922532249529841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12183571458005966532721030135829461301454241 : Int) * (3490497308121862243921 : Int) * (132575501458084576871511199529172883037051174985408778352369922532249529841 : Int) = (42526723377480178587245306305983421822075046270459074828761918961 : Int) * 26000129973148386620764503399224801090310517024161 * 5099032258492623678604881 := rfl
  have hBridge15 : (q11EdgeS004G011082P05LogP2 * (q11EdgeS004G011082P05LogY ^ 2)) = N3.frac (42526723377480178587245306305983421822075046270459074828761918961) (132575501458084576871511199529172883037051174985408778352369922532249529841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (132575501458084576871511199529172883037051174985408778352369922532249529841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (132575501458084576871511199529172883037051174985408778352369922532249529841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42526723377480178587245306305983421822075046270459074828761918961 : Int) * 132575501458084576871511199529172883037051174985408778352369922532249529841 = (42526723377480178587245306305983421822075046270459074828761918961 : Int) * 132575501458084576871511199529172883037051174985408778352369922532249529841 := rfl
  have hBridge19 : (q11EdgeS004G011082P05LogP2 * (q11EdgeS004G011082P05LogY ^ 2)) = q11EdgeS004G011082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P05LogY ^ 2) 2 q11EdgeS004G011082P05LogP2 q11EdgeS004G011082P05LogP3 q11EdgeS004G011082P05LogP2_exact hBridge19
theorem q11EdgeS004G011082P05LogP4_exact : (q11EdgeS004G011082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G011082P05LogP4 := by
  have hBridge1 : q11EdgeS004G011082P05LogP4 = N3.frac (148439413472337633119526367278012086859103515192876784164942084219715233262861416886081) (676006758620609123581284716598512180137654530269383622894974546242681696477564319093273803057753921) := rfl
  have hBridge2 : q11EdgeS004G011082P05LogP3 = N3.frac (42526723377480178587245306305983421822075046270459074828761918961) (132575501458084576871511199529172883037051174985408778352369922532249529841) := rfl
  have hBridge3 : q11EdgeS004G011082P05LogY = N3.frac (59080430839) (2258103686391) := rfl
  have hInt4 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59080430839 : Int) * (59080430839 : Int) * (5099032258492623678604881 : Int) = (3490497308121862243921 : Int) * 2258103686391 * 2258103686391 := rfl
  have hBridge8 : (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogY) = N3.frac (3490497308121862243921) (5099032258492623678604881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P05LogY ^ 2) = (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogY) := pow_two q11EdgeS004G011082P05LogY
  have hBridge10 : (q11EdgeS004G011082P05LogY ^ 2) = N3.frac (3490497308121862243921) (5099032258492623678604881) := hBridge9.trans hBridge8
  have hInt11 : (132575501458084576871511199529172883037051174985408778352369922532249529841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (676006758620609123581284716598512180137654530269383622894974546242681696477564319093273803057753921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42526723377480178587245306305983421822075046270459074828761918961 : Int) * (3490497308121862243921 : Int) * (676006758620609123581284716598512180137654530269383622894974546242681696477564319093273803057753921 : Int) = (148439413472337633119526367278012086859103515192876784164942084219715233262861416886081 : Int) * 132575501458084576871511199529172883037051174985408778352369922532249529841 * 5099032258492623678604881 := rfl
  have hBridge15 : (q11EdgeS004G011082P05LogP3 * (q11EdgeS004G011082P05LogY ^ 2)) = N3.frac (148439413472337633119526367278012086859103515192876784164942084219715233262861416886081) (676006758620609123581284716598512180137654530269383622894974546242681696477564319093273803057753921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (676006758620609123581284716598512180137654530269383622894974546242681696477564319093273803057753921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (676006758620609123581284716598512180137654530269383622894974546242681696477564319093273803057753921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (148439413472337633119526367278012086859103515192876784164942084219715233262861416886081 : Int) * 676006758620609123581284716598512180137654530269383622894974546242681696477564319093273803057753921 = (148439413472337633119526367278012086859103515192876784164942084219715233262861416886081 : Int) * 676006758620609123581284716598512180137654530269383622894974546242681696477564319093273803057753921 := rfl
  have hBridge19 : (q11EdgeS004G011082P05LogP3 * (q11EdgeS004G011082P05LogY ^ 2)) = q11EdgeS004G011082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P05LogY ^ 2) 3 q11EdgeS004G011082P05LogP3 q11EdgeS004G011082P05LogP4 q11EdgeS004G011082P05LogP3_exact hBridge19
theorem q11EdgeS004G011082P05LogP5_exact : (q11EdgeS004G011082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G011082P05LogP5 := by
  have hBridge1 : q11EdgeS004G011082P05LogP5 = N3.frac (518127373144382600882854609452200007090387136822883827231250252978431544794630894730969703864939271091763601) (3446980269165522440943525572238363317664725130471459089946893258407709070652051472734285359218166029025800552249318687488401) := rfl
  have hBridge2 : q11EdgeS004G011082P05LogP4 = N3.frac (148439413472337633119526367278012086859103515192876784164942084219715233262861416886081) (676006758620609123581284716598512180137654530269383622894974546242681696477564319093273803057753921) := rfl
  have hBridge3 : q11EdgeS004G011082P05LogY = N3.frac (59080430839) (2258103686391) := rfl
  have hInt4 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59080430839 : Int) * (59080430839 : Int) * (5099032258492623678604881 : Int) = (3490497308121862243921 : Int) * 2258103686391 * 2258103686391 := rfl
  have hBridge8 : (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogY) = N3.frac (3490497308121862243921) (5099032258492623678604881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P05LogY ^ 2) = (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogY) := pow_two q11EdgeS004G011082P05LogY
  have hBridge10 : (q11EdgeS004G011082P05LogY ^ 2) = N3.frac (3490497308121862243921) (5099032258492623678604881) := hBridge9.trans hBridge8
  have hInt11 : (676006758620609123581284716598512180137654530269383622894974546242681696477564319093273803057753921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3446980269165522440943525572238363317664725130471459089946893258407709070652051472734285359218166029025800552249318687488401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148439413472337633119526367278012086859103515192876784164942084219715233262861416886081 : Int) * (3490497308121862243921 : Int) * (3446980269165522440943525572238363317664725130471459089946893258407709070652051472734285359218166029025800552249318687488401 : Int) = (518127373144382600882854609452200007090387136822883827231250252978431544794630894730969703864939271091763601 : Int) * 676006758620609123581284716598512180137654530269383622894974546242681696477564319093273803057753921 * 5099032258492623678604881 := rfl
  have hBridge15 : (q11EdgeS004G011082P05LogP4 * (q11EdgeS004G011082P05LogY ^ 2)) = N3.frac (518127373144382600882854609452200007090387136822883827231250252978431544794630894730969703864939271091763601) (3446980269165522440943525572238363317664725130471459089946893258407709070652051472734285359218166029025800552249318687488401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3446980269165522440943525572238363317664725130471459089946893258407709070652051472734285359218166029025800552249318687488401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3446980269165522440943525572238363317664725130471459089946893258407709070652051472734285359218166029025800552249318687488401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (518127373144382600882854609452200007090387136822883827231250252978431544794630894730969703864939271091763601 : Int) * 3446980269165522440943525572238363317664725130471459089946893258407709070652051472734285359218166029025800552249318687488401 = (518127373144382600882854609452200007090387136822883827231250252978431544794630894730969703864939271091763601 : Int) * 3446980269165522440943525572238363317664725130471459089946893258407709070652051472734285359218166029025800552249318687488401 := rfl
  have hBridge19 : (q11EdgeS004G011082P05LogP4 * (q11EdgeS004G011082P05LogY ^ 2)) = q11EdgeS004G011082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P05LogY ^ 2) 4 q11EdgeS004G011082P05LogP4 q11EdgeS004G011082P05LogP5 q11EdgeS004G011082P05LogP4_exact hBridge19
theorem q11EdgeS004G011082P05LogP6_exact : (q11EdgeS004G011082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G011082P05LogP6 := by
  have hBridge1 : q11EdgeS004G011082P05LogP6 = N3.frac (1808522201224719128031910174908030297790420403212230358509247171424234929570191132575845283514995625054533436156522547919131319521) (17576263586862585768068699376933571559179812590886621354550768884064516294550388360326017434339310158840912746196078556772223508509246819965549485281) := rfl
  have hBridge2 : q11EdgeS004G011082P05LogP5 = N3.frac (518127373144382600882854609452200007090387136822883827231250252978431544794630894730969703864939271091763601) (3446980269165522440943525572238363317664725130471459089946893258407709070652051472734285359218166029025800552249318687488401) := rfl
  have hBridge3 : q11EdgeS004G011082P05LogY = N3.frac (59080430839) (2258103686391) := rfl
  have hInt4 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59080430839 : Int) * (59080430839 : Int) * (5099032258492623678604881 : Int) = (3490497308121862243921 : Int) * 2258103686391 * 2258103686391 := rfl
  have hBridge8 : (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogY) = N3.frac (3490497308121862243921) (5099032258492623678604881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P05LogY ^ 2) = (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogY) := pow_two q11EdgeS004G011082P05LogY
  have hBridge10 : (q11EdgeS004G011082P05LogY ^ 2) = N3.frac (3490497308121862243921) (5099032258492623678604881) := hBridge9.trans hBridge8
  have hInt11 : (3446980269165522440943525572238363317664725130471459089946893258407709070652051472734285359218166029025800552249318687488401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17576263586862585768068699376933571559179812590886621354550768884064516294550388360326017434339310158840912746196078556772223508509246819965549485281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (518127373144382600882854609452200007090387136822883827231250252978431544794630894730969703864939271091763601 : Int) * (3490497308121862243921 : Int) * (17576263586862585768068699376933571559179812590886621354550768884064516294550388360326017434339310158840912746196078556772223508509246819965549485281 : Int) = (1808522201224719128031910174908030297790420403212230358509247171424234929570191132575845283514995625054533436156522547919131319521 : Int) * 3446980269165522440943525572238363317664725130471459089946893258407709070652051472734285359218166029025800552249318687488401 * 5099032258492623678604881 := rfl
  have hBridge15 : (q11EdgeS004G011082P05LogP5 * (q11EdgeS004G011082P05LogY ^ 2)) = N3.frac (1808522201224719128031910174908030297790420403212230358509247171424234929570191132575845283514995625054533436156522547919131319521) (17576263586862585768068699376933571559179812590886621354550768884064516294550388360326017434339310158840912746196078556772223508509246819965549485281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17576263586862585768068699376933571559179812590886621354550768884064516294550388360326017434339310158840912746196078556772223508509246819965549485281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17576263586862585768068699376933571559179812590886621354550768884064516294550388360326017434339310158840912746196078556772223508509246819965549485281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1808522201224719128031910174908030297790420403212230358509247171424234929570191132575845283514995625054533436156522547919131319521 : Int) * 17576263586862585768068699376933571559179812590886621354550768884064516294550388360326017434339310158840912746196078556772223508509246819965549485281 = (1808522201224719128031910174908030297790420403212230358509247171424234929570191132575845283514995625054533436156522547919131319521 : Int) * 17576263586862585768068699376933571559179812590886621354550768884064516294550388360326017434339310158840912746196078556772223508509246819965549485281 := rfl
  have hBridge19 : (q11EdgeS004G011082P05LogP5 * (q11EdgeS004G011082P05LogY ^ 2)) = q11EdgeS004G011082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P05LogY ^ 2) 5 q11EdgeS004G011082P05LogP5 q11EdgeS004G011082P05LogP6 q11EdgeS004G011082P05LogP5_exact hBridge19
def q11EdgeS004G011082P05LogPositive : QI := ⟨((409835592225 : Rat) / 549755813888), ((204917796113 : Rat) / 274877906944)⟩
theorem q11EdgeS004G011082P05LogPositive_exact : logPos q11EdgeS004G011082P05LogArgument q11EdgeS004G011082P05LogK = q11EdgeS004G011082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G011082P05LogArgument q11EdgeS004G011082P05LogK q11EdgeS004G011082P05LogDown q11EdgeS004G011082P05LogUp q11EdgeS004G011082P05LogY q11EdgeS004G011082P05LogH0 q11EdgeS004G011082P05LogP6 q11EdgeS004G011082P05LogPositive
    q11EdgeS004G011082P05LogDown_exact q11EdgeS004G011082P05LogUp_exact q11EdgeS004G011082P05LogY_exact q11EdgeS004G011082P05LogH0_exact q11EdgeS004G011082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P05LogDown = N3.frac (1158592058615) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G011082P05LogUp = N3.frac (144824007327) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G011082P05LogY = N3.frac (59080430839) (2258103686391) := rfl
  have hBridge7 : q11EdgeS004G011082P05LogH0 = N3.frac (189627191909609412097906391418898833121718756110778282617945346876507628352539330160545408033381590393920052412077556589085396) (189583914804103734251893906473109982471559882175930249947079129212423998885862831000385694756999131596419030373712527811862055) := rfl
  have hBridge8 : q11EdgeS004G011082P05LogP6 = N3.frac (1808522201224719128031910174908030297790420403212230358509247171424234929570191132575845283514995625054533436156522547919131319521) (17576263586862585768068699376933571559179812590886621354550768884064516294550388360326017434339310158840912746196078556772223508509246819965549485281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1158592058615 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1158592058614 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G011082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2258103686391 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2258103686390 rfl
  have hInt15 : (0 : Int) * 2258103686391 ≤ (59080430839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59080430839 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G011082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189583914804103734251893906473109982471559882175930249947079129212423998885862831000385694756999131596419030373712527811862055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (428100136899583920928970642780359428733410763257573711815189414337552848401084535536738371673601420006659537341626057432464819293472793505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59080430839 : Int) * (189627191909609412097906391418898833121718756110778282617945346876507628352539330160545408033381590393920052412077556589085396 : Int) * (428100136899583920928970642780359428733410763257573711815189414337552848401084535536738371673601420006659537341626057432464819293472793505 : Int) = (11203256196809459210953808454920315587785507439211944948672715926419373610738115405577489745835236054563820422627003210365568480642927244 : Int) * 2258103686391 * 189583914804103734251893906473109982471559882175930249947079129212423998885862831000385694756999131596419030373712527811862055 := rfl
  have hBridge21 : (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogH0) = N3.frac (11203256196809459210953808454920315587785507439211944948672715926419373610738115405577489745835236054563820422627003210365568480642927244) (428100136899583920928970642780359428733410763257573711815189414337552848401084535536738371673601420006659537341626057432464819293472793505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (428100136899583920928970642780359428733410763257573711815189414337552848401084535536738371673601420006659537341626057432464819293472793505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (428100136899583920928970642780359428733410763257573711815189414337552848401084535536738371673601420006659537341626057432464819293472793505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (11203256196809459210953808454920315587785507439211944948672715926419373610738115405577489745835236054563820422627003210365568480642927244 : Int) * (428100136899583920928970642780359428733410763257573711815189414337552848401084535536738371673601420006659537341626057432464819293472793505 : Int) = (22406512393618918421907616909840631175571014878423889897345431852838747221476230811154979491670472109127640845254006420731136961285854488 : Int) * 1 * 428100136899583920928970642780359428733410763257573711815189414337552848401084535536738371673601420006659537341626057432464819293472793505 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogH0)) = N3.frac (22406512393618918421907616909840631175571014878423889897345431852838747221476230811154979491670472109127640845254006420731136961285854488) (428100136899583920928970642780359428733410763257573711815189414337552848401084535536738371673601420006659537341626057432464819293472793505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17576263586862585768068699376933571559179812590886621354550768884064516294550388360326017434339310158840912746196078556772223508509246819965549485281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39689025598474305160830342199594462771309728427909596411834073040869541540200519540352877979069332061202580831896544351555584882678522001075101192334958694510871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59080430839 : Int) * (1808522201224719128031910174908030297790420403212230358509247171424234929570191132575845283514995625054533436156522547919131319521 : Int) * (39689025598474305160830342199594462771309728427909596411834073040869541540200519540352877979069332061202580831896544351555584882678522001075101192334958694510871 : Int) = (106848270830253059540889655273714277194323507148714669134841752653285888884959713204158307194672045845421938278258452371080301287919251108119 : Int) * 2258103686391 * 17576263586862585768068699376933571559179812590886621354550768884064516294550388360326017434339310158840912746196078556772223508509246819965549485281 := rfl
  have hBridge31 : (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogP6) = N3.frac (106848270830253059540889655273714277194323507148714669134841752653285888884959713204158307194672045845421938278258452371080301287919251108119) (39689025598474305160830342199594462771309728427909596411834073040869541540200519540352877979069332061202580831896544351555584882678522001075101192334958694510871) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2258103686391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (59080430839 : Int) * (59080430839 : Int) * (5099032258492623678604881 : Int) = (3490497308121862243921 : Int) * 2258103686391 * 2258103686391 := rfl
  have hBridge36 : (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogY) = N3.frac (3490497308121862243921) (5099032258492623678604881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G011082P05LogY ^ 2) = (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogY) := pow_two q11EdgeS004G011082P05LogY
  have hBridge38 : (q11EdgeS004G011082P05LogY ^ 2) = N3.frac (3490497308121862243921) (5099032258492623678604881) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5099032258492623678604881 - (3490497308121862243921 : Int) * 1) * (5099032258492623678604881 : Int) = (5095541761184501816360960 : Int) * 1 * 5099032258492623678604881 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G011082P05LogY ^ 2)) = N3.frac (5095541761184501816360960) (5099032258492623678604881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39689025598474305160830342199594462771309728427909596411834073040869541540200519540352877979069332061202580831896544351555584882678522001075101192334958694510871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5099032258492623678604881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39661856828011494281091648972752798589152413219961575512375584537660901816696255218981723489615922457287964991343728810759319462931864222338856924098862629519360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5095541761184501816360960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (106848270830253059540889655273714277194323507148714669134841752653285888884959713204158307194672045845421938278258452371080301287919251108119 : Int) * 5099032258492623678604881 * (39661856828011494281091648972752798589152413219961575512375584537660901816696255218981723489615922457287964991343728810759319462931864222338856924098862629519360 : Int) = (106848270830253059540889655273714277194323507148714669134841752653285888884959713204158307194672045845421938278258452371080301287919251108119 : Int) * 39689025598474305160830342199594462771309728427909596411834073040869541540200519540352877979069332061202580831896544351555584882678522001075101192334958694510871 * (5095541761184501816360960 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogP6) / ((1 : Rat) - (q11EdgeS004G011082P05LogY ^ 2))) = N3.frac (106848270830253059540889655273714277194323507148714669134841752653285888884959713204158307194672045845421938278258452371080301287919251108119) (39661856828011494281091648972752798589152413219961575512375584537660901816696255218981723489615922457287964991343728810759319462931864222338856924098862629519360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39661856828011494281091648972752798589152413219961575512375584537660901816696255218981723489615922457287964991343728810759319462931864222338856924098862629519360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19830928414005747140545824486376399294576206609980787756187792268830450908348127609490861744807961228643982495671864405379659731465932111169428462049431314759680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (106848270830253059540889655273714277194323507148714669134841752653285888884959713204158307194672045845421938278258452371080301287919251108119 : Int) * (19830928414005747140545824486376399294576206609980787756187792268830450908348127609490861744807961228643982495671864405379659731465932111169428462049431314759680 : Int) = (106848270830253059540889655273714277194323507148714669134841752653285888884959713204158307194672045845421938278258452371080301287919251108119 : Int) * 1 * 39661856828011494281091648972752798589152413219961575512375584537660901816696255218981723489615922457287964991343728810759319462931864222338856924098862629519360 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogP6) / ((1 : Rat) - (q11EdgeS004G011082P05LogY ^ 2)))) = N3.frac (106848270830253059540889655273714277194323507148714669134841752653285888884959713204158307194672045845421938278258452371080301287919251108119) (19830928414005747140545824486376399294576206609980787756187792268830450908348127609490861744807961228643982495671864405379659731465932111169428462049431314759680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G011082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G011082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G011082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G011082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((144824007327 : Int) * 1099511627776 - (1158592058615 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G011082P05LogUp - q11EdgeS004G011082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1158592058615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1158592058615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1158592058615 : Int) = (1 : Int) * 1099511627776 * (1158592058615 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G011082P05LogUp - q11EdgeS004G011082P05LogDown) / q11EdgeS004G011082P05LogDown) = N3.frac (1) (1158592058615) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (428100136899583920928970642780359428733410763257573711815189414337552848401084535536738371673601420006659537341626057432464819293472793505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19830928414005747140545824486376399294576206609980787756187792268830450908348127609490861744807961228643982495671864405379659731465932111169428462049431314759680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (72713404184687739515334689783380130746779424236596221772688571652378319997276467901466493064295857838361269150796836153058752348708417740954571027514581487452160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((22406512393618918421907616909840631175571014878423889897345431852838747221476230811154979491670472109127640845254006420731136961285854488 : Int) * 19830928414005747140545824486376399294576206609980787756187792268830450908348127609490861744807961228643982495671864405379659731465932111169428462049431314759680 - (106848270830253059540889655273714277194323507148714669134841752653285888884959713204158307194672045845421938278258452371080301287919251108119 : Int) * 428100136899583920928970642780359428733410763257573711815189414337552848401084535536738371673601420006659537341626057432464819293472793505) * (72713404184687739515334689783380130746779424236596221772688571652378319997276467901466493064295857838361269150796836153058752348708417740954571027514581487452160 : Int) = (3805777320806110365388874047705112191929748179210261321726013523224033410487368602479388261603906029247956326333732561688569457801257433869450442400745820736513 : Int) * 428100136899583920928970642780359428733410763257573711815189414337552848401084535536738371673601420006659537341626057432464819293472793505 * 19830928414005747140545824486376399294576206609980787756187792268830450908348127609490861744807961228643982495671864405379659731465932111169428462049431314759680 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogP6) / ((1 : Rat) - (q11EdgeS004G011082P05LogY ^ 2))))) = N3.frac (3805777320806110365388874047705112191929748179210261321726013523224033410487368602479388261603906029247956326333732561688569457801257433869450442400745820736513) (72713404184687739515334689783380130746779424236596221772688571652378319997276467901466493064295857838361269150796836153058752348708417740954571027514581487452160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G011082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (72713404184687739515334689783380130746779424236596221772688571652378319997276467901466493064295857838361269150796836153058752348708417740954571027514581487452160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (6934490602940343810590237596834195208242361472758886506337029614675361633041044988772057825498185905300261416511233916574359164114801191420991041900118016000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((3805777320806110365388874047705112191929748179210261321726013523224033410487368602479388261603906029247956326333732561688569457801257433869450442400745820736513 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 72713404184687739515334689783380130746779424236596221772688571652378319997276467901466493064295857838361269150796836153058752348708417740954571027514581487452160) * (6934490602940343810590237596834195208242361472758886506337029614675361633041044988772057825498185905300261416511233916574359164114801191420991041900118016000000000000000000000 : Int) = (5169569818528952197644809717528366200843782061192122003796546783227850027428428017002011891364065428021811909862728111360077216573334587874564391184185010393747238195367797297 : Int) * 72713404184687739515334689783380130746779424236596221772688571652378319997276467901466493064295857838361269150796836153058752348708417740954571027514581487452160 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogP6) / ((1 : Rat) - (q11EdgeS004G011082P05LogY ^ 2))))) + ((q11EdgeS004G011082P05LogK : Rat) * L2.lo)) = N3.frac (5169569818528952197644809717528366200843782061192122003796546783227850027428428017002011891364065428021811909862728111360077216573334587874564391184185010393747238195367797297) (6934490602940343810590237596834195208242361472758886506337029614675361633041044988772057825498185905300261416511233916574359164114801191420991041900118016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (428100136899583920928970642780359428733410763257573711815189414337552848401084535536738371673601420006659537341626057432464819293472793505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19830928414005747140545824486376399294576206609980787756187792268830450908348127609490861744807961228643982495671864405379659731465932111169428462049431314759680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (218140212554063218546004069350140392240338272709788665318065714957134959991829403704399479192887573515083807452390508459176257046125253222863713082543744462356480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((22406512393618918421907616909840631175571014878423889897345431852838747221476230811154979491670472109127640845254006420731136961285854488 : Int) * 19830928414005747140545824486376399294576206609980787756187792268830450908348127609490861744807961228643982495671864405379659731465932111169428462049431314759680 + (106848270830253059540889655273714277194323507148714669134841752653285888884959713204158307194672045845421938278258452371080301287919251108119 : Int) * 428100136899583920928970642780359428733410763257573711815189414337552848401084535536738371673601420006659537341626057432464819293472793505) * (218140212554063218546004069350140392240338272709788665318065714957134959991829403704399479192887573515083807452390508459176257046125253222863713082543744462356480 : Int) = (11417331962418331098517284101380903885688816953652498063453157726943822952428624365810454340280831778235351737283982693664991015525458253772117955536460986588157 : Int) * 428100136899583920928970642780359428733410763257573711815189414337552848401084535536738371673601420006659537341626057432464819293472793505 * 19830928414005747140545824486376399294576206609980787756187792268830450908348127609490861744807961228643982495671864405379659731465932111169428462049431314759680 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogP6) / ((1 : Rat) - (q11EdgeS004G011082P05LogY ^ 2))))) = N3.frac (11417331962418331098517284101380903885688816953652498063453157726943822952428624365810454340280831778235351737283982693664991015525458253772117955536460986588157) (218140212554063218546004069350140392240338272709788665318065714957134959991829403704399479192887573515083807452390508459176257046125253222863713082543744462356480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (218140212554063218546004069350140392240338272709788665318065714957134959991829403704399479192887573515083807452390508459176257046125253222863713082543744462356480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1158592058615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (218140212554063218546004069350140392240338272709788665318065714957134959991829403704399479192887573515083807452390508459176257046125253222863713082543744462356480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((11417331962418331098517284101380903885688816953652498063453157726943822952428624365810454340280831778235351737283982693664991015525458253772117955536460986588157 : Int) * 1158592058615 + (1 : Int) * 218140212554063218546004069350140392240338272709788665318065714957134959991829403704399479192887573515083807452390508459176257046125253222863713082543744462356480) * (218140212554063218546004069350140392240338272709788665318065714957134959991829403704399479192887573515083807452390508459176257046125253222863713082543744462356480 : Int) = (11417331962606611529866720084883995479896636960824106837159467104639113047084643103838415066917543828190824211955881605930081544409564916431805940111921974746109 : Int) * 218140212554063218546004069350140392240338272709788665318065714957134959991829403704399479192887573515083807452390508459176257046125253222863713082543744462356480 * 1158592058615 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogP6) / ((1 : Rat) - (q11EdgeS004G011082P05LogY ^ 2))))) + ((q11EdgeS004G011082P05LogUp - q11EdgeS004G011082P05LogDown) / q11EdgeS004G011082P05LogDown)) = N3.frac (11417331962606611529866720084883995479896636960824106837159467104639113047084643103838415066917543828190824211955881605930081544409564916431805940111921974746109) (218140212554063218546004069350140392240338272709788665318065714957134959991829403704399479192887573515083807452390508459176257046125253222863713082543744462356480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G011082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (218140212554063218546004069350140392240338272709788665318065714957134959991829403704399479192887573515083807452390508459176257046125253222863713082543744462356480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (20803471808821031431770712790502585624727084418276659519011088844026084899123134966316173476494557715900784249533701749723077492344403574262973125700354048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((11417331962606611529866720084883995479896636960824106837159467104639113047084643103838415066917543828190824211955881605930081544409564916431805940111921974746109 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 218140212554063218546004069350140392240338272709788665318065714957134959991829403704399479192887573515083807452390508459176257046125253222863713082543744462356480) * (20803471808821031431770712790502585624727084418276659519011088844026084899123134966316173476494557715900784249533701749723077492344403574262973125700354048000000000000000000000 : Int) = (15508709455604812414345393942387909473908661370319478886777000427319963797737535772517627131659187627005895430377404332857569389517422655843487529894471093131871303007213902189 : Int) * 218140212554063218546004069350140392240338272709788665318065714957134959991829403704399479192887573515083807452390508459176257046125253222863713082543744462356480 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogP6) / ((1 : Rat) - (q11EdgeS004G011082P05LogY ^ 2))))) + ((q11EdgeS004G011082P05LogUp - q11EdgeS004G011082P05LogDown) / q11EdgeS004G011082P05LogDown)) + ((q11EdgeS004G011082P05LogK : Rat) * L2.hi)) = N3.frac (15508709455604812414345393942387909473908661370319478886777000427319963797737535772517627131659187627005895430377404332857569389517422655843487529894471093131871303007213902189) (20803471808821031431770712790502585624727084418276659519011088844026084899123134966316173476494557715900784249533701749723077492344403574262973125700354048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (6934490602940343810590237596834195208242361472758886506337029614675361633041044988772057825498185905300261416511233916574359164114801191420991041900118016000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (819671184450 : Int) * 6934490602940343810590237596834195208242361472758886506337029614675361633041044988772057825498185905300261416511233916574359164114801191420991041900118016000000000000000000000 ≤ (5169569818528952197644809717528366200843782061192122003796546783227850027428428017002011891364065428021811909862728111360077216573334587874564391184185010393747238195367797297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2942892699410701393390324341036927748215591549532510398909227167797534898196309250622603473467768479673683304115235105907369241929499950740372236464453360493247509036082921472 rfl
  have hInt114 : (5169569818528952197644809717528366200843782061192122003796546783227850027428428017002011891364065428021811909862728111360077216573334587874564391184185010393747238195367797297 : Int) * 1099511627776 < ((819671184450 : Int)+1) * 6934490602940343810590237596834195208242361472758886506337029614675361633041044988772057825498185905300261416511233916574359164114801191420991041900118016000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3991597903529642417199913255797267460026769923226376107427802446877826734844735738149454352030417425626578112395998810666989922185301240680618805435664655506752490963917078527 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogP6) / ((1 : Rat) - (q11EdgeS004G011082P05LogY ^ 2))))) + ((q11EdgeS004G011082P05LogK : Rat) * L2.lo))) = N3.frac (819671184450) 1099511627776 := root129_rdn_cert (819671184450 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (20803471808821031431770712790502585624727084418276659519011088844026084899123134966316173476494557715900784249533701749723077492344403574262973125700354048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((819671184452 : Int)-1) * 20803471808821031431770712790502585624727084418276659519011088844026084899123134966316173476494557715900784249533701749723077492344403574262973125700354048000000000000000000000 < (15508709455604812414345393942387909473908661370319478886777000427319963797737535772517627131659187627005895430377404332857569389517422655843487529894471093131871303007213902189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7767840717036121839110527480948985676445143804780997175167571627243894119173951547330720987273839587605458391855351632375812901364890987436461677789402546403881466444239601663 rfl
  have hInt118 : (15508709455604812414345393942387909473908661370319478886777000427319963797737535772517627131659187627005895430377404332857569389517422655843487529894471093131871303007213902189 : Int) * 1099511627776 ≤ (819671184452 : Int) * 20803471808821031431770712790502585624727084418276659519011088844026084899123134966316173476494557715900784249533701749723077492344403574262973125700354048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13035631091784909592660185309553599948281940613495662343843517216782190779949183418985452489220718128295325857678350117347264590979512586826511447910951501596118533555760398336 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogP6) / ((1 : Rat) - (q11EdgeS004G011082P05LogY ^ 2))))) + ((q11EdgeS004G011082P05LogUp - q11EdgeS004G011082P05LogDown) / q11EdgeS004G011082P05LogDown)) + ((q11EdgeS004G011082P05LogK : Rat) * L2.hi))) = N3.frac (819671184452) 1099511627776 := root129_rup_cert (819671184452 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G011082P05LogPositive.lo = N3.frac (409835592225) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G011082P05LogPositive.hi = N3.frac (204917796113) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (819671184450 : Int) * 549755813888 = (409835592225 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogP6) / ((1 : Rat) - (q11EdgeS004G011082P05LogY ^ 2))))) + ((q11EdgeS004G011082P05LogK : Rat) * L2.lo))) = q11EdgeS004G011082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (819671184452 : Int) * 274877906944 = (204917796113 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G011082P05LogY * q11EdgeS004G011082P05LogP6) / ((1 : Rat) - (q11EdgeS004G011082P05LogY ^ 2))))) + ((q11EdgeS004G011082P05LogUp - q11EdgeS004G011082P05LogDown) / q11EdgeS004G011082P05LogDown)) + ((q11EdgeS004G011082P05LogK : Rat) * L2.hi))) = q11EdgeS004G011082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G011082P05LogValue : QI := ⟨((409835592225 : Rat) / 549755813888), ((204917796113 : Rat) / 274877906944)⟩
theorem q11EdgeS004G011082P05LogValue_exact : logI q11EdgeS004G011082P05LogArgument = q11EdgeS004G011082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G011082P05LogArgument q11EdgeS004G011082P05LogK q11EdgeS004G011082P05LogPositive q11EdgeS004G011082P05LogValue q11EdgeS004G011082P05LogK_exact q11EdgeS004G011082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P05LogArgument = N3.frac (16138296894989938992339257886288949249347289) (7657675950990373874661516409851520506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7657675950990373874661516409851520506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7657675950990373874661516409851520506249999 rfl
  have hInt7 : (0 : Int) * 7657675950990373874661516409851520506250000 < (16138296894989938992339257886288949249347289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16138296894989938992339257886288949249347288 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G011082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082P05LogPositive.lo = N3.frac (409835592225) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G011082P05LogPositive.hi = N3.frac (204917796113) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G011082P05LogValue.lo = N3.frac (409835592225) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G011082P05LogValue.hi = N3.frac (204917796113) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (409835592225 : Int) * 549755813888 = (409835592225 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G011082P05LogPositive.lo = q11EdgeS004G011082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (204917796113 : Int) * 274877906944 = (204917796113 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G011082P05LogPositive.hi = q11EdgeS004G011082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G011082P05AtanMagnitude : Rat := ((3554514672322712620517 : Rat) / 1871823266025000000000)
def q11EdgeS004G011082P05AtanReduced : Rat := ((1871823266025000000000 : Rat) / 3554514672322712620517)
def q11EdgeS004G011082P05AtanRatio : Rat := ((189131859727287379483 : Rat) / 8980852610670425241034)
def q11EdgeS004G011082P05AtanDown : Rat := ((1447194715 : Rat) / 68719476736)
def q11EdgeS004G011082P05AtanUp : Rat := ((23155115441 : Rat) / 1099511627776)
def q11EdgeS004G011082P05AtanIndex : Nat := 2
theorem q11EdgeS004G011082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G011082P05AtanArgument = q11EdgeS004G011082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G011082P05AtanArgument = N3.frac (3554514672322712620517) (1871823266025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1871823266025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1871823266024999999999 rfl
  have hInt5 : (0 : Int) * 1871823266025000000000 ≤ (3554514672322712620517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3554514672322712620517 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G011082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G011082P05AtanMagnitude = N3.frac (3554514672322712620517) (1871823266025000000000) := rfl
  have hInt8 : (1871823266025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1871823266025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3554514672322712620517 : Int) * 1871823266025000000000 = (3554514672322712620517 : Int) * 1871823266025000000000 := rfl
  have hBridge11 : q11EdgeS004G011082P05AtanArgument = q11EdgeS004G011082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G011082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G011082P05AtanMagnitude = q11EdgeS004G011082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G011082P05AtanMagnitude = N3.frac (3554514672322712620517) (1871823266025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1871823266025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1871823266024999999999 rfl
  have hInt5 : (1 : Int) * 1871823266025000000000 < (3554514672322712620517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1682691406297712620516 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G011082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1871823266025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3554514672322712620517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3554514672322712620517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1871823266025000000000 * (3554514672322712620517 : Int) = (1871823266025000000000 : Int) * 1 * (3554514672322712620517 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G011082P05AtanMagnitude) = N3.frac (1871823266025000000000) (3554514672322712620517) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G011082P05AtanReduced = N3.frac (1871823266025000000000) (3554514672322712620517) := rfl
  have hInt14 : (3554514672322712620517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3554514672322712620517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1871823266025000000000 : Int) * 3554514672322712620517 = (1871823266025000000000 : Int) * 3554514672322712620517 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G011082P05AtanMagnitude) = q11EdgeS004G011082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G011082P05AtanIndex_exact : atIdx q11EdgeS004G011082P05AtanReduced = q11EdgeS004G011082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G011082P05AtanReduced = N3.frac (1871823266025000000000) (3554514672322712620517) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3554514672322712620517 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3554514672322712620516 rfl
  have hInt12 : (1 : Int) * 3554514672322712620517 ≤ (1871823266025000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11420071455877287379483 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G011082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (3554514672322712620517 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3554514672322712620516 rfl
  have hInt24 : (3 : Int) * 3554514672322712620517 ≤ (1871823266025000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4311042111231862138449 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G011082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (3554514672322712620517 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3554514672322712620516 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1871823266025000000000 : Int) * 8 < (5 : Int) * 3554514672322712620517 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2797987233413563102584 rfl
  have hBridge37 : q11EdgeS004G011082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G011082P05AtanIndex]
theorem q11EdgeS004G011082P05AtanRatio_exact : (q11EdgeS004G011082P05AtanReduced - (q11EdgeS004G011082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G011082P05AtanReduced * ((q11EdgeS004G011082P05AtanIndex : Rat) / 4)) = q11EdgeS004G011082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G011082P05AtanReduced = N3.frac (1871823266025000000000) (3554514672322712620517) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G011082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G011082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G011082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G011082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3554514672322712620517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7109029344645425241034 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1871823266025000000000 : Int) * 2 - (1 : Int) * 3554514672322712620517) * (7109029344645425241034 : Int) = (189131859727287379483 : Int) * 3554514672322712620517 * 2 := rfl
  have hBridge16 : (q11EdgeS004G011082P05AtanReduced - ((q11EdgeS004G011082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (189131859727287379483) (7109029344645425241034) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3554514672322712620517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3554514672322712620517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1871823266025000000000 : Int) * (1 : Int) * (3554514672322712620517 : Int) = (935911633012500000000 : Int) * 3554514672322712620517 * 2 := rfl
  have hBridge22 : (q11EdgeS004G011082P05AtanReduced * ((q11EdgeS004G011082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (935911633012500000000) (3554514672322712620517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3554514672322712620517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3554514672322712620517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3554514672322712620517 + (935911633012500000000 : Int) * 1) * (3554514672322712620517 : Int) = (4490426305335212620517 : Int) * 1 * 3554514672322712620517 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G011082P05AtanReduced * ((q11EdgeS004G011082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (4490426305335212620517) (3554514672322712620517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7109029344645425241034 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3554514672322712620517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8980852610670425241034 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4490426305335212620517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (189131859727287379483 : Int) * 3554514672322712620517 * (8980852610670425241034 : Int) = (189131859727287379483 : Int) * 7109029344645425241034 * (4490426305335212620517 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G011082P05AtanReduced - ((q11EdgeS004G011082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082P05AtanReduced * ((q11EdgeS004G011082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (189131859727287379483) (8980852610670425241034) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G011082P05AtanRatio = N3.frac (189131859727287379483) (8980852610670425241034) := rfl
  have hInt35 : (8980852610670425241034 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8980852610670425241034 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (189131859727287379483 : Int) * 8980852610670425241034 = (189131859727287379483 : Int) * 8980852610670425241034 := rfl
  have hBridge38 : ((q11EdgeS004G011082P05AtanReduced - ((q11EdgeS004G011082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G011082P05AtanReduced * ((q11EdgeS004G011082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G011082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G011082P05AtanDown_exact : rdn q11EdgeS004G011082P05AtanRatio = q11EdgeS004G011082P05AtanDown := by
  have hBridge1 : q11EdgeS004G011082P05AtanRatio = N3.frac (189131859727287379483) (8980852610670425241034) := rfl
  have hInt2 : 0 < (8980852610670425241034 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (23155115440 : Int) * 8980852610670425241034 ≤ (189131859727287379483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3352773810262660354848 rfl
  have hInt4 : (189131859727287379483 : Int) * 1099511627776 < ((23155115440 : Int)+1) * 8980852610670425241034 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5628078800407764886185 rfl
  have hBridge5 : (rdn q11EdgeS004G011082P05AtanRatio) = N3.frac (23155115440) 1099511627776 := root129_rdn_cert (23155115440 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082P05AtanDown = N3.frac (1447194715) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23155115440 : Int) * 68719476736 = (1447194715 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G011082P05AtanRatio) = q11EdgeS004G011082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G011082P05AtanUp_exact : rup q11EdgeS004G011082P05AtanRatio = q11EdgeS004G011082P05AtanUp := by
  have hBridge1 : q11EdgeS004G011082P05AtanRatio = N3.frac (189131859727287379483) (8980852610670425241034) := rfl
  have hInt2 : 0 < (8980852610670425241034 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((23155115441 : Int)-1) * 8980852610670425241034 < (189131859727287379483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3352773810262660354847 rfl
  have hInt4 : (189131859727287379483 : Int) * 1099511627776 ≤ (23155115441 : Int) * 8980852610670425241034 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5628078800407764886186 rfl
  have hBridge5 : (rup q11EdgeS004G011082P05AtanRatio) = N3.frac (23155115441) 1099511627776 := root129_rup_cert (23155115441 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G011082P05AtanUp = N3.frac (23155115441) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23155115441 : Int) * 1099511627776 = (23155115441 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G011082P05AtanRatio) = q11EdgeS004G011082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G011082P05AtanH0 : Rat := ((1627299468856724310063359393168519750186622968049112558325621521237856457490308954085326072260884025359998758393 : Rat) / (693 * 2 ^ 360))
def q11EdgeS004G011082P05AtanH1 : Rat := ((114851107235835847967529865556149075366568861268878786818212614209917080891185940281907551 : Rat) / (693 * 2 ^ 288))
def q11EdgeS004G011082P05AtanH2 : Rat := ((72958306594496850939182340033741654759556156927139718374616602758573 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS004G011082P05AtanH3 : Rat := ((2207012490605579302335028641376694188113665359 : Rat) / (693 * 2 ^ 144))
def q11EdgeS004G011082P05AtanH4 : Rat := ((51927181958677981969631 : Rat) / (99 * 2 ^ 72))
def q11EdgeS004G011082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G011082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G011082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G011082P05AtanP1 : Rat := ((2094372543123931225 : Rat) / (1 * 2 ^ 72))
def q11EdgeS004G011082P05AtanP2 : Rat := ((4386396349391403158736069298530000625 : Rat) / (1 * 2 ^ 144))
def q11EdgeS004G011082P05AtanP3 : Rat := ((9186748077424401008815898720517534090624553051707015625 : Rat) / (1 * 2 ^ 216))
def q11EdgeS004G011082P05AtanP4 : Rat := ((19240472933954228574087120084034544277380208266972394680247523162500390625 : Rat) / (1 * 2 ^ 288))
def q11EdgeS004G011082P05AtanP5 : Rat := ((40296718229592884124598397235062422246799388180581066158550692869203904200519156848134765625 : Rat) / (1 * 2 ^ 360))
def q11EdgeS004G011082P05AtanP6 : Rat := ((84396340238060928232412751451766386047146907175120811254604988559721778817848893070596858632896714843994140625 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS004G011082P05AtanH6_exact : hsum (-q11EdgeS004G011082P05AtanDown ^ 2) 6 0 = q11EdgeS004G011082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G011082P05AtanDown = N3.frac (1447194715) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1447194715 : Int) * (1447194715 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2094372543123931225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanDown) = N3.frac (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P05AtanDown ^ 2) = (q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanDown) := pow_two q11EdgeS004G011082P05AtanDown
  have hBridge8 : (q11EdgeS004G011082P05AtanDown ^ 2) = N3.frac (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P05AtanDown ^ 2)) = N3.frac (-2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G011082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G011082P05AtanH5_exact : hsum (-q11EdgeS004G011082P05AtanDown ^ 2) 5 1 = q11EdgeS004G011082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G011082P05AtanDown = N3.frac (1447194715) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1447194715 : Int) * (1447194715 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2094372543123931225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanDown) = N3.frac (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P05AtanDown ^ 2) = (q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanDown) := pow_two q11EdgeS004G011082P05AtanDown
  have hBridge8 : (q11EdgeS004G011082P05AtanDown ^ 2) = N3.frac (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P05AtanDown ^ 2)) = N3.frac (-2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2094372543123931225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P05AtanDown ^ 2)) * q11EdgeS004G011082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082P05AtanDown ^ 2)) * q11EdgeS004G011082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G011082P05AtanDown ^ 2)) * q11EdgeS004G011082P05AtanH6)) = q11EdgeS004G011082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P05AtanDown ^ 2) 5 0 q11EdgeS004G011082P05AtanH6 q11EdgeS004G011082P05AtanH5 q11EdgeS004G011082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6d8da49ad1fcd933 : q11EdgeS004G011082P05AtanH4 = N3.frac (51927181958677981969631) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS004G011082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P05AtanH4_exact : hsum (-q11EdgeS004G011082P05AtanDown ^ 2) 4 2 = q11EdgeS004G011082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G011082P05AtanDown = N3.frac (1447194715) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1447194715 : Int) * (1447194715 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2094372543123931225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanDown) = N3.frac (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P05AtanDown ^ 2) = (q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanDown) := pow_two q11EdgeS004G011082P05AtanDown
  have hBridge8 : (q11EdgeS004G011082P05AtanDown ^ 2) = N3.frac (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P05AtanDown ^ 2)) = N3.frac (-2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P05AtanH4 = N3.frac (51927181958677981969631) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_6d8da49ad1fcd933
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2094372543123931225 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-2094372543123931225 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P05AtanDown ^ 2)) * q11EdgeS004G011082P05AtanH5) = N3.frac (-2094372543123931225) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-2094372543123931225 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51927181958677981969631 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082P05AtanDown ^ 2)) * q11EdgeS004G011082P05AtanH5)) = N3.frac (51927181958677981969631) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51927181958677981969631 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51927181958677981969631 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G011082P05AtanDown ^ 2)) * q11EdgeS004G011082P05AtanH5)) = q11EdgeS004G011082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P05AtanDown ^ 2) 4 1 q11EdgeS004G011082P05AtanH5 q11EdgeS004G011082P05AtanH4 q11EdgeS004G011082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e1622efb03b73448 : q11EdgeS004G011082P05AtanH3 = N3.frac (2207012490605579302335028641376694188113665359) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS004G011082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P05AtanH3_exact : hsum (-q11EdgeS004G011082P05AtanDown ^ 2) 3 3 = q11EdgeS004G011082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G011082P05AtanDown = N3.frac (1447194715) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1447194715 : Int) * (1447194715 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2094372543123931225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanDown) = N3.frac (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P05AtanDown ^ 2) = (q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanDown) := pow_two q11EdgeS004G011082P05AtanDown
  have hBridge8 : (q11EdgeS004G011082P05AtanDown ^ 2) = N3.frac (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P05AtanDown ^ 2)) = N3.frac (-2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P05AtanH3 = N3.frac (2207012490605579302335028641376694188113665359) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_e1622efb03b73448
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P05AtanH4 = N3.frac (51927181958677981969631) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_6d8da49ad1fcd933
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2094372543123931225 : Int) * (51927181958677981969631 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-108754864136055525286781087927657282627975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P05AtanDown ^ 2)) * q11EdgeS004G011082P05AtanH4) = N3.frac (-108754864136055525286781087927657282627975) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-108754864136055525286781087927657282627975 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2207012490605579302335028641376694188113665359 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082P05AtanDown ^ 2)) * q11EdgeS004G011082P05AtanH4)) = N3.frac (2207012490605579302335028641376694188113665359) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2207012490605579302335028641376694188113665359 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2207012490605579302335028641376694188113665359 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G011082P05AtanDown ^ 2)) * q11EdgeS004G011082P05AtanH4)) = q11EdgeS004G011082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P05AtanDown ^ 2) 3 2 q11EdgeS004G011082P05AtanH4 q11EdgeS004G011082P05AtanH3 q11EdgeS004G011082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_48a4c6a94fcd9950 : q11EdgeS004G011082P05AtanH2 = N3.frac (72958306594496850939182340033741654759556156927139718374616602758573) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS004G011082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P05AtanH2_exact : hsum (-q11EdgeS004G011082P05AtanDown ^ 2) 2 4 = q11EdgeS004G011082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G011082P05AtanDown = N3.frac (1447194715) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1447194715 : Int) * (1447194715 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2094372543123931225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanDown) = N3.frac (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P05AtanDown ^ 2) = (q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanDown) := pow_two q11EdgeS004G011082P05AtanDown
  have hBridge8 : (q11EdgeS004G011082P05AtanDown ^ 2) = N3.frac (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P05AtanDown ^ 2)) = N3.frac (-2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P05AtanH2 = N3.frac (72958306594496850939182340033741654759556156927139718374616602758573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_48a4c6a94fcd9950
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P05AtanH3 = N3.frac (2207012490605579302335028641376694188113665359) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_e1622efb03b73448
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2094372543123931225 : Int) * (2207012490605579302335028641376694188113665359 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-4622306362655888494970630208390967487628837088163144924180934775 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P05AtanDown ^ 2)) * q11EdgeS004G011082P05AtanH3) = N3.frac (-4622306362655888494970630208390967487628837088163144924180934775) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-4622306362655888494970630208390967487628837088163144924180934775 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72958306594496850939182340033741654759556156927139718374616602758573 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082P05AtanDown ^ 2)) * q11EdgeS004G011082P05AtanH3)) = N3.frac (72958306594496850939182340033741654759556156927139718374616602758573) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72958306594496850939182340033741654759556156927139718374616602758573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72958306594496850939182340033741654759556156927139718374616602758573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G011082P05AtanDown ^ 2)) * q11EdgeS004G011082P05AtanH3)) = q11EdgeS004G011082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P05AtanDown ^ 2) 2 3 q11EdgeS004G011082P05AtanH3 q11EdgeS004G011082P05AtanH2 q11EdgeS004G011082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_13b48a5594099671 : q11EdgeS004G011082P05AtanH1 = N3.frac (114851107235835847967529865556149075366568861268878786818212614209917080891185940281907551) (((693 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS004G011082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P05AtanH1_exact : hsum (-q11EdgeS004G011082P05AtanDown ^ 2) 1 5 = q11EdgeS004G011082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G011082P05AtanDown = N3.frac (1447194715) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1447194715 : Int) * (1447194715 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2094372543123931225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanDown) = N3.frac (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P05AtanDown ^ 2) = (q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanDown) := pow_two q11EdgeS004G011082P05AtanDown
  have hBridge8 : (q11EdgeS004G011082P05AtanDown ^ 2) = N3.frac (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P05AtanDown ^ 2)) = N3.frac (-2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P05AtanH1 = N3.frac (114851107235835847967529865556149075366568861268878786818212614209917080891185940281907551) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_13b48a5594099671
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P05AtanH2 = N3.frac (72958306594496850939182340033741654759556156927139718374616602758573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_48a4c6a94fcd9950
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2094372543123931225 : Int) * (72958306594496850939182340033741654759556156927139718374616602758573 : Int) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (-30560374824866370363433765766538696636509565308535910534564452402762918709269466228385 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P05AtanDown ^ 2)) * q11EdgeS004G011082P05AtanH2) = N3.frac (-30560374824866370363433765766538696636509565308535910534564452402762918709269466228385) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 288 : Nat) : Int) + (-30560374824866370363433765766538696636509565308535910534564452402762918709269466228385 : Int) * 3) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (114851107235835847967529865556149075366568861268878786818212614209917080891185940281907551 : Int) * 3 * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082P05AtanDown ^ 2)) * q11EdgeS004G011082P05AtanH2)) = N3.frac (114851107235835847967529865556149075366568861268878786818212614209917080891185940281907551) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (114851107235835847967529865556149075366568861268878786818212614209917080891185940281907551 : Int) * ((693 * 2 ^ 288 : Nat) : Int) = (114851107235835847967529865556149075366568861268878786818212614209917080891185940281907551 : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G011082P05AtanDown ^ 2)) * q11EdgeS004G011082P05AtanH2)) = q11EdgeS004G011082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P05AtanDown ^ 2) 1 4 q11EdgeS004G011082P05AtanH2 q11EdgeS004G011082P05AtanH1 q11EdgeS004G011082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0a97044ff70a4e1c : q11EdgeS004G011082P05AtanH0 = N3.frac (1627299468856724310063359393168519750186622968049112558325621521237856457490308954085326072260884025359998758393) (((693 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS004G011082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P05AtanH0_exact : hsum (-q11EdgeS004G011082P05AtanDown ^ 2) 0 6 = q11EdgeS004G011082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G011082P05AtanDown = N3.frac (1447194715) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1447194715 : Int) * (1447194715 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2094372543123931225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanDown) = N3.frac (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G011082P05AtanDown ^ 2) = (q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanDown) := pow_two q11EdgeS004G011082P05AtanDown
  have hBridge8 : (q11EdgeS004G011082P05AtanDown ^ 2) = N3.frac (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G011082P05AtanDown ^ 2)) = N3.frac (-2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G011082P05AtanH0 = N3.frac (1627299468856724310063359393168519750186622968049112558325621521237856457490308954085326072260884025359998758393) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_0a97044ff70a4e1c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G011082P05AtanH1 = N3.frac (114851107235835847967529865556149075366568861268878786818212614209917080891185940281907551) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_13b48a5594099671
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2094372543123931225 : Int) * (114851107235835847967529865556149075366568861268878786818212614209917080891185940281907551 : Int) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (-240541005542116864050660406490809784725038344353112074531122033964396914114697235017333619760685841132179975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G011082P05AtanDown ^ 2)) * q11EdgeS004G011082P05AtanH1) = N3.frac (-240541005542116864050660406490809784725038344353112074531122033964396914114697235017333619760685841132179975) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 360 : Nat) : Int) + (-240541005542116864050660406490809784725038344353112074531122033964396914114697235017333619760685841132179975 : Int) * 1) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (1627299468856724310063359393168519750186622968049112558325621521237856457490308954085326072260884025359998758393 : Int) * 1 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082P05AtanDown ^ 2)) * q11EdgeS004G011082P05AtanH1)) = N3.frac (1627299468856724310063359393168519750186622968049112558325621521237856457490308954085326072260884025359998758393) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1627299468856724310063359393168519750186622968049112558325621521237856457490308954085326072260884025359998758393 : Int) * ((693 * 2 ^ 360 : Nat) : Int) = (1627299468856724310063359393168519750186622968049112558325621521237856457490308954085326072260884025359998758393 : Int) * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G011082P05AtanDown ^ 2)) * q11EdgeS004G011082P05AtanH1)) = q11EdgeS004G011082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G011082P05AtanDown ^ 2) 0 5 q11EdgeS004G011082P05AtanH1 q11EdgeS004G011082P05AtanH0 q11EdgeS004G011082P05AtanH1_exact hBridge33
theorem q11EdgeS004G011082P05AtanP0_exact : (q11EdgeS004G011082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G011082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G011082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G011082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dfc2b72d9f8c97cc : q11EdgeS004G011082P05AtanP1 = N3.frac (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS004G011082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P05AtanP1_exact : (q11EdgeS004G011082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G011082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G011082P05AtanP1 = N3.frac (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_dfc2b72d9f8c97cc
  have hBridge2 : q11EdgeS004G011082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G011082P05AtanDown = N3.frac (1447194715) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1447194715 : Int) * (1447194715 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2094372543123931225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanDown) = N3.frac (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P05AtanDown ^ 2) = (q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanDown) := pow_two q11EdgeS004G011082P05AtanDown
  have hBridge10 : (q11EdgeS004G011082P05AtanDown ^ 2) = N3.frac (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2094372543123931225 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2094372543123931225 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P05AtanP0 * (q11EdgeS004G011082P05AtanDown ^ 2)) = N3.frac (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2094372543123931225 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (2094372543123931225 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P05AtanP0 * (q11EdgeS004G011082P05AtanDown ^ 2)) = q11EdgeS004G011082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P05AtanDown ^ 2) 0 q11EdgeS004G011082P05AtanP0 q11EdgeS004G011082P05AtanP1 q11EdgeS004G011082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fd0266f9453b6af4 : q11EdgeS004G011082P05AtanP2 = N3.frac (4386396349391403158736069298530000625) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS004G011082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P05AtanP2_exact : (q11EdgeS004G011082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G011082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G011082P05AtanP2 = N3.frac (4386396349391403158736069298530000625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_fd0266f9453b6af4
  have hBridge2 : q11EdgeS004G011082P05AtanP1 = N3.frac (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_dfc2b72d9f8c97cc
  have hBridge3 : q11EdgeS004G011082P05AtanDown = N3.frac (1447194715) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1447194715 : Int) * (1447194715 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2094372543123931225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanDown) = N3.frac (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P05AtanDown ^ 2) = (q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanDown) := pow_two q11EdgeS004G011082P05AtanDown
  have hBridge10 : (q11EdgeS004G011082P05AtanDown ^ 2) = N3.frac (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2094372543123931225 : Int) * (2094372543123931225 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (4386396349391403158736069298530000625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P05AtanP1 * (q11EdgeS004G011082P05AtanDown ^ 2)) = N3.frac (4386396349391403158736069298530000625) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4386396349391403158736069298530000625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (4386396349391403158736069298530000625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P05AtanP1 * (q11EdgeS004G011082P05AtanDown ^ 2)) = q11EdgeS004G011082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P05AtanDown ^ 2) 1 q11EdgeS004G011082P05AtanP1 q11EdgeS004G011082P05AtanP2 q11EdgeS004G011082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_02c45f43d4ce86d1 : q11EdgeS004G011082P05AtanP3 = N3.frac (9186748077424401008815898720517534090624553051707015625) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS004G011082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P05AtanP3_exact : (q11EdgeS004G011082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G011082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G011082P05AtanP3 = N3.frac (9186748077424401008815898720517534090624553051707015625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_02c45f43d4ce86d1
  have hBridge2 : q11EdgeS004G011082P05AtanP2 = N3.frac (4386396349391403158736069298530000625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_fd0266f9453b6af4
  have hBridge3 : q11EdgeS004G011082P05AtanDown = N3.frac (1447194715) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1447194715 : Int) * (1447194715 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2094372543123931225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanDown) = N3.frac (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P05AtanDown ^ 2) = (q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanDown) := pow_two q11EdgeS004G011082P05AtanDown
  have hBridge10 : (q11EdgeS004G011082P05AtanDown ^ 2) = N3.frac (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4386396349391403158736069298530000625 : Int) * (2094372543123931225 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (9186748077424401008815898720517534090624553051707015625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P05AtanP2 * (q11EdgeS004G011082P05AtanDown ^ 2)) = N3.frac (9186748077424401008815898720517534090624553051707015625) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9186748077424401008815898720517534090624553051707015625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (9186748077424401008815898720517534090624553051707015625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P05AtanP2 * (q11EdgeS004G011082P05AtanDown ^ 2)) = q11EdgeS004G011082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P05AtanDown ^ 2) 2 q11EdgeS004G011082P05AtanP2 q11EdgeS004G011082P05AtanP3 q11EdgeS004G011082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9f8c26f99978c591 : q11EdgeS004G011082P05AtanP4 = N3.frac (19240472933954228574087120084034544277380208266972394680247523162500390625) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS004G011082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P05AtanP4_exact : (q11EdgeS004G011082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G011082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G011082P05AtanP4 = N3.frac (19240472933954228574087120084034544277380208266972394680247523162500390625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_9f8c26f99978c591
  have hBridge2 : q11EdgeS004G011082P05AtanP3 = N3.frac (9186748077424401008815898720517534090624553051707015625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_02c45f43d4ce86d1
  have hBridge3 : q11EdgeS004G011082P05AtanDown = N3.frac (1447194715) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1447194715 : Int) * (1447194715 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2094372543123931225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanDown) = N3.frac (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P05AtanDown ^ 2) = (q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanDown) := pow_two q11EdgeS004G011082P05AtanDown
  have hBridge10 : (q11EdgeS004G011082P05AtanDown ^ 2) = N3.frac (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9186748077424401008815898720517534090624553051707015625 : Int) * (2094372543123931225 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (19240472933954228574087120084034544277380208266972394680247523162500390625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P05AtanP3 * (q11EdgeS004G011082P05AtanDown ^ 2)) = N3.frac (19240472933954228574087120084034544277380208266972394680247523162500390625) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19240472933954228574087120084034544277380208266972394680247523162500390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (19240472933954228574087120084034544277380208266972394680247523162500390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P05AtanP3 * (q11EdgeS004G011082P05AtanDown ^ 2)) = q11EdgeS004G011082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P05AtanDown ^ 2) 3 q11EdgeS004G011082P05AtanP3 q11EdgeS004G011082P05AtanP4 q11EdgeS004G011082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_47349fbe33797eae : q11EdgeS004G011082P05AtanP5 = N3.frac (40296718229592884124598397235062422246799388180581066158550692869203904200519156848134765625) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS004G011082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P05AtanP5_exact : (q11EdgeS004G011082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G011082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G011082P05AtanP5 = N3.frac (40296718229592884124598397235062422246799388180581066158550692869203904200519156848134765625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_47349fbe33797eae
  have hBridge2 : q11EdgeS004G011082P05AtanP4 = N3.frac (19240472933954228574087120084034544277380208266972394680247523162500390625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_9f8c26f99978c591
  have hBridge3 : q11EdgeS004G011082P05AtanDown = N3.frac (1447194715) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1447194715 : Int) * (1447194715 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2094372543123931225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanDown) = N3.frac (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P05AtanDown ^ 2) = (q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanDown) := pow_two q11EdgeS004G011082P05AtanDown
  have hBridge10 : (q11EdgeS004G011082P05AtanDown ^ 2) = N3.frac (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19240472933954228574087120084034544277380208266972394680247523162500390625 : Int) * (2094372543123931225 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (40296718229592884124598397235062422246799388180581066158550692869203904200519156848134765625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P05AtanP4 * (q11EdgeS004G011082P05AtanDown ^ 2)) = N3.frac (40296718229592884124598397235062422246799388180581066158550692869203904200519156848134765625) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40296718229592884124598397235062422246799388180581066158550692869203904200519156848134765625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (40296718229592884124598397235062422246799388180581066158550692869203904200519156848134765625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P05AtanP4 * (q11EdgeS004G011082P05AtanDown ^ 2)) = q11EdgeS004G011082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P05AtanDown ^ 2) 4 q11EdgeS004G011082P05AtanP4 q11EdgeS004G011082P05AtanP5 q11EdgeS004G011082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d65d1d48a8081191 : q11EdgeS004G011082P05AtanP6 = N3.frac (84396340238060928232412751451766386047146907175120811254604988559721778817848893070596858632896714843994140625) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS004G011082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P05AtanP6_exact : (q11EdgeS004G011082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G011082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G011082P05AtanP6 = N3.frac (84396340238060928232412751451766386047146907175120811254604988559721778817848893070596858632896714843994140625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_d65d1d48a8081191
  have hBridge2 : q11EdgeS004G011082P05AtanP5 = N3.frac (40296718229592884124598397235062422246799388180581066158550692869203904200519156848134765625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_47349fbe33797eae
  have hBridge3 : q11EdgeS004G011082P05AtanDown = N3.frac (1447194715) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1447194715 : Int) * (1447194715 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (2094372543123931225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanDown) = N3.frac (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G011082P05AtanDown ^ 2) = (q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanDown) := pow_two q11EdgeS004G011082P05AtanDown
  have hBridge10 : (q11EdgeS004G011082P05AtanDown ^ 2) = N3.frac (2094372543123931225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40296718229592884124598397235062422246799388180581066158550692869203904200519156848134765625 : Int) * (2094372543123931225 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (84396340238060928232412751451766386047146907175120811254604988559721778817848893070596858632896714843994140625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G011082P05AtanP5 * (q11EdgeS004G011082P05AtanDown ^ 2)) = N3.frac (84396340238060928232412751451766386047146907175120811254604988559721778817848893070596858632896714843994140625) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84396340238060928232412751451766386047146907175120811254604988559721778817848893070596858632896714843994140625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (84396340238060928232412751451766386047146907175120811254604988559721778817848893070596858632896714843994140625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G011082P05AtanP5 * (q11EdgeS004G011082P05AtanDown ^ 2)) = q11EdgeS004G011082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G011082P05AtanDown ^ 2) 5 q11EdgeS004G011082P05AtanP5 q11EdgeS004G011082P05AtanP6 q11EdgeS004G011082P05AtanP5_exact hBridge19
def q11EdgeS004G011082P05AtanSeries : QI := ⟨((144576428026388928701008201363591056657219651216842784364279530200665458379921594965355941975176057325278172272037897525063409652044142876539385 : Rat) / (9009 * 2 ^ 468)), ((144576428032633674019761089812531738976875627135388552146639396994514079574063244932235945325431207235314650540260601407647474099243554903967239 : Rat) / (9009 * 2 ^ 468))⟩
def q11EdgeS004G011082P05AtanShifted : QI := ⟨((1586942564668025949074322448034425072023271412134869955030312178732535955976177250731946012013617723614069749430049419469547087475171834537158648227645756651853 : Rat) / (4295825958251953125 * 2 ^ 468)), ((317388512934200735137818577678634043359165504083679478993206241347556235306729759026770615852202633899635780863442760585859045993397711463385470272030413242711 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS004G011082P05AtanPositive : QI := ⟨((711183069570510607614703635355255885405961485242856590226525967728072930585652980322642904769793180685453313220686723218330860930677374691176606050790624640681 : Rat) / (859165191650390625 * 2 ^ 468)), ((3555915347855530764704658842302972377994760679960967973193328754191689994498426309026167539462895354039489858930298739456744721038080726228159766451639906354867 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS004G011082P05AtanValue : QI := ⟨((1194171195643 : Rat) / 1099511627776), ((1194171195645 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b414aec53e363869 : q11EdgeS004G011082P05AtanSeries.lo = N3.frac (144576428026388928701008201363591056657219651216842784364279530200665458379921594965355941975176057325278172272037897525063409652044142876539385) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G011082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e2e15f5c64f449f6 : q11EdgeS004G011082P05AtanSeries.hi = N3.frac (144576428032633674019761089812531738976875627135388552146639396994514079574063244932235945325431207235314650540260601407647474099243554903967239) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G011082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P05AtanSeries_exact : atser q11EdgeS004G011082P05AtanRatio = q11EdgeS004G011082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G011082P05AtanRatio q11EdgeS004G011082P05AtanDown q11EdgeS004G011082P05AtanUp q11EdgeS004G011082P05AtanH0 q11EdgeS004G011082P05AtanP6 q11EdgeS004G011082P05AtanSeries
    q11EdgeS004G011082P05AtanDown_exact q11EdgeS004G011082P05AtanUp_exact q11EdgeS004G011082P05AtanH0_exact q11EdgeS004G011082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P05AtanDown = N3.frac (1447194715) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G011082P05AtanUp = N3.frac (23155115441) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G011082P05AtanH0 = N3.frac (1627299468856724310063359393168519750186622968049112558325621521237856457490308954085326072260884025359998758393) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_0a97044ff70a4e1c
  have hBridge7 : q11EdgeS004G011082P05AtanP6 = N3.frac (84396340238060928232412751451766386047146907175120811254604988559721778817848893070596858632896714843994140625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_d65d1d48a8081191
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (1447194715 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1447194715 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G011082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (1447194715 : Int) * (1627299468856724310063359393168519750186622968049112558325621521237856457490308954085326072260884025359998758393 : Int) * (((693 * 2 ^ 396 : Nat) : Int) : Int) = (2355019191051758513735715028939088886843201023058289554848968714625686123208597282069461550827659462728916175552911492995 : Int) * 68719476736 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanH0) = N3.frac (2355019191051758513735715028939088886843201023058289554848968714625686123208597282069461550827659462728916175552911492995) (((693 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1447194715 : Int) * (84396340238060928232412751451766386047146907175120811254604988559721778817848893070596858632896714843994140625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (122137937557863617185942025599604891302080744892430417534176858856264820175589865720367895709130250863090369803466796875 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanP6) = N3.frac (122137937557863617185942025599604891302080744892430417534176858856264820175589865720367895709130250863090369803466796875) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (122137937557863617185942025599604891302080744892430417534176858856264820175589865720367895709130250863090369803466796875 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (122137937557863617185942025599604891302080744892430417534176858856264820175589865720367895709130250863090369803466796875 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanP6) / (13 : Rat)) = N3.frac (122137937557863617185942025599604891302080744892430417534176858856264820175589865720367895709130250863090369803466796875) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((2355019191051758513735715028939088886843201023058289554848968714625686123208597282069461550827659462728916175552911492995 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (122137937557863617185942025599604891302080744892430417534176858856264820175589865720367895709130250863090369803466796875 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (144576428026388928701008201363591056657219651216842784364279530200665458379921594965355941975176057325278172272037897525063409652044142876539385 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanH0) - ((q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanP6) / (13 : Rat))) = N3.frac (144576428026388928701008201363591056657219651216842784364279530200665458379921594965355941975176057325278172272037897525063409652044142876539385) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((2355019191051758513735715028939088886843201023058289554848968714625686123208597282069461550827659462728916175552911492995 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (122137937557863617185942025599604891302080744892430417534176858856264820175589865720367895709130250863090369803466796875 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (144576428026388928701177484545046255630639366864323836743624214113086366938623964091730725015939424879166602175490752052759652904591747857008135 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanH0) + ((q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanP6) / (13 : Rat))) = N3.frac (144576428026388928701177484545046255630639366864323836743624214113086366938623964091730725015939424879166602175490752052759652904591747857008135) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23155115441 : Int) * 68719476736 - (1447194715 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS004G011082P05AtanUp - q11EdgeS004G011082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((144576428026388928701177484545046255630639366864323836743624214113086366938623964091730725015939424879166602175490752052759652904591747857008135 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 468 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (144576428032633674019761089812531738976875627135388552146639396994514079574063244932235945325431207235314650540260601407647474099243554903967239 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanH0) + ((q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G011082P05AtanUp - q11EdgeS004G011082P05AtanDown)) = N3.frac (144576428032633674019761089812531738976875627135388552146639396994514079574063244932235945325431207235314650540260601407647474099243554903967239) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G011082P05AtanSeries.lo = N3.frac (144576428026388928701008201363591056657219651216842784364279530200665458379921594965355941975176057325278172272037897525063409652044142876539385) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b414aec53e363869
  have hBridge52 : q11EdgeS004G011082P05AtanSeries.hi = N3.frac (144576428032633674019761089812531738976875627135388552146639396994514079574063244932235945325431207235314650540260601407647474099243554903967239) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e2e15f5c64f449f6
  have hInt53 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (144576428026388928701008201363591056657219651216842784364279530200665458379921594965355941975176057325278172272037897525063409652044142876539385 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (144576428026388928701008201363591056657219651216842784364279530200665458379921594965355941975176057325278172272037897525063409652044142876539385 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanH0) - ((q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanP6) / (13 : Rat))) = q11EdgeS004G011082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (144576428032633674019761089812531738976875627135388552146639396994514079574063244932235945325431207235314650540260601407647474099243554903967239 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (144576428032633674019761089812531738976875627135388552146639396994514079574063244932235945325431207235314650540260601407647474099243554903967239 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanH0) + ((q11EdgeS004G011082P05AtanDown * q11EdgeS004G011082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G011082P05AtanUp - q11EdgeS004G011082P05AtanDown)) = q11EdgeS004G011082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_10aad716c9d1f196 : q11EdgeS004G011082P05AtanShifted.lo = N3.frac (1586942564668025949074322448034425072023271412134869955030312178732535955976177250731946012013617723614069749430049419469547087475171834537158648227645756651853) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G011082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bcaee01f22467e58 : q11EdgeS004G011082P05AtanShifted.hi = N3.frac (317388512934200735137818577678634043359165504083679478993206241347556235306729759026770615852202633899635780863442760585859045993397711463385470272030413242711) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G011082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P05AtanShifted_exact : atanS q11EdgeS004G011082P05AtanReduced = q11EdgeS004G011082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G011082P05AtanReduced q11EdgeS004G011082P05AtanRatio q11EdgeS004G011082P05AtanIndex q11EdgeS004G011082P05AtanSeries q11EdgeS004G011082P05AtanShifted
    q11EdgeS004G011082P05AtanIndex_exact q11EdgeS004G011082P05AtanRatio_exact q11EdgeS004G011082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G011082P05AtanSeries.lo = N3.frac (144576428026388928701008201363591056657219651216842784364279530200665458379921594965355941975176057325278172272037897525063409652044142876539385) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b414aec53e363869
  have hBridge9 : q11EdgeS004G011082P05AtanSeries.hi = N3.frac (144576428032633674019761089812531738976875627135388552146639396994514079574063244932235945325431207235314650540260601407647474099243554903967239) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e2e15f5c64f449f6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) + (144576428026388928701008201363591056657219651216842784364279530200665458379921594965355941975176057325278172272037897525063409652044142876539385 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (1586942564668025949074322448034425072023271412134869955030312178732535955976177250731946012013617723614069749430049419469547087475171834537158648227645756651853 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G011082P05AtanSeries.lo) = N3.frac (1586942564668025949074322448034425072023271412134869955030312178732535955976177250731946012013617723614069749430049419469547087475171834537158648227645756651853) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) + (144576428032633674019761089812531738976875627135388552146639396994514079574063244932235945325431207235314650540260601407647474099243554903967239 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (317388512934200735137818577678634043359165504083679478993206241347556235306729759026770615852202633899635780863442760585859045993397711463385470272030413242711 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G011082P05AtanSeries.hi) = N3.frac (317388512934200735137818577678634043359165504083679478993206241347556235306729759026770615852202633899635780863442760585859045993397711463385470272030413242711) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G011082P05AtanShifted.lo = N3.frac (1586942564668025949074322448034425072023271412134869955030312178732535955976177250731946012013617723614069749430049419469547087475171834537158648227645756651853) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_10aad716c9d1f196
  have hBridge21 : q11EdgeS004G011082P05AtanShifted.hi = N3.frac (317388512934200735137818577678634043359165504083679478993206241347556235306729759026770615852202633899635780863442760585859045993397711463385470272030413242711) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bcaee01f22467e58
  have hInt22 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1586942564668025949074322448034425072023271412134869955030312178732535955976177250731946012013617723614069749430049419469547087475171834537158648227645756651853 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (1586942564668025949074322448034425072023271412134869955030312178732535955976177250731946012013617723614069749430049419469547087475171834537158648227645756651853 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G011082P05AtanSeries.lo) = q11EdgeS004G011082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (317388512934200735137818577678634043359165504083679478993206241347556235306729759026770615852202633899635780863442760585859045993397711463385470272030413242711 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (317388512934200735137818577678634043359165504083679478993206241347556235306729759026770615852202633899635780863442760585859045993397711463385470272030413242711 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G011082P05AtanSeries.hi) = q11EdgeS004G011082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G011082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0c2a5e2ff347a4f9 : q11EdgeS004G011082P05AtanPositive.lo = N3.frac (711183069570510607614703635355255885405961485242856590226525967728072930585652980322642904769793180685453313220686723218330860930677374691176606050790624640681) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G011082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_788f5dd2fd5bcd13 : q11EdgeS004G011082P05AtanPositive.hi = N3.frac (3555915347855530764704658842302972377994760679960967973193328754191689994498426309026167539462895354039489858930298739456744721038080726228159766451639906354867) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G011082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G011082P05AtanPositive_exact : atanP q11EdgeS004G011082P05AtanMagnitude = q11EdgeS004G011082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G011082P05AtanMagnitude q11EdgeS004G011082P05AtanReduced q11EdgeS004G011082P05AtanShifted q11EdgeS004G011082P05AtanPositive
    q11EdgeS004G011082P05AtanReduced_exact q11EdgeS004G011082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P05AtanMagnitude = N3.frac (3554514672322712620517) (1871823266025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1871823266025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1871823266024999999999 rfl
  have hInt7 : (1 : Int) * 1871823266025000000000 < (3554514672322712620517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1682691406297712620516 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G011082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G011082P05AtanShifted.lo = N3.frac (1586942564668025949074322448034425072023271412134869955030312178732535955976177250731946012013617723614069749430049419469547087475171834537158648227645756651853) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_10aad716c9d1f196
  have hBridge24 : q11EdgeS004G011082P05AtanShifted.hi = N3.frac (317388512934200735137818577678634043359165504083679478993206241347556235306729759026770615852202633899635780863442760585859045993397711463385470272030413242711) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bcaee01f22467e58
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) - (317388512934200735137818577678634043359165504083679478993206241347556235306729759026770615852202633899635780863442760585859045993397711463385470272030413242711 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (711183069570510607614703635355255885405961485242856590226525967728072930585652980322642904769793180685453313220686723218330860930677374691176606050790624640681 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G011082P05AtanShifted.hi) = N3.frac (711183069570510607614703635355255885405961485242856590226525967728072930585652980322642904769793180685453313220686723218330860930677374691176606050790624640681) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (1586942564668025949074322448034425072023271412134869955030312178732535955976177250731946012013617723614069749430049419469547087475171834537158648227645756651853 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (3555915347855530764704658842302972377994760679960967973193328754191689994498426309026167539462895354039489858930298739456744721038080726228159766451639906354867 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G011082P05AtanShifted.lo) = N3.frac (3555915347855530764704658842302972377994760679960967973193328754191689994498426309026167539462895354039489858930298739456744721038080726228159766451639906354867) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G011082P05AtanPositive.lo = N3.frac (711183069570510607614703635355255885405961485242856590226525967728072930585652980322642904769793180685453313220686723218330860930677374691176606050790624640681) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0c2a5e2ff347a4f9
  have hBridge46 : q11EdgeS004G011082P05AtanPositive.hi = N3.frac (3555915347855530764704658842302972377994760679960967973193328754191689994498426309026167539462895354039489858930298739456744721038080726228159766451639906354867) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_788f5dd2fd5bcd13
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (711183069570510607614703635355255885405961485242856590226525967728072930585652980322642904769793180685453313220686723218330860930677374691176606050790624640681 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (711183069570510607614703635355255885405961485242856590226525967728072930585652980322642904769793180685453313220686723218330860930677374691176606050790624640681 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G011082P05AtanShifted.hi) = q11EdgeS004G011082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (3555915347855530764704658842302972377994760679960967973193328754191689994498426309026167539462895354039489858930298739456744721038080726228159766451639906354867 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (3555915347855530764704658842302972377994760679960967973193328754191689994498426309026167539462895354039489858930298739456744721038080726228159766451639906354867 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G011082P05AtanShifted.lo) = q11EdgeS004G011082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G011082P05AtanValue_exact : atanI q11EdgeS004G011082P05AtanArgument = q11EdgeS004G011082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G011082P05AtanArgument q11EdgeS004G011082P05AtanMagnitude q11EdgeS004G011082P05AtanPositive q11EdgeS004G011082P05AtanValue
    q11EdgeS004G011082P05AtanMagnitude_exact q11EdgeS004G011082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P05AtanArgument = N3.frac (3554514672322712620517) (1871823266025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1871823266025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1871823266024999999999 rfl
  have hInt7 : (0 : Int) * 1871823266025000000000 ≤ (3554514672322712620517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3554514672322712620517 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G011082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G011082P05AtanPositive.lo = N3.frac (711183069570510607614703635355255885405961485242856590226525967728072930585652980322642904769793180685453313220686723218330860930677374691176606050790624640681) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0c2a5e2ff347a4f9
  have hBridge10 : q11EdgeS004G011082P05AtanPositive.hi = N3.frac (3555915347855530764704658842302972377994760679960967973193328754191689994498426309026167539462895354039489858930298739456744721038080726228159766451639906354867) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_788f5dd2fd5bcd13
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1194171195643 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (711183069570510607614703635355255885405961485242856590226525967728072930585652980322642904769793180685453313220686723218330860930677374691176606050790624640681 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 69883330168074979718828507384956484528517492177311852362301364883756026851788292825806235353421551350983184592399234474790610562516166968690630434981419155456 rfl
  have hInt13 : (711183069570510607614703635355255885405961485242856590226525967728072930585652980322642904769793180685453313220686723218330860930677374691176606050790624640681 : Int) * 1099511627776 < ((1194171195643 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 584925676549837267977057311141346800470678009665892988145293155558081907809571896298759282234608044862707771122685965225530712044702776621709369565018580844543 rfl
  have hBridge14 : (rdn q11EdgeS004G011082P05AtanPositive.lo) = N3.frac (1194171195643) 1099511627776 := root129_rdn_cert (1194171195643 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1194171195645 : Int)-1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) < (3555915347855530764704658842302972377994760679960967973193328754191689994498426309026167539462895354039489858930298739456744721038080726228159766451639906354867 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 349416672528231544996848337913967952411829321588069573349221006176959236623223743185717811097992234135637478740184626424705512843370579146589020840021869985791 rfl
  have hInt17 : (3555915347855530764704658842302972377994760679960967973193328754191689994498426309026167539462895354039489858930298739456744721038080726228159766451639906354867 : Int) * 1099511627776 ≤ (1194171195645 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2924628361061329693482580754717548472584148187627954629188751596032230436683577202437109776842155746932817299835241372076901100192724138805410979159978130014208 rfl
  have hBridge18 : (rup q11EdgeS004G011082P05AtanPositive.hi) = N3.frac (1194171195645) 1099511627776 := root129_rup_cert (1194171195645 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G011082P05AtanValue.lo = N3.frac (1194171195643) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G011082P05AtanValue.hi = N3.frac (1194171195645) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1194171195643 : Int) * 1099511627776 = (1194171195643 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G011082P05AtanPositive.lo) = q11EdgeS004G011082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1194171195645 : Int) * 1099511627776 = (1194171195645 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G011082P05AtanPositive.hi) = q11EdgeS004G011082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G011082P05 : EV := ⟨⟨((-39061543421 : Rat) / 549755813888), ((-78123086839 : Rat) / 1099511627776)⟩, ⟨((409835592225 : Rat) / 1099511627776), ((204917796113 : Rat) / 549755813888)⟩, ⟨((1194171195643 : Rat) / 1099511627776), ((1194171195645 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G011082P05AtU_exact : edge q11EdgeS004G011082P05U q11EdgeS004G011082Y = q11EdgeS004G011082P05 := by
  refine q11Edge082_exact q11EdgeS004G011082P05U q11EdgeS004G011082Y q11EdgeS004G011082P05LogArgument q11EdgeS004G011082P05AtanArgument q11EdgeS004G011082P05LogValue q11EdgeS004G011082P05AtanValue q11EdgeS004G011082P05
    q11EdgeS004G011082P05LogArgument_exact q11EdgeS004G011082P05AtanArgument_exact q11EdgeS004G011082P05LogValue_exact q11EdgeS004G011082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G011082P05U = N3.frac (3554514672322712620517) (2767250612248622102500) := rfl
  have hBridge5 : q11EdgeS004G011082Y = N3.frac (748729306410000000) (1106900244899448841) := rfl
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
  have hInt17 : 0 < (2767250612248622102500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2767250612248622102499 rfl
  have hInt18 : (0 : Int) * 2767250612248622102500 ≤ (3554514672322712620517 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3554514672322712620517 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G011082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1106900244899448841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1106900244899448840 rfl
  have hInt22 : (0 : Int) * 1106900244899448841 ≤ (748729306410000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 748729306410000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G011082P05LogValue.lo = N3.frac (409835592225) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G011082P05LogValue.hi = N3.frac (204917796113) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (409835592225 : Int) * (1099511627776 : Int) = (409835592225 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P05LogValue.lo) = N3.frac (409835592225) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (204917796113 : Int) * (549755813888 : Int) = (204917796113 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P05LogValue.hi) = N3.frac (204917796113) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G011082P05AtanValue.lo = N3.frac (1194171195643) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G011082P05AtanValue.hi = N3.frac (1194171195645) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((409835592225 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-689676035551 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P05LogValue.lo) - (1 : Rat)) = N3.frac (-689676035551) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2767250612248622102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3042624225137615091532866519040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3554514672322712620517 : Int) * (-689676035551 : Int) * (3042624225137615091532866519040000 : Int) = (-2451463587515390265012438863999867 : Int) * 2767250612248622102500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P05LogValue.lo) - (1 : Rat))) = N3.frac (-2451463587515390265012438863999867) (3042624225137615091532866519040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (748729306410000000 : Int) * (1194171195643 : Int) * (9508200703555047161040207872 : Int) = (6985241961317060968528359375 : Int) * 1106900244899448841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G011082Y * q11EdgeS004G011082P05AtanValue.lo) = N3.frac (6985241961317060968528359375) (9508200703555047161040207872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3042624225137615091532866519040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3042624225137615091532866519040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2451463587515390265012438863999867 : Int) * 9508200703555047161040207872 + (6985241961317060968528359375 : Int) * 3042624225137615091532866519040000) * (3042624225137615091532866519040000 : Int) = (-216186159893930755083363863999867 : Int) * 3042624225137615091532866519040000 * 9508200703555047161040207872 := rfl
  have hBridge57 : ((q11EdgeS004G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P05AtanValue.lo)) = N3.frac (-216186159893930755083363863999867) (3042624225137615091532866519040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((204917796113 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-344838017775 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P05LogValue.hi) - (1 : Rat)) = N3.frac (-344838017775) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2767250612248622102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (60852484502752301830657330380800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3554514672322712620517 : Int) * (-344838017775 : Int) * (60852484502752301830657330380800 : Int) = (-49029271750236715006802323027587 : Int) * 2767250612248622102500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P05LogValue.hi) - (1 : Rat))) = N3.frac (-49029271750236715006802323027587) (60852484502752301830657330380800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1106900244899448841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (748729306410000000 : Int) * (1194171195645 : Int) * (9508200703555047161040207872 : Int) = (6985241961328759863941015625 : Int) * 1106900244899448841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G011082Y * q11EdgeS004G011082P05AtanValue.hi) = N3.frac (6985241961328759863941015625) (9508200703555047161040207872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (60852484502752301830657330380800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9508200703555047161040207872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (60852484502752301830657330380800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-49029271750236715006802323027587 : Int) * 9508200703555047161040207872 + (6985241961328759863941015625 : Int) * 60852484502752301830657330380800) * (60852484502752301830657330380800 : Int) = (-4323723197732651877579823027587 : Int) * 60852484502752301830657330380800 * 9508200703555047161040207872 := rfl
  have hBridge77 : ((q11EdgeS004G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P05AtanValue.hi)) = N3.frac (-4323723197732651877579823027587) (60852484502752301830657330380800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3042624225137615091532866519040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-78123086842 : Int) * 3042624225137615091532866519040000 ≤ (-216186159893930755083363863999867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380451171853721279965315054174208 rfl
  have hInt80 : (-216186159893930755083363863999867 : Int) * 1099511627776 < ((-78123086842 : Int)+1) * 3042624225137615091532866519040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2662173053283893811567551464865791 rfl
  have hBridge81 : (rdn ((q11EdgeS004G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P05AtanValue.lo))) = N3.frac (-78123086842) 1099511627776 := root129_rdn_cert (-78123086842 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (60852484502752301830657330380800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-78123086839 : Int)-1) * 60852484502752301830657330380800 < (-4323723197732651877579823027587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46392316543399699185617745215487 rfl
  have hInt84 : (-4323723197732651877579823027587 : Int) * 1099511627776 ≤ (-78123086839 : Int) * 60852484502752301830657330380800 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14460167959352602645039585165312 rfl
  have hBridge85 : (rup ((q11EdgeS004G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P05AtanValue.hi))) = N3.frac (-78123086839) 1099511627776 := root129_rup_cert (-78123086839 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G011082P05.g.lo = N3.frac (-39061543421) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-78123086842 : Int) * 549755813888 = (-39061543421 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P05AtanValue.lo))) = q11EdgeS004G011082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G011082P05.g.hi = N3.frac (-78123086839) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-78123086839 : Int) * 1099511627776 = (-78123086839 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G011082Y * q11EdgeS004G011082P05AtanValue.hi))) = q11EdgeS004G011082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G011082P05.l.lo = N3.frac (409835592225) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (409835592225 : Int) * 1099511627776 = (409835592225 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P05LogValue.lo) = q11EdgeS004G011082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G011082P05.l.hi = N3.frac (204917796113) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (204917796113 : Int) * 549755813888 = (204917796113 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G011082P05LogValue.hi) = q11EdgeS004G011082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G011082P05.a.lo = N3.frac (1194171195643) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1194171195643 : Int) * 1099511627776 = (1194171195643 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G011082P05AtanValue.lo = q11EdgeS004G011082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G011082P05.a.hi = N3.frac (1194171195645) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1194171195645 : Int) * 1099511627776 = (1194171195645 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G011082P05AtanValue.hi = q11EdgeS004G011082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G011082P05_exact : edge (q11EdgeS004G011082X - pinnedEdge 5) q11EdgeS004G011082Y = q11EdgeS004G011082P05 := by
  rw [q11EdgeS004G011082P05U_exact]
  exact q11EdgeS004G011082P05AtU_exact

end Li2Lean.P0.Q11Data
end
