/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G005.Coordinates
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
def q11EdgeS001G005082P05U : Rat := ((3825376050818721894853 : Rat) / 2503047160730860422500)
def q11EdgeS001G005082P05LogArgument : Rat := ((14673450969149203611113499482411686787891609 : Rat) / 6265245088842821810324207157176878506250000)
def q11EdgeS001G005082P05AtanArgument : Rat := ((3825376050818721894853 : Rat) / 199872556825000000000)
theorem q11EdgeS001G005082P05U_exact : q11EdgeS001G005082X - pinnedEdge 5 = q11EdgeS001G005082P05U := by
  have hBridge1 : q11EdgeS001G005082X = N3.frac (12031084632916449529081) (5006094321461720845000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2503047160730860422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031084632916449529081 : Int) * 32 - (28 : Int) * 5006094321461720845000) * (2503047160730860422500 : Int) = (3825376050818721894853 : Int) * 5006094321461720845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G005082X - pinnedEdge 5) = N3.frac (3825376050818721894853) (2503047160730860422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G005082P05U = N3.frac (3825376050818721894853) (2503047160730860422500) := rfl
  have hInt9 : (2503047160730860422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2503047160730860422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3825376050818721894853 : Int) * 2503047160730860422500 = (3825376050818721894853 : Int) * 2503047160730860422500 := rfl
  have hBridge12 : (q11EdgeS001G005082X - pinnedEdge 5) = q11EdgeS001G005082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G005082P05LogArgument_exact : q11EdgeS001G005082P05U ^ 2 + q11EdgeS001G005082Y ^ 2 = q11EdgeS001G005082P05LogArgument := by
  have hBridge1 : q11EdgeS001G005082P05U = N3.frac (3825376050818721894853) (2503047160730860422500) := rfl
  have hInt2 : (2503047160730860422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2503047160730860422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6265245088842821810324207157176878506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3825376050818721894853 : Int) * (3825376050818721894853 : Int) * (6265245088842821810324207157176878506250000 : Int) = (14633501930177440757032874482411686787891609 : Int) * 2503047160730860422500 * 2503047160730860422500 := rfl
  have hBridge6 : (q11EdgeS001G005082P05U * q11EdgeS001G005082P05U) = N3.frac (14633501930177440757032874482411686787891609) (6265245088842821810324207157176878506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P05U ^ 2) = (q11EdgeS001G005082P05U * q11EdgeS001G005082P05U) := pow_two q11EdgeS001G005082P05U
  have hBridge8 : (q11EdgeS001G005082P05U ^ 2) = N3.frac (14633501930177440757032874482411686787891609) (6265245088842821810324207157176878506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
  have hInt10 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002439214214851489651873145148300561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79949022730000000 : Int) * (79949022730000000 : Int) * (1002439214214851489651873145148300561 : Int) = (6391846235482056652900000000000000 : Int) * 1001218864292344169 * 1001218864292344169 := rfl
  have hBridge14 : (q11EdgeS001G005082Y * q11EdgeS001G005082Y) = N3.frac (6391846235482056652900000000000000) (1002439214214851489651873145148300561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G005082Y ^ 2) = (q11EdgeS001G005082Y * q11EdgeS001G005082Y) := pow_two q11EdgeS001G005082Y
  have hBridge16 : (q11EdgeS001G005082Y ^ 2) = N3.frac (6391846235482056652900000000000000) (1002439214214851489651873145148300561) := hBridge15.trans hBridge14
  have hInt17 : (6265245088842821810324207157176878506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002439214214851489651873145148300561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6265245088842821810324207157176878506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14633501930177440757032874482411686787891609 : Int) * 1002439214214851489651873145148300561 + (6391846235482056652900000000000000 : Int) * 6265245088842821810324207157176878506250000) * (6265245088842821810324207157176878506250000 : Int) = (14673450969149203611113499482411686787891609 : Int) * 6265245088842821810324207157176878506250000 * 1002439214214851489651873145148300561 := rfl
  have hBridge21 : ((q11EdgeS001G005082P05U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = N3.frac (14673450969149203611113499482411686787891609) (6265245088842821810324207157176878506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G005082P05LogArgument = N3.frac (14673450969149203611113499482411686787891609) (6265245088842821810324207157176878506250000) := rfl
  have hInt23 : (6265245088842821810324207157176878506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6265245088842821810324207157176878506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14673450969149203611113499482411686787891609 : Int) * 6265245088842821810324207157176878506250000 = (14673450969149203611113499482411686787891609 : Int) * 6265245088842821810324207157176878506250000 := rfl
  have hBridge26 : ((q11EdgeS001G005082P05U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = q11EdgeS001G005082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G005082P05AtanArgument_exact : q11EdgeS001G005082P05U / q11EdgeS001G005082Y = q11EdgeS001G005082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G005082P05U = N3.frac (3825376050818721894853) (2503047160730860422500) := rfl
  have hBridge2 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
  have hInt3 : (2503047160730860422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (199872556825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79949022730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3825376050818721894853 : Int) * 1001218864292344169 * (199872556825000000000 : Int) = (3825376050818721894853 : Int) * 2503047160730860422500 * (79949022730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G005082P05U / q11EdgeS001G005082Y) = N3.frac (3825376050818721894853) (199872556825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G005082P05AtanArgument = N3.frac (3825376050818721894853) (199872556825000000000) := rfl
  have hInt10 : (199872556825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (199872556825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3825376050818721894853 : Int) * 199872556825000000000 = (3825376050818721894853 : Int) * 199872556825000000000 := rfl
  have hBridge13 : (q11EdgeS001G005082P05U / q11EdgeS001G005082Y) = q11EdgeS001G005082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G005082P05LogK : Int := 1
def q11EdgeS001G005082P05LogDown : Rat := ((1287549787071 : Rat) / 1099511627776)
def q11EdgeS001G005082P05LogUp : Rat := ((20117965423 : Rat) / 17179869184)
def q11EdgeS001G005082P05LogY : Rat := ((188038159295 : Rat) / 2387061414847)
theorem q11EdgeS001G005082P05LogK_exact : logRed q11EdgeS001G005082P05LogArgument = q11EdgeS001G005082P05LogK := by
  have hBridge1 : q11EdgeS001G005082P05LogArgument = N3.frac (14673450969149203611113499482411686787891609) (6265245088842821810324207157176878506250000) := rfl
  have hInt2 : (6265245088842821810324207157176878506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3121206695528568015900329301952993879925289 : Int) * 14673450969149203611113499482411686787891609 + (-7309989116463696012000513424554541345632440 : Int) * 6265245088842821810324207157176878506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G005082P05LogArgument.num = (14673450969149203611113499482411686787891609 : Int) ∧ q11EdgeS001G005082P05LogArgument.den = (6265245088842821810324207157176878506250000 : Nat) := N3.canonical hInt2 (3121206695528568015900329301952993879925289) (-7309989116463696012000513424554541345632440) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14673450969149203611113499482411686787891609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14673450969149203611113499482411686787891609 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14673450969149203611113499482411686787891609 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6265245088842821810324207157176878506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6265245088842821810324207157176878506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6265245088842821810324207157176878506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6265245088842821810324207157176878506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12530490177685643620648414314353757012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14673450969149203611113499482411686787891609 : Int) * 1 * (12530490177685643620648414314353757012500000 : Int) = (14673450969149203611113499482411686787891609 : Int) * 6265245088842821810324207157176878506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G005082P05LogArgument / pow2z (1 : Int)) = N3.frac (14673450969149203611113499482411686787891609) (12530490177685643620648414314353757012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12530490177685643620648414314353757012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12530490177685643620648414314353757012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14673450969149203611113499482411686787891609 : Int) * 3 ≤ (4 : Int) * 12530490177685643620648414314353757012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6101607803294963649253158810179967686325173 rfl
  have hBridge42 : (q11EdgeS001G005082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12530490177685643620648414314353757012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12530490177685643620648414314353757012499999 rfl
  have hInt45 : (2 : Int) * 12530490177685643620648414314353757012500000 ≤ (14673450969149203611113499482411686787891609 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18959372552076323592043669818527546338674827 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G005082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G005082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G005082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14673450969149203611113499482411686787891609 : Int) - (Nat.log2 6265245088842821810324207157176878506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G005082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G005082P05LogDown_exact : rdn (q11EdgeS001G005082P05LogArgument / pow2z q11EdgeS001G005082P05LogK) = q11EdgeS001G005082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G005082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G005082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G005082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P05LogArgument = N3.frac (14673450969149203611113499482411686787891609) (6265245088842821810324207157176878506250000) := rfl
  have hInt10 : (6265245088842821810324207157176878506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12530490177685643620648414314353757012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14673450969149203611113499482411686787891609 : Int) * 1 * (12530490177685643620648414314353757012500000 : Int) = (14673450969149203611113499482411686787891609 : Int) * 6265245088842821810324207157176878506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P05LogArgument / pow2z q11EdgeS001G005082P05LogK) = N3.frac (14673450969149203611113499482411686787891609) (12530490177685643620648414314353757012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12530490177685643620648414314353757012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1287549787071 : Int) * 12530490177685643620648414314353757012500000 ≤ (14673450969149203611113499482411686787891609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6158220930005750394238921907327773254231584 rfl
  have hInt18 : (14673450969149203611113499482411686787891609 : Int) * 1099511627776 < ((1287549787071 : Int)+1) * 12530490177685643620648414314353757012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6372269247679893226409492407025983758268415 rfl
  have hBridge19 : (rdn (q11EdgeS001G005082P05LogArgument / pow2z q11EdgeS001G005082P05LogK)) = N3.frac (1287549787071) 1099511627776 := root129_rdn_cert (1287549787071 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G005082P05LogDown = N3.frac (1287549787071) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1287549787071 : Int) * 1099511627776 = (1287549787071 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G005082P05LogArgument / pow2z q11EdgeS001G005082P05LogK)) = q11EdgeS001G005082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G005082P05LogUp_exact : rup (q11EdgeS001G005082P05LogArgument / pow2z q11EdgeS001G005082P05LogK) = q11EdgeS001G005082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G005082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G005082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G005082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P05LogArgument = N3.frac (14673450969149203611113499482411686787891609) (6265245088842821810324207157176878506250000) := rfl
  have hInt10 : (6265245088842821810324207157176878506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12530490177685643620648414314353757012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14673450969149203611113499482411686787891609 : Int) * 1 * (12530490177685643620648414314353757012500000 : Int) = (14673450969149203611113499482411686787891609 : Int) * 6265245088842821810324207157176878506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P05LogArgument / pow2z q11EdgeS001G005082P05LogK) = N3.frac (14673450969149203611113499482411686787891609) (12530490177685643620648414314353757012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12530490177685643620648414314353757012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1287549787072 : Int)-1) * 12530490177685643620648414314353757012500000 < (14673450969149203611113499482411686787891609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6158220930005750394238921907327773254231583 rfl
  have hInt18 : (14673450969149203611113499482411686787891609 : Int) * 1099511627776 ≤ (1287549787072 : Int) * 12530490177685643620648414314353757012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6372269247679893226409492407025983758268416 rfl
  have hBridge19 : (rup (q11EdgeS001G005082P05LogArgument / pow2z q11EdgeS001G005082P05LogK)) = N3.frac (1287549787072) 1099511627776 := root129_rup_cert (1287549787072 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G005082P05LogUp = N3.frac (20117965423) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1287549787072 : Int) * 17179869184 = (20117965423 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G005082P05LogArgument / pow2z q11EdgeS001G005082P05LogK)) = q11EdgeS001G005082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G005082P05LogY_exact : logCoordinate q11EdgeS001G005082P05LogDown = q11EdgeS001G005082P05LogY := by
  have hBridge1 : q11EdgeS001G005082P05LogDown = N3.frac (1287549787071) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1287549787071 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (188038159295 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G005082P05LogDown - (1 : Rat)) = N3.frac (188038159295) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1287549787071 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2387061414847 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G005082P05LogDown + (1 : Rat)) = N3.frac (2387061414847) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (188038159295 : Int) * 1099511627776 * (2387061414847 : Int) = (188038159295 : Int) * 1099511627776 * (2387061414847 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G005082P05LogDown - (1 : Rat)) / (q11EdgeS001G005082P05LogDown + (1 : Rat))) = N3.frac (188038159295) (2387061414847) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G005082P05LogDown = ((q11EdgeS001G005082P05LogDown - (1 : Rat)) / (q11EdgeS001G005082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G005082P05LogDown = N3.frac (188038159295) (2387061414847) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G005082P05LogY = N3.frac (188038159295) (2387061414847) := rfl
  have hInt23 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (188038159295 : Int) * 2387061414847 = (188038159295 : Int) * 2387061414847 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G005082P05LogDown = q11EdgeS001G005082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G005082P05LogH0 : Rat := ((595897907601251283646345480905380141307435088541488064141977503267161500692464752428010191580649475171588837342703838947744676 : Rat) / 594663280514345717875556815992066852904781832000274024141911950555247161284866079095517324305922037097355086648753526286458851)
def q11EdgeS001G005082P05LogH1 : Rat := ((34917554398473062919034655170720688679590807614135774224197662929924945081013722861765990945712374593 : Rat) / 104362370894589003374913872886980084334539593993245888941687967212854765234245869353635862557040535139)
def q11EdgeS001G005082P05LogH2 : Rat := ((18396989112585910661227705131392895841614401992038753948659538847718966728096 : Rat) / 91577072400697945630691543498991608319212203686508678127206847863339077279855)
def q11EdgeS001G005082P05LogH3 : Rat := ((3229915635794603074184654558483823897836171649089519 : Rat) / 22500263580892808184847719257691676113869993067767733)
def q11EdgeS001G005082P05LogH4 : Rat := ((62996909324924441906440724 : Rat) / 564108157626884781771307491)
def q11EdgeS001G005082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082P05LogP1 : Rat := ((35358349351051794897025 : Rat) / 5698062198251361432033409)
def q11EdgeS001G005082P05LogP2 : Rat := ((1250212868831024885328220723872907830353850625 : Rat) / 32467912815141137351872610761459850092164492161281)
def q11EdgeS001G005082P05LogP3 : Rat := ((44205463379308071529610375419997168415594360567080188237434106890625 : Rat) / 185004186668076657839780895957558804685277179164663996216579490633008236929)
def q11EdgeS001G005082P05LogP4 : Rat := ((1563032217390701435221734265095150735902618901700157058039778726236070612550997764812890625 : Rat) / 1054165362571606094696099726131111962975147414073190797390787547604593588224705751046826894515560961)
def q11EdgeS001G005082P05LogP5 : Rat := ((55266239189449556098253685088351414410352054826323010226180257689240271303561927215092029468692223213314462890625 : Rat) / 6006699803175209271470270868606735887927089212123980041837494450053001629140061405005225498039616536336920067159126528146049)
def q11EdgeS001G005082P05LogP6 : Rat := ((1954122992579346987081702837601609621777681564986231912120953632249414534935464957436709550105422782165473752670395989948738105712890625 : Rat) / 34226549084716552984824786900329391288678734876861681060931677093225350244910522956739842897603247852267068410395573932141119208463400439960999351041)
theorem q11EdgeS001G005082P05LogH6_exact : hsum (q11EdgeS001G005082P05LogY ^ 2) 6 0 = q11EdgeS001G005082P05LogH6 := by
  have hBridge1 : q11EdgeS001G005082P05LogY = N3.frac (188038159295) (2387061414847) := rfl
  have hInt2 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188038159295 : Int) * (188038159295 : Int) * (5698062198251361432033409 : Int) = (35358349351051794897025 : Int) * 2387061414847 * 2387061414847 := rfl
  have hBridge6 : (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogY) = N3.frac (35358349351051794897025) (5698062198251361432033409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P05LogY ^ 2) = (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogY) := pow_two q11EdgeS001G005082P05LogY
  have hBridge8 : (q11EdgeS001G005082P05LogY ^ 2) = N3.frac (35358349351051794897025) (5698062198251361432033409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G005082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G005082P05LogH5_exact : hsum (q11EdgeS001G005082P05LogY ^ 2) 5 1 = q11EdgeS001G005082P05LogH5 := by
  have hBridge1 : q11EdgeS001G005082P05LogY = N3.frac (188038159295) (2387061414847) := rfl
  have hInt2 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188038159295 : Int) * (188038159295 : Int) * (5698062198251361432033409 : Int) = (35358349351051794897025 : Int) * 2387061414847 * 2387061414847 := rfl
  have hBridge6 : (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogY) = N3.frac (35358349351051794897025) (5698062198251361432033409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P05LogY ^ 2) = (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogY) := pow_two q11EdgeS001G005082P05LogY
  have hBridge8 : (q11EdgeS001G005082P05LogY ^ 2) = N3.frac (35358349351051794897025) (5698062198251361432033409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35358349351051794897025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5698062198251361432033409 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G005082P05LogY ^ 2) * q11EdgeS001G005082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082P05LogY ^ 2) * q11EdgeS001G005082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082P05LogY ^ 2) * q11EdgeS001G005082P05LogH6)) = q11EdgeS001G005082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P05LogY ^ 2) 5 0 q11EdgeS001G005082P05LogH6 q11EdgeS001G005082P05LogH5 q11EdgeS001G005082P05LogH6_exact hBridge32
theorem q11EdgeS001G005082P05LogH4_exact : hsum (q11EdgeS001G005082P05LogY ^ 2) 4 2 = q11EdgeS001G005082P05LogH4 := by
  have hBridge1 : q11EdgeS001G005082P05LogY = N3.frac (188038159295) (2387061414847) := rfl
  have hInt2 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188038159295 : Int) * (188038159295 : Int) * (5698062198251361432033409 : Int) = (35358349351051794897025 : Int) * 2387061414847 * 2387061414847 := rfl
  have hBridge6 : (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogY) = N3.frac (35358349351051794897025) (5698062198251361432033409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P05LogY ^ 2) = (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogY) := pow_two q11EdgeS001G005082P05LogY
  have hBridge8 : (q11EdgeS001G005082P05LogY ^ 2) = N3.frac (35358349351051794897025) (5698062198251361432033409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P05LogH4 = N3.frac (62996909324924441906440724) (564108157626884781771307491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62678684180764975752367499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35358349351051794897025 : Int) * (1 : Int) * (62678684180764975752367499 : Int) = (35358349351051794897025 : Int) * 5698062198251361432033409 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G005082P05LogY ^ 2) * q11EdgeS001G005082P05LogH5) = N3.frac (35358349351051794897025) (62678684180764975752367499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62678684180764975752367499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (564108157626884781771307491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62678684180764975752367499 + (35358349351051794897025 : Int) * 9) * (564108157626884781771307491 : Int) = (62996909324924441906440724 : Int) * 9 * 62678684180764975752367499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082P05LogY ^ 2) * q11EdgeS001G005082P05LogH5)) = N3.frac (62996909324924441906440724) (564108157626884781771307491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (564108157626884781771307491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (564108157626884781771307491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62996909324924441906440724 : Int) * 564108157626884781771307491 = (62996909324924441906440724 : Int) * 564108157626884781771307491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082P05LogY ^ 2) * q11EdgeS001G005082P05LogH5)) = q11EdgeS001G005082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P05LogY ^ 2) 4 1 q11EdgeS001G005082P05LogH5 q11EdgeS001G005082P05LogH4 q11EdgeS001G005082P05LogH5_exact hBridge32
theorem q11EdgeS001G005082P05LogH3_exact : hsum (q11EdgeS001G005082P05LogY ^ 2) 3 3 = q11EdgeS001G005082P05LogH3 := by
  have hBridge1 : q11EdgeS001G005082P05LogY = N3.frac (188038159295) (2387061414847) := rfl
  have hInt2 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188038159295 : Int) * (188038159295 : Int) * (5698062198251361432033409 : Int) = (35358349351051794897025 : Int) * 2387061414847 * 2387061414847 := rfl
  have hBridge6 : (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogY) = N3.frac (35358349351051794897025) (5698062198251361432033409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P05LogY ^ 2) = (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogY) := pow_two q11EdgeS001G005082P05LogY
  have hBridge8 : (q11EdgeS001G005082P05LogY ^ 2) = N3.frac (35358349351051794897025) (5698062198251361432033409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P05LogH3 = N3.frac (3229915635794603074184654558483823897836171649089519) (22500263580892808184847719257691676113869993067767733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P05LogH4 = N3.frac (62996909324924441906440724) (564108157626884781771307491) := rfl
  have hInt19 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (564108157626884781771307491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3214323368698972597835388465384525159124284723966819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35358349351051794897025 : Int) * (62996909324924441906440724 : Int) * (3214323368698972597835388465384525159124284723966819 : Int) = (2227466727947210907038013299899819815983846446100 : Int) * 5698062198251361432033409 * 564108157626884781771307491 := rfl
  have hBridge23 : ((q11EdgeS001G005082P05LogY ^ 2) * q11EdgeS001G005082P05LogH4) = N3.frac (2227466727947210907038013299899819815983846446100) (3214323368698972597835388465384525159124284723966819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3214323368698972597835388465384525159124284723966819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22500263580892808184847719257691676113869993067767733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3214323368698972597835388465384525159124284723966819 + (2227466727947210907038013299899819815983846446100 : Int) * 7) * (22500263580892808184847719257691676113869993067767733 : Int) = (3229915635794603074184654558483823897836171649089519 : Int) * 7 * 3214323368698972597835388465384525159124284723966819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082P05LogY ^ 2) * q11EdgeS001G005082P05LogH4)) = N3.frac (3229915635794603074184654558483823897836171649089519) (22500263580892808184847719257691676113869993067767733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22500263580892808184847719257691676113869993067767733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22500263580892808184847719257691676113869993067767733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3229915635794603074184654558483823897836171649089519 : Int) * 22500263580892808184847719257691676113869993067767733 = (3229915635794603074184654558483823897836171649089519 : Int) * 22500263580892808184847719257691676113869993067767733 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082P05LogY ^ 2) * q11EdgeS001G005082P05LogH4)) = q11EdgeS001G005082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P05LogY ^ 2) 3 2 q11EdgeS001G005082P05LogH4 q11EdgeS001G005082P05LogH3 q11EdgeS001G005082P05LogH4_exact hBridge32
theorem q11EdgeS001G005082P05LogH2_exact : hsum (q11EdgeS001G005082P05LogY ^ 2) 2 4 = q11EdgeS001G005082P05LogH2 := by
  have hBridge1 : q11EdgeS001G005082P05LogY = N3.frac (188038159295) (2387061414847) := rfl
  have hInt2 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188038159295 : Int) * (188038159295 : Int) * (5698062198251361432033409 : Int) = (35358349351051794897025 : Int) * 2387061414847 * 2387061414847 := rfl
  have hBridge6 : (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogY) = N3.frac (35358349351051794897025) (5698062198251361432033409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P05LogY ^ 2) = (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogY) := pow_two q11EdgeS001G005082P05LogY
  have hBridge8 : (q11EdgeS001G005082P05LogY ^ 2) = N3.frac (35358349351051794897025) (5698062198251361432033409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P05LogH2 = N3.frac (18396989112585910661227705131392895841614401992038753948659538847718966728096) (91577072400697945630691543498991608319212203686508678127206847863339077279855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P05LogH3 = N3.frac (3229915635794603074184654558483823897836171649089519) (22500263580892808184847719257691676113869993067767733) := rfl
  have hInt19 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22500263580892808184847719257691676113869993067767733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18315414480139589126138308699798321663842440737301735625441369572667815455971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35358349351051794897025 : Int) * (3229915635794603074184654558483823897836171649089519 : Int) * (18315414480139589126138308699798321663842440737301735625441369572667815455971 : Int) = (16314926489264307017879286318914835554392250947403664643633855010230254425 : Int) * 5698062198251361432033409 * 22500263580892808184847719257691676113869993067767733 := rfl
  have hBridge23 : ((q11EdgeS001G005082P05LogY ^ 2) * q11EdgeS001G005082P05LogH3) = N3.frac (16314926489264307017879286318914835554392250947403664643633855010230254425) (18315414480139589126138308699798321663842440737301735625441369572667815455971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18315414480139589126138308699798321663842440737301735625441369572667815455971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91577072400697945630691543498991608319212203686508678127206847863339077279855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18315414480139589126138308699798321663842440737301735625441369572667815455971 + (16314926489264307017879286318914835554392250947403664643633855010230254425 : Int) * 5) * (91577072400697945630691543498991608319212203686508678127206847863339077279855 : Int) = (18396989112585910661227705131392895841614401992038753948659538847718966728096 : Int) * 5 * 18315414480139589126138308699798321663842440737301735625441369572667815455971 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082P05LogY ^ 2) * q11EdgeS001G005082P05LogH3)) = N3.frac (18396989112585910661227705131392895841614401992038753948659538847718966728096) (91577072400697945630691543498991608319212203686508678127206847863339077279855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91577072400697945630691543498991608319212203686508678127206847863339077279855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91577072400697945630691543498991608319212203686508678127206847863339077279855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18396989112585910661227705131392895841614401992038753948659538847718966728096 : Int) * 91577072400697945630691543498991608319212203686508678127206847863339077279855 = (18396989112585910661227705131392895841614401992038753948659538847718966728096 : Int) * 91577072400697945630691543498991608319212203686508678127206847863339077279855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082P05LogY ^ 2) * q11EdgeS001G005082P05LogH3)) = q11EdgeS001G005082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P05LogY ^ 2) 2 3 q11EdgeS001G005082P05LogH3 q11EdgeS001G005082P05LogH2 q11EdgeS001G005082P05LogH3_exact hBridge32
theorem q11EdgeS001G005082P05LogH1_exact : hsum (q11EdgeS001G005082P05LogY ^ 2) 1 5 = q11EdgeS001G005082P05LogH1 := by
  have hBridge1 : q11EdgeS001G005082P05LogY = N3.frac (188038159295) (2387061414847) := rfl
  have hInt2 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188038159295 : Int) * (188038159295 : Int) * (5698062198251361432033409 : Int) = (35358349351051794897025 : Int) * 2387061414847 * 2387061414847 := rfl
  have hBridge6 : (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogY) = N3.frac (35358349351051794897025) (5698062198251361432033409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P05LogY ^ 2) = (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogY) := pow_two q11EdgeS001G005082P05LogY
  have hBridge8 : (q11EdgeS001G005082P05LogY ^ 2) = N3.frac (35358349351051794897025) (5698062198251361432033409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P05LogH1 = N3.frac (34917554398473062919034655170720688679590807614135774224197662929924945081013722861765990945712374593) (104362370894589003374913872886980084334539593993245888941687967212854765234245869353635862557040535139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P05LogH2 = N3.frac (18396989112585910661227705131392895841614401992038753948659538847718966728096) (91577072400697945630691543498991608319212203686508678127206847863339077279855) := rfl
  have hInt19 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91577072400697945630691543498991608319212203686508678127206847863339077279855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (104362370894589003374913872886980084334539593993245888941687967212854765234245869353635862557040535139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35358349351051794897025 : Int) * (18396989112585910661227705131392895841614401992038753948659538847718966728096 : Int) * (104362370894589003374913872886980084334539593993245888941687967212854765234245869353635862557040535139 : Int) = (130097433610061794063364208393993901410942949720477910301673858973356669598433077220703426698862880 : Int) * 5698062198251361432033409 * 91577072400697945630691543498991608319212203686508678127206847863339077279855 := rfl
  have hBridge23 : ((q11EdgeS001G005082P05LogY ^ 2) * q11EdgeS001G005082P05LogH2) = N3.frac (130097433610061794063364208393993901410942949720477910301673858973356669598433077220703426698862880) (104362370894589003374913872886980084334539593993245888941687967212854765234245869353635862557040535139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (104362370894589003374913872886980084334539593993245888941687967212854765234245869353635862557040535139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (104362370894589003374913872886980084334539593993245888941687967212854765234245869353635862557040535139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 104362370894589003374913872886980084334539593993245888941687967212854765234245869353635862557040535139 + (130097433610061794063364208393993901410942949720477910301673858973356669598433077220703426698862880 : Int) * 3) * (104362370894589003374913872886980084334539593993245888941687967212854765234245869353635862557040535139 : Int) = (34917554398473062919034655170720688679590807614135774224197662929924945081013722861765990945712374593 : Int) * 3 * 104362370894589003374913872886980084334539593993245888941687967212854765234245869353635862557040535139 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082P05LogY ^ 2) * q11EdgeS001G005082P05LogH2)) = N3.frac (34917554398473062919034655170720688679590807614135774224197662929924945081013722861765990945712374593) (104362370894589003374913872886980084334539593993245888941687967212854765234245869353635862557040535139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104362370894589003374913872886980084334539593993245888941687967212854765234245869353635862557040535139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (104362370894589003374913872886980084334539593993245888941687967212854765234245869353635862557040535139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34917554398473062919034655170720688679590807614135774224197662929924945081013722861765990945712374593 : Int) * 104362370894589003374913872886980084334539593993245888941687967212854765234245869353635862557040535139 = (34917554398473062919034655170720688679590807614135774224197662929924945081013722861765990945712374593 : Int) * 104362370894589003374913872886980084334539593993245888941687967212854765234245869353635862557040535139 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082P05LogY ^ 2) * q11EdgeS001G005082P05LogH2)) = q11EdgeS001G005082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P05LogY ^ 2) 1 4 q11EdgeS001G005082P05LogH2 q11EdgeS001G005082P05LogH1 q11EdgeS001G005082P05LogH2_exact hBridge32
theorem q11EdgeS001G005082P05LogH0_exact : hsum (q11EdgeS001G005082P05LogY ^ 2) 0 6 = q11EdgeS001G005082P05LogH0 := by
  have hBridge1 : q11EdgeS001G005082P05LogY = N3.frac (188038159295) (2387061414847) := rfl
  have hInt2 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188038159295 : Int) * (188038159295 : Int) * (5698062198251361432033409 : Int) = (35358349351051794897025 : Int) * 2387061414847 * 2387061414847 := rfl
  have hBridge6 : (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogY) = N3.frac (35358349351051794897025) (5698062198251361432033409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P05LogY ^ 2) = (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogY) := pow_two q11EdgeS001G005082P05LogY
  have hBridge8 : (q11EdgeS001G005082P05LogY ^ 2) = N3.frac (35358349351051794897025) (5698062198251361432033409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P05LogH0 = N3.frac (595897907601251283646345480905380141307435088541488064141977503267161500692464752428010191580649475171588837342703838947744676) (594663280514345717875556815992066852904781832000274024141911950555247161284866079095517324305922037097355086648753526286458851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P05LogH1 = N3.frac (34917554398473062919034655170720688679590807614135774224197662929924945081013722861765990945712374593) (104362370894589003374913872886980084334539593993245888941687967212854765234245869353635862557040535139) := rfl
  have hInt19 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (104362370894589003374913872886980084334539593993245888941687967212854765234245869353635862557040535139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (594663280514345717875556815992066852904781832000274024141911950555247161284866079095517324305922037097355086648753526286458851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35358349351051794897025 : Int) * (34917554398473062919034655170720688679590807614135774224197662929924945081013722861765990945712374593 : Int) * (594663280514345717875556815992066852904781832000274024141911950555247161284866079095517324305922037097355086648753526286458851 : Int) = (1234627086905565770788664913313288402653256541214040000065552711914339407598673332492867274727438074233750693950312661285825 : Int) * 5698062198251361432033409 * 104362370894589003374913872886980084334539593993245888941687967212854765234245869353635862557040535139 := rfl
  have hBridge23 : ((q11EdgeS001G005082P05LogY ^ 2) * q11EdgeS001G005082P05LogH1) = N3.frac (1234627086905565770788664913313288402653256541214040000065552711914339407598673332492867274727438074233750693950312661285825) (594663280514345717875556815992066852904781832000274024141911950555247161284866079095517324305922037097355086648753526286458851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (594663280514345717875556815992066852904781832000274024141911950555247161284866079095517324305922037097355086648753526286458851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (594663280514345717875556815992066852904781832000274024141911950555247161284866079095517324305922037097355086648753526286458851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 594663280514345717875556815992066852904781832000274024141911950555247161284866079095517324305922037097355086648753526286458851 + (1234627086905565770788664913313288402653256541214040000065552711914339407598673332492867274727438074233750693950312661285825 : Int) * 1) * (594663280514345717875556815992066852904781832000274024141911950555247161284866079095517324305922037097355086648753526286458851 : Int) = (595897907601251283646345480905380141307435088541488064141977503267161500692464752428010191580649475171588837342703838947744676 : Int) * 1 * 594663280514345717875556815992066852904781832000274024141911950555247161284866079095517324305922037097355086648753526286458851 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082P05LogY ^ 2) * q11EdgeS001G005082P05LogH1)) = N3.frac (595897907601251283646345480905380141307435088541488064141977503267161500692464752428010191580649475171588837342703838947744676) (594663280514345717875556815992066852904781832000274024141911950555247161284866079095517324305922037097355086648753526286458851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (594663280514345717875556815992066852904781832000274024141911950555247161284866079095517324305922037097355086648753526286458851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (594663280514345717875556815992066852904781832000274024141911950555247161284866079095517324305922037097355086648753526286458851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (595897907601251283646345480905380141307435088541488064141977503267161500692464752428010191580649475171588837342703838947744676 : Int) * 594663280514345717875556815992066852904781832000274024141911950555247161284866079095517324305922037097355086648753526286458851 = (595897907601251283646345480905380141307435088541488064141977503267161500692464752428010191580649475171588837342703838947744676 : Int) * 594663280514345717875556815992066852904781832000274024141911950555247161284866079095517324305922037097355086648753526286458851 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082P05LogY ^ 2) * q11EdgeS001G005082P05LogH1)) = q11EdgeS001G005082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P05LogY ^ 2) 0 5 q11EdgeS001G005082P05LogH1 q11EdgeS001G005082P05LogH0 q11EdgeS001G005082P05LogH1_exact hBridge32
theorem q11EdgeS001G005082P05LogP0_exact : (q11EdgeS001G005082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G005082P05LogP0 := by
  have hBridge1 : q11EdgeS001G005082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G005082P05LogP1_exact : (q11EdgeS001G005082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G005082P05LogP1 := by
  have hBridge1 : q11EdgeS001G005082P05LogP1 = N3.frac (35358349351051794897025) (5698062198251361432033409) := rfl
  have hBridge2 : q11EdgeS001G005082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082P05LogY = N3.frac (188038159295) (2387061414847) := rfl
  have hInt4 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188038159295 : Int) * (188038159295 : Int) * (5698062198251361432033409 : Int) = (35358349351051794897025 : Int) * 2387061414847 * 2387061414847 := rfl
  have hBridge8 : (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogY) = N3.frac (35358349351051794897025) (5698062198251361432033409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P05LogY ^ 2) = (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogY) := pow_two q11EdgeS001G005082P05LogY
  have hBridge10 : (q11EdgeS001G005082P05LogY ^ 2) = N3.frac (35358349351051794897025) (5698062198251361432033409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35358349351051794897025 : Int) * (5698062198251361432033409 : Int) = (35358349351051794897025 : Int) * 1 * 5698062198251361432033409 := rfl
  have hBridge15 : (q11EdgeS001G005082P05LogP0 * (q11EdgeS001G005082P05LogY ^ 2)) = N3.frac (35358349351051794897025) (5698062198251361432033409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35358349351051794897025 : Int) * 5698062198251361432033409 = (35358349351051794897025 : Int) * 5698062198251361432033409 := rfl
  have hBridge19 : (q11EdgeS001G005082P05LogP0 * (q11EdgeS001G005082P05LogY ^ 2)) = q11EdgeS001G005082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P05LogY ^ 2) 0 q11EdgeS001G005082P05LogP0 q11EdgeS001G005082P05LogP1 q11EdgeS001G005082P05LogP0_exact hBridge19
theorem q11EdgeS001G005082P05LogP2_exact : (q11EdgeS001G005082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G005082P05LogP2 := by
  have hBridge1 : q11EdgeS001G005082P05LogP2 = N3.frac (1250212868831024885328220723872907830353850625) (32467912815141137351872610761459850092164492161281) := rfl
  have hBridge2 : q11EdgeS001G005082P05LogP1 = N3.frac (35358349351051794897025) (5698062198251361432033409) := rfl
  have hBridge3 : q11EdgeS001G005082P05LogY = N3.frac (188038159295) (2387061414847) := rfl
  have hInt4 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188038159295 : Int) * (188038159295 : Int) * (5698062198251361432033409 : Int) = (35358349351051794897025 : Int) * 2387061414847 * 2387061414847 := rfl
  have hBridge8 : (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogY) = N3.frac (35358349351051794897025) (5698062198251361432033409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P05LogY ^ 2) = (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogY) := pow_two q11EdgeS001G005082P05LogY
  have hBridge10 : (q11EdgeS001G005082P05LogY ^ 2) = N3.frac (35358349351051794897025) (5698062198251361432033409) := hBridge9.trans hBridge8
  have hInt11 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32467912815141137351872610761459850092164492161281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35358349351051794897025 : Int) * (35358349351051794897025 : Int) * (32467912815141137351872610761459850092164492161281 : Int) = (1250212868831024885328220723872907830353850625 : Int) * 5698062198251361432033409 * 5698062198251361432033409 := rfl
  have hBridge15 : (q11EdgeS001G005082P05LogP1 * (q11EdgeS001G005082P05LogY ^ 2)) = N3.frac (1250212868831024885328220723872907830353850625) (32467912815141137351872610761459850092164492161281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32467912815141137351872610761459850092164492161281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32467912815141137351872610761459850092164492161281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1250212868831024885328220723872907830353850625 : Int) * 32467912815141137351872610761459850092164492161281 = (1250212868831024885328220723872907830353850625 : Int) * 32467912815141137351872610761459850092164492161281 := rfl
  have hBridge19 : (q11EdgeS001G005082P05LogP1 * (q11EdgeS001G005082P05LogY ^ 2)) = q11EdgeS001G005082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P05LogY ^ 2) 1 q11EdgeS001G005082P05LogP1 q11EdgeS001G005082P05LogP2 q11EdgeS001G005082P05LogP1_exact hBridge19
theorem q11EdgeS001G005082P05LogP3_exact : (q11EdgeS001G005082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G005082P05LogP3 := by
  have hBridge1 : q11EdgeS001G005082P05LogP3 = N3.frac (44205463379308071529610375419997168415594360567080188237434106890625) (185004186668076657839780895957558804685277179164663996216579490633008236929) := rfl
  have hBridge2 : q11EdgeS001G005082P05LogP2 = N3.frac (1250212868831024885328220723872907830353850625) (32467912815141137351872610761459850092164492161281) := rfl
  have hBridge3 : q11EdgeS001G005082P05LogY = N3.frac (188038159295) (2387061414847) := rfl
  have hInt4 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188038159295 : Int) * (188038159295 : Int) * (5698062198251361432033409 : Int) = (35358349351051794897025 : Int) * 2387061414847 * 2387061414847 := rfl
  have hBridge8 : (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogY) = N3.frac (35358349351051794897025) (5698062198251361432033409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P05LogY ^ 2) = (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogY) := pow_two q11EdgeS001G005082P05LogY
  have hBridge10 : (q11EdgeS001G005082P05LogY ^ 2) = N3.frac (35358349351051794897025) (5698062198251361432033409) := hBridge9.trans hBridge8
  have hInt11 : (32467912815141137351872610761459850092164492161281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185004186668076657839780895957558804685277179164663996216579490633008236929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1250212868831024885328220723872907830353850625 : Int) * (35358349351051794897025 : Int) * (185004186668076657839780895957558804685277179164663996216579490633008236929 : Int) = (44205463379308071529610375419997168415594360567080188237434106890625 : Int) * 32467912815141137351872610761459850092164492161281 * 5698062198251361432033409 := rfl
  have hBridge15 : (q11EdgeS001G005082P05LogP2 * (q11EdgeS001G005082P05LogY ^ 2)) = N3.frac (44205463379308071529610375419997168415594360567080188237434106890625) (185004186668076657839780895957558804685277179164663996216579490633008236929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185004186668076657839780895957558804685277179164663996216579490633008236929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185004186668076657839780895957558804685277179164663996216579490633008236929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44205463379308071529610375419997168415594360567080188237434106890625 : Int) * 185004186668076657839780895957558804685277179164663996216579490633008236929 = (44205463379308071529610375419997168415594360567080188237434106890625 : Int) * 185004186668076657839780895957558804685277179164663996216579490633008236929 := rfl
  have hBridge19 : (q11EdgeS001G005082P05LogP2 * (q11EdgeS001G005082P05LogY ^ 2)) = q11EdgeS001G005082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P05LogY ^ 2) 2 q11EdgeS001G005082P05LogP2 q11EdgeS001G005082P05LogP3 q11EdgeS001G005082P05LogP2_exact hBridge19
theorem q11EdgeS001G005082P05LogP4_exact : (q11EdgeS001G005082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G005082P05LogP4 := by
  have hBridge1 : q11EdgeS001G005082P05LogP4 = N3.frac (1563032217390701435221734265095150735902618901700157058039778726236070612550997764812890625) (1054165362571606094696099726131111962975147414073190797390787547604593588224705751046826894515560961) := rfl
  have hBridge2 : q11EdgeS001G005082P05LogP3 = N3.frac (44205463379308071529610375419997168415594360567080188237434106890625) (185004186668076657839780895957558804685277179164663996216579490633008236929) := rfl
  have hBridge3 : q11EdgeS001G005082P05LogY = N3.frac (188038159295) (2387061414847) := rfl
  have hInt4 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188038159295 : Int) * (188038159295 : Int) * (5698062198251361432033409 : Int) = (35358349351051794897025 : Int) * 2387061414847 * 2387061414847 := rfl
  have hBridge8 : (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogY) = N3.frac (35358349351051794897025) (5698062198251361432033409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P05LogY ^ 2) = (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogY) := pow_two q11EdgeS001G005082P05LogY
  have hBridge10 : (q11EdgeS001G005082P05LogY ^ 2) = N3.frac (35358349351051794897025) (5698062198251361432033409) := hBridge9.trans hBridge8
  have hInt11 : (185004186668076657839780895957558804685277179164663996216579490633008236929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1054165362571606094696099726131111962975147414073190797390787547604593588224705751046826894515560961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44205463379308071529610375419997168415594360567080188237434106890625 : Int) * (35358349351051794897025 : Int) * (1054165362571606094696099726131111962975147414073190797390787547604593588224705751046826894515560961 : Int) = (1563032217390701435221734265095150735902618901700157058039778726236070612550997764812890625 : Int) * 185004186668076657839780895957558804685277179164663996216579490633008236929 * 5698062198251361432033409 := rfl
  have hBridge15 : (q11EdgeS001G005082P05LogP3 * (q11EdgeS001G005082P05LogY ^ 2)) = N3.frac (1563032217390701435221734265095150735902618901700157058039778726236070612550997764812890625) (1054165362571606094696099726131111962975147414073190797390787547604593588224705751046826894515560961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1054165362571606094696099726131111962975147414073190797390787547604593588224705751046826894515560961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1054165362571606094696099726131111962975147414073190797390787547604593588224705751046826894515560961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1563032217390701435221734265095150735902618901700157058039778726236070612550997764812890625 : Int) * 1054165362571606094696099726131111962975147414073190797390787547604593588224705751046826894515560961 = (1563032217390701435221734265095150735902618901700157058039778726236070612550997764812890625 : Int) * 1054165362571606094696099726131111962975147414073190797390787547604593588224705751046826894515560961 := rfl
  have hBridge19 : (q11EdgeS001G005082P05LogP3 * (q11EdgeS001G005082P05LogY ^ 2)) = q11EdgeS001G005082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P05LogY ^ 2) 3 q11EdgeS001G005082P05LogP3 q11EdgeS001G005082P05LogP4 q11EdgeS001G005082P05LogP3_exact hBridge19
theorem q11EdgeS001G005082P05LogP5_exact : (q11EdgeS001G005082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G005082P05LogP5 := by
  have hBridge1 : q11EdgeS001G005082P05LogP5 = N3.frac (55266239189449556098253685088351414410352054826323010226180257689240271303561927215092029468692223213314462890625) (6006699803175209271470270868606735887927089212123980041837494450053001629140061405005225498039616536336920067159126528146049) := rfl
  have hBridge2 : q11EdgeS001G005082P05LogP4 = N3.frac (1563032217390701435221734265095150735902618901700157058039778726236070612550997764812890625) (1054165362571606094696099726131111962975147414073190797390787547604593588224705751046826894515560961) := rfl
  have hBridge3 : q11EdgeS001G005082P05LogY = N3.frac (188038159295) (2387061414847) := rfl
  have hInt4 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188038159295 : Int) * (188038159295 : Int) * (5698062198251361432033409 : Int) = (35358349351051794897025 : Int) * 2387061414847 * 2387061414847 := rfl
  have hBridge8 : (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogY) = N3.frac (35358349351051794897025) (5698062198251361432033409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P05LogY ^ 2) = (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogY) := pow_two q11EdgeS001G005082P05LogY
  have hBridge10 : (q11EdgeS001G005082P05LogY ^ 2) = N3.frac (35358349351051794897025) (5698062198251361432033409) := hBridge9.trans hBridge8
  have hInt11 : (1054165362571606094696099726131111962975147414073190797390787547604593588224705751046826894515560961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6006699803175209271470270868606735887927089212123980041837494450053001629140061405005225498039616536336920067159126528146049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1563032217390701435221734265095150735902618901700157058039778726236070612550997764812890625 : Int) * (35358349351051794897025 : Int) * (6006699803175209271470270868606735887927089212123980041837494450053001629140061405005225498039616536336920067159126528146049 : Int) = (55266239189449556098253685088351414410352054826323010226180257689240271303561927215092029468692223213314462890625 : Int) * 1054165362571606094696099726131111962975147414073190797390787547604593588224705751046826894515560961 * 5698062198251361432033409 := rfl
  have hBridge15 : (q11EdgeS001G005082P05LogP4 * (q11EdgeS001G005082P05LogY ^ 2)) = N3.frac (55266239189449556098253685088351414410352054826323010226180257689240271303561927215092029468692223213314462890625) (6006699803175209271470270868606735887927089212123980041837494450053001629140061405005225498039616536336920067159126528146049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6006699803175209271470270868606735887927089212123980041837494450053001629140061405005225498039616536336920067159126528146049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6006699803175209271470270868606735887927089212123980041837494450053001629140061405005225498039616536336920067159126528146049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55266239189449556098253685088351414410352054826323010226180257689240271303561927215092029468692223213314462890625 : Int) * 6006699803175209271470270868606735887927089212123980041837494450053001629140061405005225498039616536336920067159126528146049 = (55266239189449556098253685088351414410352054826323010226180257689240271303561927215092029468692223213314462890625 : Int) * 6006699803175209271470270868606735887927089212123980041837494450053001629140061405005225498039616536336920067159126528146049 := rfl
  have hBridge19 : (q11EdgeS001G005082P05LogP4 * (q11EdgeS001G005082P05LogY ^ 2)) = q11EdgeS001G005082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P05LogY ^ 2) 4 q11EdgeS001G005082P05LogP4 q11EdgeS001G005082P05LogP5 q11EdgeS001G005082P05LogP4_exact hBridge19
theorem q11EdgeS001G005082P05LogP6_exact : (q11EdgeS001G005082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G005082P05LogP6 := by
  have hBridge1 : q11EdgeS001G005082P05LogP6 = N3.frac (1954122992579346987081702837601609621777681564986231912120953632249414534935464957436709550105422782165473752670395989948738105712890625) (34226549084716552984824786900329391288678734876861681060931677093225350244910522956739842897603247852267068410395573932141119208463400439960999351041) := rfl
  have hBridge2 : q11EdgeS001G005082P05LogP5 = N3.frac (55266239189449556098253685088351414410352054826323010226180257689240271303561927215092029468692223213314462890625) (6006699803175209271470270868606735887927089212123980041837494450053001629140061405005225498039616536336920067159126528146049) := rfl
  have hBridge3 : q11EdgeS001G005082P05LogY = N3.frac (188038159295) (2387061414847) := rfl
  have hInt4 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188038159295 : Int) * (188038159295 : Int) * (5698062198251361432033409 : Int) = (35358349351051794897025 : Int) * 2387061414847 * 2387061414847 := rfl
  have hBridge8 : (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogY) = N3.frac (35358349351051794897025) (5698062198251361432033409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P05LogY ^ 2) = (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogY) := pow_two q11EdgeS001G005082P05LogY
  have hBridge10 : (q11EdgeS001G005082P05LogY ^ 2) = N3.frac (35358349351051794897025) (5698062198251361432033409) := hBridge9.trans hBridge8
  have hInt11 : (6006699803175209271470270868606735887927089212123980041837494450053001629140061405005225498039616536336920067159126528146049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34226549084716552984824786900329391288678734876861681060931677093225350244910522956739842897603247852267068410395573932141119208463400439960999351041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55266239189449556098253685088351414410352054826323010226180257689240271303561927215092029468692223213314462890625 : Int) * (35358349351051794897025 : Int) * (34226549084716552984824786900329391288678734876861681060931677093225350244910522956739842897603247852267068410395573932141119208463400439960999351041 : Int) = (1954122992579346987081702837601609621777681564986231912120953632249414534935464957436709550105422782165473752670395989948738105712890625 : Int) * 6006699803175209271470270868606735887927089212123980041837494450053001629140061405005225498039616536336920067159126528146049 * 5698062198251361432033409 := rfl
  have hBridge15 : (q11EdgeS001G005082P05LogP5 * (q11EdgeS001G005082P05LogY ^ 2)) = N3.frac (1954122992579346987081702837601609621777681564986231912120953632249414534935464957436709550105422782165473752670395989948738105712890625) (34226549084716552984824786900329391288678734876861681060931677093225350244910522956739842897603247852267068410395573932141119208463400439960999351041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34226549084716552984824786900329391288678734876861681060931677093225350244910522956739842897603247852267068410395573932141119208463400439960999351041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34226549084716552984824786900329391288678734876861681060931677093225350244910522956739842897603247852267068410395573932141119208463400439960999351041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1954122992579346987081702837601609621777681564986231912120953632249414534935464957436709550105422782165473752670395989948738105712890625 : Int) * 34226549084716552984824786900329391288678734876861681060931677093225350244910522956739842897603247852267068410395573932141119208463400439960999351041 = (1954122992579346987081702837601609621777681564986231912120953632249414534935464957436709550105422782165473752670395989948738105712890625 : Int) * 34226549084716552984824786900329391288678734876861681060931677093225350244910522956739842897603247852267068410395573932141119208463400439960999351041 := rfl
  have hBridge19 : (q11EdgeS001G005082P05LogP5 * (q11EdgeS001G005082P05LogY ^ 2)) = q11EdgeS001G005082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P05LogY ^ 2) 5 q11EdgeS001G005082P05LogP5 q11EdgeS001G005082P05LogP6 q11EdgeS001G005082P05LogP5_exact hBridge19
def q11EdgeS001G005082P05LogPositive : QI := ⟨((935708690561 : Rat) / 1099511627776), ((935708690563 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G005082P05LogPositive_exact : logPos q11EdgeS001G005082P05LogArgument q11EdgeS001G005082P05LogK = q11EdgeS001G005082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G005082P05LogArgument q11EdgeS001G005082P05LogK q11EdgeS001G005082P05LogDown q11EdgeS001G005082P05LogUp q11EdgeS001G005082P05LogY q11EdgeS001G005082P05LogH0 q11EdgeS001G005082P05LogP6 q11EdgeS001G005082P05LogPositive
    q11EdgeS001G005082P05LogDown_exact q11EdgeS001G005082P05LogUp_exact q11EdgeS001G005082P05LogY_exact q11EdgeS001G005082P05LogH0_exact q11EdgeS001G005082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P05LogDown = N3.frac (1287549787071) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G005082P05LogUp = N3.frac (20117965423) (17179869184) := rfl
  have hBridge6 : q11EdgeS001G005082P05LogY = N3.frac (188038159295) (2387061414847) := rfl
  have hBridge7 : q11EdgeS001G005082P05LogH0 = N3.frac (595897907601251283646345480905380141307435088541488064141977503267161500692464752428010191580649475171588837342703838947744676) (594663280514345717875556815992066852904781832000274024141911950555247161284866079095517324305922037097355086648753526286458851) := rfl
  have hBridge8 : q11EdgeS001G005082P05LogP6 = N3.frac (1954122992579346987081702837601609621777681564986231912120953632249414534935464957436709550105422782165473752670395989948738105712890625) (34226549084716552984824786900329391288678734876861681060931677093225350244910522956739842897603247852267068410395573932141119208463400439960999351041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1287549787071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287549787070 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G005082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2387061414847 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2387061414846 rfl
  have hInt15 : (0 : Int) * 2387061414847 ≤ (188038159295 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188038159295 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G005082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (594663280514345717875556815992066852904781832000274024141911950555247161284866079095517324305922037097355086648753526286458851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1419497771742132535192522552259957537822699151666434772159894575804105796056432825174662994213094000134488854217325872186334870685505960797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (188038159295 : Int) * (595897907601251283646345480905380141307435088541488064141977503267161500692464752428010191580649475171588837342703838947744676 : Int) * (1419497771742132535192522552259957537822699151666434772159894575804105796056432825174662994213094000134488854217325872186334870685505960797 : Int) = (112051545673081280215614739983089251833697088747036761821470343255656897209700939923230918424325633851873369254491188974064038566676163420 : Int) * 2387061414847 * 594663280514345717875556815992066852904781832000274024141911950555247161284866079095517324305922037097355086648753526286458851 := rfl
  have hBridge21 : (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogH0) = N3.frac (112051545673081280215614739983089251833697088747036761821470343255656897209700939923230918424325633851873369254491188974064038566676163420) (1419497771742132535192522552259957537822699151666434772159894575804105796056432825174662994213094000134488854217325872186334870685505960797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1419497771742132535192522552259957537822699151666434772159894575804105796056432825174662994213094000134488854217325872186334870685505960797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1419497771742132535192522552259957537822699151666434772159894575804105796056432825174662994213094000134488854217325872186334870685505960797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (112051545673081280215614739983089251833697088747036761821470343255656897209700939923230918424325633851873369254491188974064038566676163420 : Int) * (1419497771742132535192522552259957537822699151666434772159894575804105796056432825174662994213094000134488854217325872186334870685505960797 : Int) = (224103091346162560431229479966178503667394177494073523642940686511313794419401879846461836848651267703746738508982377948128077133352326840 : Int) * 1 * 1419497771742132535192522552259957537822699151666434772159894575804105796056432825174662994213094000134488854217325872186334870685505960797 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogH0)) = N3.frac (224103091346162560431229479966178503667394177494073523642940686511313794419401879846461836848651267703746738508982377948128077133352326840) (1419497771742132535192522552259957537822699151666434772159894575804105796056432825174662994213094000134488854217325872186334870685505960797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34226549084716552984824786900329391288678734876861681060931677093225350244910522956739842897603247852267068410395573932141119208463400439960999351041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (81700874683493787831916696738695548339891737488403448716426433138155044874223230890034083161649312963495042356223797953403371185820733391030025388395978282305727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (188038159295 : Int) * (1954122992579346987081702837601609621777681564986231912120953632249414534935464957436709550105422782165473752670395989948738105712890625 : Int) * (81700874683493787831916696738695548339891737488403448716426433138155044874223230890034083161649312963495042356223797953403371185820733391030025388395978282305727 : Int) = (367449690560657351683947545356784985808236387192665970773212320408224259490683302211374385263371273156153438553777352788710034806277076878662109375 : Int) * 2387061414847 * 34226549084716552984824786900329391288678734876861681060931677093225350244910522956739842897603247852267068410395573932141119208463400439960999351041 := rfl
  have hBridge31 : (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogP6) = N3.frac (367449690560657351683947545356784985808236387192665970773212320408224259490683302211374385263371273156153438553777352788710034806277076878662109375) (81700874683493787831916696738695548339891737488403448716426433138155044874223230890034083161649312963495042356223797953403371185820733391030025388395978282305727) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2387061414847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (188038159295 : Int) * (188038159295 : Int) * (5698062198251361432033409 : Int) = (35358349351051794897025 : Int) * 2387061414847 * 2387061414847 := rfl
  have hBridge36 : (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogY) = N3.frac (35358349351051794897025) (5698062198251361432033409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G005082P05LogY ^ 2) = (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogY) := pow_two q11EdgeS001G005082P05LogY
  have hBridge38 : (q11EdgeS001G005082P05LogY ^ 2) = N3.frac (35358349351051794897025) (5698062198251361432033409) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5698062198251361432033409 - (35358349351051794897025 : Int) * 1) * (5698062198251361432033409 : Int) = (5662703848900309637136384 : Int) * 1 * 5698062198251361432033409 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G005082P05LogY ^ 2)) = N3.frac (5662703848900309637136384) (5698062198251361432033409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (81700874683493787831916696738695548339891737488403448716426433138155044874223230890034083161649312963495042356223797953403371185820733391030025388395978282305727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5698062198251361432033409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81193893894440273682361190525005973268327039638059049385719849713015808252470544630845511542130656190840682323235156245806094426664245632037171258445003491377152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5662703848900309637136384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (367449690560657351683947545356784985808236387192665970773212320408224259490683302211374385263371273156153438553777352788710034806277076878662109375 : Int) * 5698062198251361432033409 * (81193893894440273682361190525005973268327039638059049385719849713015808252470544630845511542130656190840682323235156245806094426664245632037171258445003491377152 : Int) = (367449690560657351683947545356784985808236387192665970773212320408224259490683302211374385263371273156153438553777352788710034806277076878662109375 : Int) * 81700874683493787831916696738695548339891737488403448716426433138155044874223230890034083161649312963495042356223797953403371185820733391030025388395978282305727 * (5662703848900309637136384 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogP6) / ((1 : Rat) - (q11EdgeS001G005082P05LogY ^ 2))) = N3.frac (367449690560657351683947545356784985808236387192665970773212320408224259490683302211374385263371273156153438553777352788710034806277076878662109375) (81193893894440273682361190525005973268327039638059049385719849713015808252470544630845511542130656190840682323235156245806094426664245632037171258445003491377152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81193893894440273682361190525005973268327039638059049385719849713015808252470544630845511542130656190840682323235156245806094426664245632037171258445003491377152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40596946947220136841180595262502986634163519819029524692859924856507904126235272315422755771065328095420341161617578122903047213332122816018585629222501745688576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (367449690560657351683947545356784985808236387192665970773212320408224259490683302211374385263371273156153438553777352788710034806277076878662109375 : Int) * (40596946947220136841180595262502986634163519819029524692859924856507904126235272315422755771065328095420341161617578122903047213332122816018585629222501745688576 : Int) = (367449690560657351683947545356784985808236387192665970773212320408224259490683302211374385263371273156153438553777352788710034806277076878662109375 : Int) * 1 * 81193893894440273682361190525005973268327039638059049385719849713015808252470544630845511542130656190840682323235156245806094426664245632037171258445003491377152 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogP6) / ((1 : Rat) - (q11EdgeS001G005082P05LogY ^ 2)))) = N3.frac (367449690560657351683947545356784985808236387192665970773212320408224259490683302211374385263371273156153438553777352788710034806277076878662109375) (40596946947220136841180595262502986634163519819029524692859924856507904126235272315422755771065328095420341161617578122903047213332122816018585629222501745688576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G005082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G005082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G005082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G005082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((20117965423 : Int) * 1099511627776 - (1287549787071 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G005082P05LogUp - q11EdgeS001G005082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1287549787071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1287549787071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1287549787071 : Int) = (1 : Int) * 1099511627776 * (1287549787071 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G005082P05LogUp - q11EdgeS001G005082P05LogDown) / q11EdgeS001G005082P05LogDown) = N3.frac (1) (1287549787071) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1419497771742132535192522552259957537822699151666434772159894575804105796056432825174662994213094000134488854217325872186334870685505960797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40596946947220136841180595262502986634163519819029524692859924856507904126235272315422755771065328095420341161617578122903047213332122816018585629222501745688576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1339699249258264515758959643662598558927396154027974314864377520264760836165763986408950940445155827148871258333380078055800558039960052928613325764342557607723008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((224103091346162560431229479966178503667394177494073523642940686511313794419401879846461836848651267703746738508982377948128077133352326840 : Int) * 40596946947220136841180595262502986634163519819029524692859924856507904126235272315422755771065328095420341161617578122903047213332122816018585629222501745688576 - (367449690560657351683947545356784985808236387192665970773212320408224259490683302211374385263371273156153438553777352788710034806277076878662109375 : Int) * 1419497771742132535192522552259957537822699151666434772159894575804105796056432825174662994213094000134488854217325872186334870685505960797) * (1339699249258264515758959643662598558927396154027974314864377520264760836165763986408950940445155827148871258333380078055800558039960052928613325764342557607723008 : Int) = (211504906319383274799955039592478385362026036651832869740485307817800632281472943949599548358991542192724155097149313328614199996451318722873995183493150954348385 : Int) * 1419497771742132535192522552259957537822699151666434772159894575804105796056432825174662994213094000134488854217325872186334870685505960797 * 40596946947220136841180595262502986634163519819029524692859924856507904126235272315422755771065328095420341161617578122903047213332122816018585629222501745688576 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogP6) / ((1 : Rat) - (q11EdgeS001G005082P05LogY ^ 2))))) = N3.frac (211504906319383274799955039592478385362026036651832869740485307817800632281472943949599548358991542192724155097149313328614199996451318722873995183493150954348385) (1339699249258264515758959643662598558927396154027974314864377520264760836165763986408950940445155827148871258333380078055800558039960052928613325764342557607723008) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G005082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1339699249258264515758959643662598558927396154027974314864377520264760836165763986408950940445155827148871258333380078055800558039960052928613325764342557607723008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (638818382863170869712333509284304885352800442708956868583859214908962648470766061024165601942613519262729291121187247302913931865673090423876440889521864704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((211504906319383274799955039592478385362026036651832869740485307817800632281472943949599548358991542192724155097149313328614199996451318722873995183493150954348385 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1339699249258264515758959643662598558927396154027974314864377520264760836165763986408950940445155827148871258333380078055800558039960052928613325764342557607723008) * (638818382863170869712333509284304885352800442708956868583859214908962648470766061024165601942613519262729291121187247302913931865673090423876440889521864704000000000000000000000 : Int) = (543648559446823466417305473495529069049493941682828929093594807174289184675199965402061738376071293586477101967639207826116031165454298012885933940363228331562683897759936820693 : Int) * 1339699249258264515758959643662598558927396154027974314864377520264760836165763986408950940445155827148871258333380078055800558039960052928613325764342557607723008 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogP6) / ((1 : Rat) - (q11EdgeS001G005082P05LogY ^ 2))))) + ((q11EdgeS001G005082P05LogK : Rat) * L2.lo)) = N3.frac (543648559446823466417305473495529069049493941682828929093594807174289184675199965402061738376071293586477101967639207826116031165454298012885933940363228331562683897759936820693) (638818382863170869712333509284304885352800442708956868583859214908962648470766061024165601942613519262729291121187247302913931865673090423876440889521864704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1419497771742132535192522552259957537822699151666434772159894575804105796056432825174662994213094000134488854217325872186334870685505960797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40596946947220136841180595262502986634163519819029524692859924856507904126235272315422755771065328095420341161617578122903047213332122816018585629222501745688576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1339699249258264515758959643662598558927396154027974314864377520264760836165763986408950940445155827148871258333380078055800558039960052928613325764342557607723008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((224103091346162560431229479966178503667394177494073523642940686511313794419401879846461836848651267703746738508982377948128077133352326840 : Int) * 40596946947220136841180595262502986634163519819029524692859924856507904126235272315422755771065328095420341161617578122903047213332122816018585629222501745688576 + (367449690560657351683947545356784985808236387192665970773212320408224259490683302211374385263371273156153438553777352788710034806277076878662109375 : Int) * 1419497771742132535192522552259957537822699151666434772159894575804105796056432825174662994213094000134488854217325872186334870685505960797) * (1339699249258264515758959643662598558927396154027974314864377520264760836165763986408950940445155827148871258333380078055800558039960052928613325764342557607723008 : Int) = (211504906319407526479532042977689525900019584460896213342040023771871664294619886750725933456937492902151537601177619455558749301735373585171209470567142653567135 : Int) * 1419497771742132535192522552259957537822699151666434772159894575804105796056432825174662994213094000134488854217325872186334870685505960797 * 40596946947220136841180595262502986634163519819029524692859924856507904126235272315422755771065328095420341161617578122903047213332122816018585629222501745688576 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogP6) / ((1 : Rat) - (q11EdgeS001G005082P05LogY ^ 2))))) = N3.frac (211504906319407526479532042977689525900019584460896213342040023771871664294619886750725933456937492902151537601177619455558749301735373585171209470567142653567135) (1339699249258264515758959643662598558927396154027974314864377520264760836165763986408950940445155827148871258333380078055800558039960052928613325764342557607723008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1339699249258264515758959643662598558927396154027974314864377520264760836165763986408950940445155827148871258333380078055800558039960052928613325764342557607723008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1287549787071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1339699249258264515758959643662598558927396154027974314864377520264760836165763986408950940445155827148871258333380078055800558039960052928613325764342557607723008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((211504906319407526479532042977689525900019584460896213342040023771871664294619886750725933456937492902151537601177619455558749301735373585171209470567142653567135 : Int) * 1287549787071 + (1 : Int) * 1339699249258264515758959643662598558927396154027974314864377520264760836165763986408950940445155827148871258333380078055800558039960052928613325764342557607723008) * (1339699249258264515758959643662598558927396154027974314864377520264760836165763986408950940445155827148871258333380078055800558039960052928613325764342557607723008 : Int) = (211504906320448029349953774337083565951338875087506931362793821104751699876211170342676683281713354329004516969378400124237563389861664236938443553184516195098783 : Int) * 1339699249258264515758959643662598558927396154027974314864377520264760836165763986408950940445155827148871258333380078055800558039960052928613325764342557607723008 * 1287549787071 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogP6) / ((1 : Rat) - (q11EdgeS001G005082P05LogY ^ 2))))) + ((q11EdgeS001G005082P05LogUp - q11EdgeS001G005082P05LogDown) / q11EdgeS001G005082P05LogDown)) = N3.frac (211504906320448029349953774337083565951338875087506931362793821104751699876211170342676683281713354329004516969378400124237563389861664236938443553184516195098783) (1339699249258264515758959643662598558927396154027974314864377520264760836165763986408950940445155827148871258333380078055800558039960052928613325764342557607723008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G005082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1339699249258264515758959643662598558927396154027974314864377520264760836165763986408950940445155827148871258333380078055800558039960052928613325764342557607723008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (638818382863170869712333509284304885352800442708956868583859214908962648470766061024165601942613519262729291121187247302913931865673090423876440889521864704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((211504906320448029349953774337083565951338875087506931362793821104751699876211170342676683281713354329004516969378400124237563389861664236938443553184516195098783 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1339699249258264515758959643662598558927396154027974314864377520264760836165763986408950940445155827148871258333380078055800558039960052928613325764342557607723008) * (638818382863170869712333509284304885352800442708956868583859214908962648470766061024165601942613519262729291121187247302913931865673090423876440889521864704000000000000000000000 : Int) = (543648559447331180951749535725574123058488901551897389644492362258984543862136631849387395151969071202352972106129046723235665150851506032199864894214606435619524472865767279147 : Int) * 1339699249258264515758959643662598558927396154027974314864377520264760836165763986408950940445155827148871258333380078055800558039960052928613325764342557607723008 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogP6) / ((1 : Rat) - (q11EdgeS001G005082P05LogY ^ 2))))) + ((q11EdgeS001G005082P05LogUp - q11EdgeS001G005082P05LogDown) / q11EdgeS001G005082P05LogDown)) + ((q11EdgeS001G005082P05LogK : Rat) * L2.hi)) = N3.frac (543648559447331180951749535725574123058488901551897389644492362258984543862136631849387395151969071202352972106129046723235665150851506032199864894214606435619524472865767279147) (638818382863170869712333509284304885352800442708956868583859214908962648470766061024165601942613519262729291121187247302913931865673090423876440889521864704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (638818382863170869712333509284304885352800442708956868583859214908962648470766061024165601942613519262729291121187247302913931865673090423876440889521864704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (935708690561 : Int) * 638818382863170869712333509284304885352800442708956868583859214908962648470766061024165601942613519262729291121187247302913931865673090423876440889521864704000000000000000000000 ≤ (543648559446823466417305473495529069049493941682828929093594807174289184675199965402061738376071293586477101967639207826116031165454298012885933940363228331562683897759936820693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 261195142079289334764730826370854167198521407411446289144615754541927768037970296981140883669052279764235135270321684864462401264042495791156803972003351261372493799078670368768 rfl
  have hInt114 : (543648559446823466417305473495529069049493941682828929093594807174289184675199965402061738376071293586477101967639207826116031165454298012885933940363228331562683897759936820693 : Int) * 1099511627776 < ((935708690561 : Int)+1) * 638818382863170869712333509284304885352800442708956868583859214908962648470766061024165601942613519262729291121187247302913931865673090423876440889521864704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377623240783881534947602682913450718154279035297510579439243460367034880432795764043024718273561239498494155850865562438451530601630594632719636917518513442627506200921329631231 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogP6) / ((1 : Rat) - (q11EdgeS001G005082P05LogY ^ 2))))) + ((q11EdgeS001G005082P05LogK : Rat) * L2.lo))) = N3.frac (935708690561) 1099511627776 := root129_rdn_cert (935708690561 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (638818382863170869712333509284304885352800442708956868583859214908962648470766061024165601942613519262729291121187247302913931865673090423876440889521864704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((935708690563 : Int)-1) * 638818382863170869712333509284304885352800442708956868583859214908962648470766061024165601942613519262729291121187247302913931865673090423876440889521864704000000000000000000000 < (543648559447331180951749535725574123058488901551897389644492362258984543862136631849387395151969071202352972106129046723235665150851506032199864894214606435619524472865767279147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180614793428243346827075224334432153264979857802301909552776464334695120085400079592624791938973196432859160357143798654962872639910475189681438654862976519708124642116550787071 rfl
  have hInt118 : (543648559447331180951749535725574123058488901551897389644492362258984543862136631849387395151969071202352972106129046723235665150851506032199864894214606435619524472865767279147 : Int) * 1099511627776 ≤ (935708690563 : Int) * 638818382863170869712333509284304885352800442708956868583859214908962648470766061024165601942613519262729291121187247302913931865673090423876440889521864704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 458203589434927522885258284949872732087820584906654959031082750574267528385365981431540810003640322829870130764043448647951059225762615234195002234658888184291875357883449212928 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogP6) / ((1 : Rat) - (q11EdgeS001G005082P05LogY ^ 2))))) + ((q11EdgeS001G005082P05LogUp - q11EdgeS001G005082P05LogDown) / q11EdgeS001G005082P05LogDown)) + ((q11EdgeS001G005082P05LogK : Rat) * L2.hi))) = N3.frac (935708690563) 1099511627776 := root129_rup_cert (935708690563 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G005082P05LogPositive.lo = N3.frac (935708690561) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G005082P05LogPositive.hi = N3.frac (935708690563) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (935708690561 : Int) * 1099511627776 = (935708690561 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogP6) / ((1 : Rat) - (q11EdgeS001G005082P05LogY ^ 2))))) + ((q11EdgeS001G005082P05LogK : Rat) * L2.lo))) = q11EdgeS001G005082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (935708690563 : Int) * 1099511627776 = (935708690563 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G005082P05LogY * q11EdgeS001G005082P05LogP6) / ((1 : Rat) - (q11EdgeS001G005082P05LogY ^ 2))))) + ((q11EdgeS001G005082P05LogUp - q11EdgeS001G005082P05LogDown) / q11EdgeS001G005082P05LogDown)) + ((q11EdgeS001G005082P05LogK : Rat) * L2.hi))) = q11EdgeS001G005082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G005082P05LogValue : QI := ⟨((935708690561 : Rat) / 1099511627776), ((935708690563 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G005082P05LogValue_exact : logI q11EdgeS001G005082P05LogArgument = q11EdgeS001G005082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G005082P05LogArgument q11EdgeS001G005082P05LogK q11EdgeS001G005082P05LogPositive q11EdgeS001G005082P05LogValue q11EdgeS001G005082P05LogK_exact q11EdgeS001G005082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P05LogArgument = N3.frac (14673450969149203611113499482411686787891609) (6265245088842821810324207157176878506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6265245088842821810324207157176878506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6265245088842821810324207157176878506249999 rfl
  have hInt7 : (0 : Int) * 6265245088842821810324207157176878506250000 < (14673450969149203611113499482411686787891609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14673450969149203611113499482411686787891608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G005082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082P05LogPositive.lo = N3.frac (935708690561) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G005082P05LogPositive.hi = N3.frac (935708690563) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G005082P05LogValue.lo = N3.frac (935708690561) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G005082P05LogValue.hi = N3.frac (935708690563) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (935708690561 : Int) * 1099511627776 = (935708690561 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G005082P05LogPositive.lo = q11EdgeS001G005082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (935708690563 : Int) * 1099511627776 = (935708690563 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G005082P05LogPositive.hi = q11EdgeS001G005082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G005082P05AtanMagnitude : Rat := ((3825376050818721894853 : Rat) / 199872556825000000000)
def q11EdgeS001G005082P05AtanReduced : Rat := ((199872556825000000000 : Rat) / 3825376050818721894853)
def q11EdgeS001G005082P05AtanRatio : Rat := ((199872556825000000000 : Rat) / 3825376050818721894853)
def q11EdgeS001G005082P05AtanDown : Rat := ((57448522023 : Rat) / 1099511627776)
def q11EdgeS001G005082P05AtanUp : Rat := ((7181065253 : Rat) / 137438953472)
def q11EdgeS001G005082P05AtanIndex : Nat := 0
theorem q11EdgeS001G005082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G005082P05AtanArgument = q11EdgeS001G005082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G005082P05AtanArgument = N3.frac (3825376050818721894853) (199872556825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (199872556825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199872556824999999999 rfl
  have hInt5 : (0 : Int) * 199872556825000000000 ≤ (3825376050818721894853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3825376050818721894853 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G005082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G005082P05AtanMagnitude = N3.frac (3825376050818721894853) (199872556825000000000) := rfl
  have hInt8 : (199872556825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (199872556825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3825376050818721894853 : Int) * 199872556825000000000 = (3825376050818721894853 : Int) * 199872556825000000000 := rfl
  have hBridge11 : q11EdgeS001G005082P05AtanArgument = q11EdgeS001G005082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G005082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G005082P05AtanMagnitude = q11EdgeS001G005082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G005082P05AtanMagnitude = N3.frac (3825376050818721894853) (199872556825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (199872556825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199872556824999999999 rfl
  have hInt5 : (1 : Int) * 199872556825000000000 < (3825376050818721894853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3625503493993721894852 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G005082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (199872556825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3825376050818721894853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3825376050818721894853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 199872556825000000000 * (3825376050818721894853 : Int) = (199872556825000000000 : Int) * 1 * (3825376050818721894853 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G005082P05AtanMagnitude) = N3.frac (199872556825000000000) (3825376050818721894853) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G005082P05AtanReduced = N3.frac (199872556825000000000) (3825376050818721894853) := rfl
  have hInt14 : (3825376050818721894853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3825376050818721894853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (199872556825000000000 : Int) * 3825376050818721894853 = (199872556825000000000 : Int) * 3825376050818721894853 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G005082P05AtanMagnitude) = q11EdgeS001G005082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G005082P05AtanIndex_exact : atIdx q11EdgeS001G005082P05AtanReduced = q11EdgeS001G005082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G005082P05AtanReduced = N3.frac (199872556825000000000) (3825376050818721894853) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3825376050818721894853 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3825376050818721894852 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (199872556825000000000 : Int) * 8 < (1 : Int) * 3825376050818721894853 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2226395596218721894852 rfl
  have hBridge13 : q11EdgeS001G005082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G005082P05AtanIndex]
theorem q11EdgeS001G005082P05AtanRatio_exact : (q11EdgeS001G005082P05AtanReduced - (q11EdgeS001G005082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G005082P05AtanReduced * ((q11EdgeS001G005082P05AtanIndex : Rat) / 4)) = q11EdgeS001G005082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G005082P05AtanReduced = N3.frac (199872556825000000000) (3825376050818721894853) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G005082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G005082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G005082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G005082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3825376050818721894853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3825376050818721894853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((199872556825000000000 : Int) * 1 - (0 : Int) * 3825376050818721894853) * (3825376050818721894853 : Int) = (199872556825000000000 : Int) * 3825376050818721894853 * 1 := rfl
  have hBridge16 : (q11EdgeS001G005082P05AtanReduced - ((q11EdgeS001G005082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (199872556825000000000) (3825376050818721894853) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3825376050818721894853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (199872556825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3825376050818721894853 * 1 := rfl
  have hBridge22 : (q11EdgeS001G005082P05AtanReduced * ((q11EdgeS001G005082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G005082P05AtanReduced * ((q11EdgeS001G005082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3825376050818721894853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3825376050818721894853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (199872556825000000000 : Int) * 1 * (3825376050818721894853 : Int) = (199872556825000000000 : Int) * 3825376050818721894853 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082P05AtanReduced - ((q11EdgeS001G005082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082P05AtanReduced * ((q11EdgeS001G005082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (199872556825000000000) (3825376050818721894853) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G005082P05AtanRatio = N3.frac (199872556825000000000) (3825376050818721894853) := rfl
  have hInt35 : (3825376050818721894853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3825376050818721894853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (199872556825000000000 : Int) * 3825376050818721894853 = (199872556825000000000 : Int) * 3825376050818721894853 := rfl
  have hBridge38 : ((q11EdgeS001G005082P05AtanReduced - ((q11EdgeS001G005082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082P05AtanReduced * ((q11EdgeS001G005082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G005082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G005082P05AtanDown_exact : rdn q11EdgeS001G005082P05AtanRatio = q11EdgeS001G005082P05AtanDown := by
  have hBridge1 : q11EdgeS001G005082P05AtanRatio = N3.frac (199872556825000000000) (3825376050818721894853) := rfl
  have hInt2 : 0 < (3825376050818721894853 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (57448522023 : Int) * 3825376050818721894853 ≤ (199872556825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 690696414025139152381 rfl
  have hInt4 : (199872556825000000000 : Int) * 1099511627776 < ((57448522023 : Int)+1) * 3825376050818721894853 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3134679636793582742471 rfl
  have hBridge5 : (rdn q11EdgeS001G005082P05AtanRatio) = N3.frac (57448522023) 1099511627776 := root129_rdn_cert (57448522023 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082P05AtanDown = N3.frac (57448522023) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57448522023 : Int) * 1099511627776 = (57448522023 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G005082P05AtanRatio) = q11EdgeS001G005082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G005082P05AtanUp_exact : rup q11EdgeS001G005082P05AtanRatio = q11EdgeS001G005082P05AtanUp := by
  have hBridge1 : q11EdgeS001G005082P05AtanRatio = N3.frac (199872556825000000000) (3825376050818721894853) := rfl
  have hInt2 : 0 < (3825376050818721894853 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((57448522024 : Int)-1) * 3825376050818721894853 < (199872556825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 690696414025139152380 rfl
  have hInt4 : (199872556825000000000 : Int) * 1099511627776 ≤ (57448522024 : Int) * 3825376050818721894853 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3134679636793582742472 rfl
  have hBridge5 : (rup q11EdgeS001G005082P05AtanRatio) = N3.frac (57448522024) 1099511627776 := root129_rup_cert (57448522024 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082P05AtanUp = N3.frac (7181065253) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57448522024 : Int) * 137438953472 = (7181065253 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G005082P05AtanRatio) = q11EdgeS001G005082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G005082P05AtanH0 : Rat := ((993263000328881844786967389356716630616948181817323033813203769309172442674213033671889163476201524226368275995096034599117 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G005082P05AtanH1 : Rat := ((821010626594466994188502142402875892934838380982556870335352958003097207995279083826289319838018601 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G005082P05AtanH2 : Rat := ((135782496732343401152829292725931185772109616531367986475382923560408226157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G005082P05AtanH3 : Rat := ((16042458809423129003573829671041751138095469993511 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G005082P05AtanH4 : Rat := ((13268481021617276877655175 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G005082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082P05AtanP1 : Rat := ((3300332682627116012529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G005082P05AtanP2 : Rat := ((10892195816016696067503234838726272884975841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G005082P05AtanP3 : Rat := ((35947869837174231497067251828910861303206889473671544480418311889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G005082P05AtanP4 : Rat := ((118639929694451619529205054912349561148437670598966049749191386262548647171743153657281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G005082P05AtanP5 : Rat := ((391551237435181953636770297181293200364369437903709459259811003344134675570834132828099191521351403768073649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G005082P05AtanP6 : Rat := ((1292249345830420908925188788576545966989141684259706309213309132228610415035223316677647417985300441455709989474127630276478748321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G005082P05AtanH6_exact : hsum (-q11EdgeS001G005082P05AtanDown ^ 2) 6 0 = q11EdgeS001G005082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G005082P05AtanDown = N3.frac (57448522023) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57448522023 : Int) * (57448522023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3300332682627116012529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanDown) = N3.frac (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P05AtanDown ^ 2) = (q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanDown) := pow_two q11EdgeS001G005082P05AtanDown
  have hBridge8 : (q11EdgeS001G005082P05AtanDown ^ 2) = N3.frac (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P05AtanDown ^ 2)) = N3.frac (-3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G005082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G005082P05AtanH5_exact : hsum (-q11EdgeS001G005082P05AtanDown ^ 2) 5 1 = q11EdgeS001G005082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G005082P05AtanDown = N3.frac (57448522023) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57448522023 : Int) * (57448522023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3300332682627116012529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanDown) = N3.frac (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P05AtanDown ^ 2) = (q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanDown) := pow_two q11EdgeS001G005082P05AtanDown
  have hBridge8 : (q11EdgeS001G005082P05AtanDown ^ 2) = N3.frac (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P05AtanDown ^ 2)) = N3.frac (-3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3300332682627116012529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P05AtanDown ^ 2)) * q11EdgeS001G005082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082P05AtanDown ^ 2)) * q11EdgeS001G005082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082P05AtanDown ^ 2)) * q11EdgeS001G005082P05AtanH6)) = q11EdgeS001G005082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P05AtanDown ^ 2) 5 0 q11EdgeS001G005082P05AtanH6 q11EdgeS001G005082P05AtanH5 q11EdgeS001G005082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2c5517f09ae39c21 : q11EdgeS001G005082P05AtanH4 = N3.frac (13268481021617276877655175) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G005082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P05AtanH4_exact : hsum (-q11EdgeS001G005082P05AtanDown ^ 2) 4 2 = q11EdgeS001G005082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G005082P05AtanDown = N3.frac (57448522023) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57448522023 : Int) * (57448522023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3300332682627116012529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanDown) = N3.frac (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P05AtanDown ^ 2) = (q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanDown) := pow_two q11EdgeS001G005082P05AtanDown
  have hBridge8 : (q11EdgeS001G005082P05AtanDown ^ 2) = N3.frac (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P05AtanDown ^ 2)) = N3.frac (-3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P05AtanH4 = N3.frac (13268481021617276877655175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2c5517f09ae39c21
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3300332682627116012529 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3300332682627116012529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P05AtanDown ^ 2)) * q11EdgeS001G005082P05AtanH5) = N3.frac (-3300332682627116012529) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3300332682627116012529 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13268481021617276877655175 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082P05AtanDown ^ 2)) * q11EdgeS001G005082P05AtanH5)) = N3.frac (13268481021617276877655175) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13268481021617276877655175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13268481021617276877655175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082P05AtanDown ^ 2)) * q11EdgeS001G005082P05AtanH5)) = q11EdgeS001G005082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P05AtanDown ^ 2) 4 1 q11EdgeS001G005082P05AtanH5 q11EdgeS001G005082P05AtanH4 q11EdgeS001G005082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_65f7ad2f14f79e2e : q11EdgeS001G005082P05AtanH3 = N3.frac (16042458809423129003573829671041751138095469993511) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G005082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P05AtanH3_exact : hsum (-q11EdgeS001G005082P05AtanDown ^ 2) 3 3 = q11EdgeS001G005082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G005082P05AtanDown = N3.frac (57448522023) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57448522023 : Int) * (57448522023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3300332682627116012529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanDown) = N3.frac (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P05AtanDown ^ 2) = (q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanDown) := pow_two q11EdgeS001G005082P05AtanDown
  have hBridge8 : (q11EdgeS001G005082P05AtanDown ^ 2) = N3.frac (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P05AtanDown ^ 2)) = N3.frac (-3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P05AtanH3 = N3.frac (16042458809423129003573829671041751138095469993511) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_65f7ad2f14f79e2e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P05AtanH4 = N3.frac (13268481021617276877655175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2c5517f09ae39c21
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3300332682627116012529 : Int) * (13268481021617276877655175 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4865600173829013809529069833908868302826854175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P05AtanDown ^ 2)) * q11EdgeS001G005082P05AtanH4) = N3.frac (-4865600173829013809529069833908868302826854175) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4865600173829013809529069833908868302826854175 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16042458809423129003573829671041751138095469993511 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082P05AtanDown ^ 2)) * q11EdgeS001G005082P05AtanH4)) = N3.frac (16042458809423129003573829671041751138095469993511) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16042458809423129003573829671041751138095469993511 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16042458809423129003573829671041751138095469993511 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082P05AtanDown ^ 2)) * q11EdgeS001G005082P05AtanH4)) = q11EdgeS001G005082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P05AtanDown ^ 2) 3 2 q11EdgeS001G005082P05AtanH4 q11EdgeS001G005082P05AtanH3 q11EdgeS001G005082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b598301b6029b81e : q11EdgeS001G005082P05AtanH2 = N3.frac (135782496732343401152829292725931185772109616531367986475382923560408226157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G005082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P05AtanH2_exact : hsum (-q11EdgeS001G005082P05AtanDown ^ 2) 2 4 = q11EdgeS001G005082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G005082P05AtanDown = N3.frac (57448522023) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57448522023 : Int) * (57448522023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3300332682627116012529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanDown) = N3.frac (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P05AtanDown ^ 2) = (q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanDown) := pow_two q11EdgeS001G005082P05AtanDown
  have hBridge8 : (q11EdgeS001G005082P05AtanDown ^ 2) = N3.frac (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P05AtanDown ^ 2)) = N3.frac (-3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P05AtanH2 = N3.frac (135782496732343401152829292725931185772109616531367986475382923560408226157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b598301b6029b81e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P05AtanH3 = N3.frac (16042458809423129003573829671041751138095469993511) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_65f7ad2f14f79e2e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3300332682627116012529 : Int) * (16042458809423129003573829671041751138095469993511 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-52945451118438445016922966254707989321328705610934659996150787824699319 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P05AtanDown ^ 2)) * q11EdgeS001G005082P05AtanH3) = N3.frac (-52945451118438445016922966254707989321328705610934659996150787824699319) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-52945451118438445016922966254707989321328705610934659996150787824699319 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135782496732343401152829292725931185772109616531367986475382923560408226157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082P05AtanDown ^ 2)) * q11EdgeS001G005082P05AtanH3)) = N3.frac (135782496732343401152829292725931185772109616531367986475382923560408226157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135782496732343401152829292725931185772109616531367986475382923560408226157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135782496732343401152829292725931185772109616531367986475382923560408226157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082P05AtanDown ^ 2)) * q11EdgeS001G005082P05AtanH3)) = q11EdgeS001G005082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P05AtanDown ^ 2) 2 3 q11EdgeS001G005082P05AtanH3 q11EdgeS001G005082P05AtanH2 q11EdgeS001G005082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b817b2cffa34ae75 : q11EdgeS001G005082P05AtanH1 = N3.frac (821010626594466994188502142402875892934838380982556870335352958003097207995279083826289319838018601) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G005082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P05AtanH1_exact : hsum (-q11EdgeS001G005082P05AtanDown ^ 2) 1 5 = q11EdgeS001G005082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G005082P05AtanDown = N3.frac (57448522023) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57448522023 : Int) * (57448522023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3300332682627116012529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanDown) = N3.frac (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P05AtanDown ^ 2) = (q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanDown) := pow_two q11EdgeS001G005082P05AtanDown
  have hBridge8 : (q11EdgeS001G005082P05AtanDown ^ 2) = N3.frac (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P05AtanDown ^ 2)) = N3.frac (-3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P05AtanH1 = N3.frac (821010626594466994188502142402875892934838380982556870335352958003097207995279083826289319838018601) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b817b2cffa34ae75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P05AtanH2 = N3.frac (135782496732343401152829292725931185772109616531367986475382923560408226157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b598301b6029b81e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3300332682627116012529 : Int) * (135782496732343401152829292725931185772109616531367986475382923560408226157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-448127411694462511193738157467223729067620041584815364752687002819128810089175977517027877521053 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P05AtanDown ^ 2)) * q11EdgeS001G005082P05AtanH2) = N3.frac (-448127411694462511193738157467223729067620041584815364752687002819128810089175977517027877521053) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-448127411694462511193738157467223729067620041584815364752687002819128810089175977517027877521053 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821010626594466994188502142402875892934838380982556870335352958003097207995279083826289319838018601 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082P05AtanDown ^ 2)) * q11EdgeS001G005082P05AtanH2)) = N3.frac (821010626594466994188502142402875892934838380982556870335352958003097207995279083826289319838018601) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821010626594466994188502142402875892934838380982556870335352958003097207995279083826289319838018601 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821010626594466994188502142402875892934838380982556870335352958003097207995279083826289319838018601 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082P05AtanDown ^ 2)) * q11EdgeS001G005082P05AtanH2)) = q11EdgeS001G005082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P05AtanDown ^ 2) 1 4 q11EdgeS001G005082P05AtanH2 q11EdgeS001G005082P05AtanH1 q11EdgeS001G005082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b9a77d70349b9d89 : q11EdgeS001G005082P05AtanH0 = N3.frac (993263000328881844786967389356716630616948181817323033813203769309172442674213033671889163476201524226368275995096034599117) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G005082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P05AtanH0_exact : hsum (-q11EdgeS001G005082P05AtanDown ^ 2) 0 6 = q11EdgeS001G005082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G005082P05AtanDown = N3.frac (57448522023) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57448522023 : Int) * (57448522023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3300332682627116012529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanDown) = N3.frac (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P05AtanDown ^ 2) = (q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanDown) := pow_two q11EdgeS001G005082P05AtanDown
  have hBridge8 : (q11EdgeS001G005082P05AtanDown ^ 2) = N3.frac (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P05AtanDown ^ 2)) = N3.frac (-3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P05AtanH0 = N3.frac (993263000328881844786967389356716630616948181817323033813203769309172442674213033671889163476201524226368275995096034599117) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b9a77d70349b9d89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P05AtanH1 = N3.frac (821010626594466994188502142402875892934838380982556870335352958003097207995279083826289319838018601) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b817b2cffa34ae75
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3300332682627116012529 : Int) * (821010626594466994188502142402875892934838380982556870335352958003097207995279083826289319838018601 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-903202734577962230561491864442940999988548421928018626600082958976891802270826260524297536651540876454445214411750350643 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P05AtanDown ^ 2)) * q11EdgeS001G005082P05AtanH1) = N3.frac (-903202734577962230561491864442940999988548421928018626600082958976891802270826260524297536651540876454445214411750350643) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-903202734577962230561491864442940999988548421928018626600082958976891802270826260524297536651540876454445214411750350643 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993263000328881844786967389356716630616948181817323033813203769309172442674213033671889163476201524226368275995096034599117 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082P05AtanDown ^ 2)) * q11EdgeS001G005082P05AtanH1)) = N3.frac (993263000328881844786967389356716630616948181817323033813203769309172442674213033671889163476201524226368275995096034599117) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993263000328881844786967389356716630616948181817323033813203769309172442674213033671889163476201524226368275995096034599117 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993263000328881844786967389356716630616948181817323033813203769309172442674213033671889163476201524226368275995096034599117 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082P05AtanDown ^ 2)) * q11EdgeS001G005082P05AtanH1)) = q11EdgeS001G005082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P05AtanDown ^ 2) 0 5 q11EdgeS001G005082P05AtanH1 q11EdgeS001G005082P05AtanH0 q11EdgeS001G005082P05AtanH1_exact hBridge33
theorem q11EdgeS001G005082P05AtanP0_exact : (q11EdgeS001G005082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G005082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G005082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3136ab572fa68895 : q11EdgeS001G005082P05AtanP1 = N3.frac (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G005082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P05AtanP1_exact : (q11EdgeS001G005082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G005082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G005082P05AtanP1 = N3.frac (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3136ab572fa68895
  have hBridge2 : q11EdgeS001G005082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082P05AtanDown = N3.frac (57448522023) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57448522023 : Int) * (57448522023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3300332682627116012529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanDown) = N3.frac (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P05AtanDown ^ 2) = (q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanDown) := pow_two q11EdgeS001G005082P05AtanDown
  have hBridge10 : (q11EdgeS001G005082P05AtanDown ^ 2) = N3.frac (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3300332682627116012529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3300332682627116012529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P05AtanP0 * (q11EdgeS001G005082P05AtanDown ^ 2)) = N3.frac (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3300332682627116012529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3300332682627116012529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P05AtanP0 * (q11EdgeS001G005082P05AtanDown ^ 2)) = q11EdgeS001G005082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P05AtanDown ^ 2) 0 q11EdgeS001G005082P05AtanP0 q11EdgeS001G005082P05AtanP1 q11EdgeS001G005082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ed18f19800e9e5fc : q11EdgeS001G005082P05AtanP2 = N3.frac (10892195816016696067503234838726272884975841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G005082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P05AtanP2_exact : (q11EdgeS001G005082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G005082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G005082P05AtanP2 = N3.frac (10892195816016696067503234838726272884975841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ed18f19800e9e5fc
  have hBridge2 : q11EdgeS001G005082P05AtanP1 = N3.frac (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3136ab572fa68895
  have hBridge3 : q11EdgeS001G005082P05AtanDown = N3.frac (57448522023) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57448522023 : Int) * (57448522023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3300332682627116012529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanDown) = N3.frac (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P05AtanDown ^ 2) = (q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanDown) := pow_two q11EdgeS001G005082P05AtanDown
  have hBridge10 : (q11EdgeS001G005082P05AtanDown ^ 2) = N3.frac (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3300332682627116012529 : Int) * (3300332682627116012529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (10892195816016696067503234838726272884975841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P05AtanP1 * (q11EdgeS001G005082P05AtanDown ^ 2)) = N3.frac (10892195816016696067503234838726272884975841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10892195816016696067503234838726272884975841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (10892195816016696067503234838726272884975841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P05AtanP1 * (q11EdgeS001G005082P05AtanDown ^ 2)) = q11EdgeS001G005082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P05AtanDown ^ 2) 1 q11EdgeS001G005082P05AtanP1 q11EdgeS001G005082P05AtanP2 q11EdgeS001G005082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_09e9088da4c3121a : q11EdgeS001G005082P05AtanP3 = N3.frac (35947869837174231497067251828910861303206889473671544480418311889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G005082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P05AtanP3_exact : (q11EdgeS001G005082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G005082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G005082P05AtanP3 = N3.frac (35947869837174231497067251828910861303206889473671544480418311889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_09e9088da4c3121a
  have hBridge2 : q11EdgeS001G005082P05AtanP2 = N3.frac (10892195816016696067503234838726272884975841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ed18f19800e9e5fc
  have hBridge3 : q11EdgeS001G005082P05AtanDown = N3.frac (57448522023) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57448522023 : Int) * (57448522023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3300332682627116012529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanDown) = N3.frac (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P05AtanDown ^ 2) = (q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanDown) := pow_two q11EdgeS001G005082P05AtanDown
  have hBridge10 : (q11EdgeS001G005082P05AtanDown ^ 2) = N3.frac (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10892195816016696067503234838726272884975841 : Int) * (3300332682627116012529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (35947869837174231497067251828910861303206889473671544480418311889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P05AtanP2 * (q11EdgeS001G005082P05AtanDown ^ 2)) = N3.frac (35947869837174231497067251828910861303206889473671544480418311889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35947869837174231497067251828910861303206889473671544480418311889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (35947869837174231497067251828910861303206889473671544480418311889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P05AtanP2 * (q11EdgeS001G005082P05AtanDown ^ 2)) = q11EdgeS001G005082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P05AtanDown ^ 2) 2 q11EdgeS001G005082P05AtanP2 q11EdgeS001G005082P05AtanP3 q11EdgeS001G005082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_eda3b0d81d5da795 : q11EdgeS001G005082P05AtanP4 = N3.frac (118639929694451619529205054912349561148437670598966049749191386262548647171743153657281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G005082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P05AtanP4_exact : (q11EdgeS001G005082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G005082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G005082P05AtanP4 = N3.frac (118639929694451619529205054912349561148437670598966049749191386262548647171743153657281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_eda3b0d81d5da795
  have hBridge2 : q11EdgeS001G005082P05AtanP3 = N3.frac (35947869837174231497067251828910861303206889473671544480418311889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_09e9088da4c3121a
  have hBridge3 : q11EdgeS001G005082P05AtanDown = N3.frac (57448522023) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57448522023 : Int) * (57448522023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3300332682627116012529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanDown) = N3.frac (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P05AtanDown ^ 2) = (q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanDown) := pow_two q11EdgeS001G005082P05AtanDown
  have hBridge10 : (q11EdgeS001G005082P05AtanDown ^ 2) = N3.frac (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35947869837174231497067251828910861303206889473671544480418311889 : Int) * (3300332682627116012529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (118639929694451619529205054912349561148437670598966049749191386262548647171743153657281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P05AtanP3 * (q11EdgeS001G005082P05AtanDown ^ 2)) = N3.frac (118639929694451619529205054912349561148437670598966049749191386262548647171743153657281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (118639929694451619529205054912349561148437670598966049749191386262548647171743153657281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (118639929694451619529205054912349561148437670598966049749191386262548647171743153657281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P05AtanP3 * (q11EdgeS001G005082P05AtanDown ^ 2)) = q11EdgeS001G005082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P05AtanDown ^ 2) 3 q11EdgeS001G005082P05AtanP3 q11EdgeS001G005082P05AtanP4 q11EdgeS001G005082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_37fcf5d21efd1547 : q11EdgeS001G005082P05AtanP5 = N3.frac (391551237435181953636770297181293200364369437903709459259811003344134675570834132828099191521351403768073649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G005082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P05AtanP5_exact : (q11EdgeS001G005082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G005082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G005082P05AtanP5 = N3.frac (391551237435181953636770297181293200364369437903709459259811003344134675570834132828099191521351403768073649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_37fcf5d21efd1547
  have hBridge2 : q11EdgeS001G005082P05AtanP4 = N3.frac (118639929694451619529205054912349561148437670598966049749191386262548647171743153657281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_eda3b0d81d5da795
  have hBridge3 : q11EdgeS001G005082P05AtanDown = N3.frac (57448522023) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57448522023 : Int) * (57448522023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3300332682627116012529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanDown) = N3.frac (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P05AtanDown ^ 2) = (q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanDown) := pow_two q11EdgeS001G005082P05AtanDown
  have hBridge10 : (q11EdgeS001G005082P05AtanDown ^ 2) = N3.frac (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (118639929694451619529205054912349561148437670598966049749191386262548647171743153657281 : Int) * (3300332682627116012529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (391551237435181953636770297181293200364369437903709459259811003344134675570834132828099191521351403768073649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P05AtanP4 * (q11EdgeS001G005082P05AtanDown ^ 2)) = N3.frac (391551237435181953636770297181293200364369437903709459259811003344134675570834132828099191521351403768073649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (391551237435181953636770297181293200364369437903709459259811003344134675570834132828099191521351403768073649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (391551237435181953636770297181293200364369437903709459259811003344134675570834132828099191521351403768073649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P05AtanP4 * (q11EdgeS001G005082P05AtanDown ^ 2)) = q11EdgeS001G005082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P05AtanDown ^ 2) 4 q11EdgeS001G005082P05AtanP4 q11EdgeS001G005082P05AtanP5 q11EdgeS001G005082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1a4ca998231d1f0f : q11EdgeS001G005082P05AtanP6 = N3.frac (1292249345830420908925188788576545966989141684259706309213309132228610415035223316677647417985300441455709989474127630276478748321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G005082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P05AtanP6_exact : (q11EdgeS001G005082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G005082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G005082P05AtanP6 = N3.frac (1292249345830420908925188788576545966989141684259706309213309132228610415035223316677647417985300441455709989474127630276478748321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1a4ca998231d1f0f
  have hBridge2 : q11EdgeS001G005082P05AtanP5 = N3.frac (391551237435181953636770297181293200364369437903709459259811003344134675570834132828099191521351403768073649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_37fcf5d21efd1547
  have hBridge3 : q11EdgeS001G005082P05AtanDown = N3.frac (57448522023) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57448522023 : Int) * (57448522023 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3300332682627116012529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanDown) = N3.frac (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P05AtanDown ^ 2) = (q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanDown) := pow_two q11EdgeS001G005082P05AtanDown
  have hBridge10 : (q11EdgeS001G005082P05AtanDown ^ 2) = N3.frac (3300332682627116012529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (391551237435181953636770297181293200364369437903709459259811003344134675570834132828099191521351403768073649 : Int) * (3300332682627116012529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1292249345830420908925188788576545966989141684259706309213309132228610415035223316677647417985300441455709989474127630276478748321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P05AtanP5 * (q11EdgeS001G005082P05AtanDown ^ 2)) = N3.frac (1292249345830420908925188788576545966989141684259706309213309132228610415035223316677647417985300441455709989474127630276478748321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1292249345830420908925188788576545966989141684259706309213309132228610415035223316677647417985300441455709989474127630276478748321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1292249345830420908925188788576545966989141684259706309213309132228610415035223316677647417985300441455709989474127630276478748321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P05AtanP5 * (q11EdgeS001G005082P05AtanDown ^ 2)) = q11EdgeS001G005082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P05AtanDown ^ 2) 5 q11EdgeS001G005082P05AtanP5 q11EdgeS001G005082P05AtanP6 q11EdgeS001G005082P05AtanP5_exact hBridge19
def q11EdgeS001G005082P05AtanSeries : QI := ⟨((896780432568187783644818107888168702574874497799670951328995086034275810909788323419981438127423217619895147564994504542239313659142780644706012060942303490553 : Rat) / (5005 * 2 ^ 520)), ((896780432583812192302267201428868280216246037738684375535636795191334665884398174380379629161537061902504705528015838287284636048984402384320882822941221326343 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G005082P05AtanShifted : QI := ⟨((896780432568187783644818107888168702574874497799670951328995086034275810909788323419981438127423217619895147564994504542239313659142780644706012060942303490553 : Rat) / (5005 * 2 ^ 520)), ((896780432583812192302267201428868280216246037738684375535636795191334665884398174380379629161537061902504705528015838287284636048984402384320882822941221326343 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G005082P05AtanPositive : QI := ⟨((497592447978904788881329326007559174435480234534722813169302752289260546488664825506070029448826550881284913052925757341718553699616709381266921366916254774231171993532281173 : Rat) / (95462799072265625 * 2 ^ 520)), ((497592447979202800827880551178897901083812497979385276487893403197732645104495400972101243211422242860403128336640009505876397146083680320441656619999395573591348700399357611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G005082P05AtanValue : QI := ⟨((1669712496295 : Rat) / 1099511627776), ((1669712496297 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f90f4d515af34af6 : q11EdgeS001G005082P05AtanSeries.lo = N3.frac (896780432568187783644818107888168702574874497799670951328995086034275810909788323419981438127423217619895147564994504542239313659142780644706012060942303490553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_914bfeb0c9d415d6 : q11EdgeS001G005082P05AtanSeries.hi = N3.frac (896780432583812192302267201428868280216246037738684375535636795191334665884398174380379629161537061902504705528015838287284636048984402384320882822941221326343) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P05AtanSeries_exact : atser q11EdgeS001G005082P05AtanRatio = q11EdgeS001G005082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G005082P05AtanRatio q11EdgeS001G005082P05AtanDown q11EdgeS001G005082P05AtanUp q11EdgeS001G005082P05AtanH0 q11EdgeS001G005082P05AtanP6 q11EdgeS001G005082P05AtanSeries
    q11EdgeS001G005082P05AtanDown_exact q11EdgeS001G005082P05AtanUp_exact q11EdgeS001G005082P05AtanH0_exact q11EdgeS001G005082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P05AtanDown = N3.frac (57448522023) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G005082P05AtanUp = N3.frac (7181065253) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G005082P05AtanH0 = N3.frac (993263000328881844786967389356716630616948181817323033813203769309172442674213033671889163476201524226368275995096034599117) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b9a77d70349b9d89
  have hBridge7 : q11EdgeS001G005082P05AtanP6 = N3.frac (1292249345830420908925188788576545966989141684259706309213309132228610415035223316677647417985300441455709989474127630276478748321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1a4ca998231d1f0f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (57448522023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57448522023 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G005082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (57448522023 : Int) * (993263000328881844786967389356716630616948181817323033813203769309172442674213033671889163476201524226368275995096034599117 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (57061491349024824903208963810842151156968103700182290470923010409344604568874232479093165163977610500904685940812816783667342950853691 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanH0) = N3.frac (57061491349024824903208963810842151156968103700182290470923010409344604568874232479093165163977610500904685940812816783667342950853691) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (57448522023 : Int) * (1292249345830420908925188788576545966989141684259706309213309132228610415035223316677647417985300441455709989474127630276478748321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (74237815003146278809748385379972391805847537050061050356352837487542344498838197028878930883957618701239977509405519356651090951810442773383 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanP6) = N3.frac (74237815003146278809748385379972391805847537050061050356352837487542344498838197028878930883957618701239977509405519356651090951810442773383) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (74237815003146278809748385379972391805847537050061050356352837487542344498838197028878930883957618701239977509405519356651090951810442773383 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (74237815003146278809748385379972391805847537050061050356352837487542344498838197028878930883957618701239977509405519356651090951810442773383 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanP6) / (13 : Rat)) = N3.frac (74237815003146278809748385379972391805847537050061050356352837487542344498838197028878930883957618701239977509405519356651090951810442773383) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((57061491349024824903208963810842151156968103700182290470923010409344604568874232479093165163977610500904685940812816783667342950853691 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (74237815003146278809748385379972391805847537050061050356352837487542344498838197028878930883957618701239977509405519356651090951810442773383 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (896780432568187783644818107888168702574874497799670951328995086034275810909788323419981438127423217619895147564994504542239313659142780644706012060942303490553 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanH0) - ((q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanP6) / (13 : Rat))) = N3.frac (896780432568187783644818107888168702574874497799670951328995086034275810909788323419981438127423217619895147564994504542239313659142780644706012060942303490553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((57061491349024824903208963810842151156968103700182290470923010409344604568874232479093165163977610500904685940812816783667342950853691 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (74237815003146278809748385379972391805847537050061050356352837487542344498838197028878930883957618701239977509405519356651090951810442773383 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (896780432568187840807935660310803386081131240378412641831598614581284585301473188827586702232834929856671928212360904497021995901392685266046044954983238995463 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanH0) + ((q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanP6) / (13 : Rat))) = N3.frac (896780432568187840807935660310803386081131240378412641831598614581284585301473188827586702232834929856671928212360904497021995901392685266046044954983238995463) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7181065253 : Int) * 1099511627776 - (57448522023 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G005082P05AtanUp - q11EdgeS001G005082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((896780432568187840807935660310803386081131240378412641831598614581284585301473188827586702232834929856671928212360904497021995901392685266046044954983238995463 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (896780432583812192302267201428868280216246037738684375535636795191334665884398174380379629161537061902504705528015838287284636048984402384320882822941221326343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanH0) + ((q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G005082P05AtanUp - q11EdgeS001G005082P05AtanDown)) = N3.frac (896780432583812192302267201428868280216246037738684375535636795191334665884398174380379629161537061902504705528015838287284636048984402384320882822941221326343) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G005082P05AtanSeries.lo = N3.frac (896780432568187783644818107888168702574874497799670951328995086034275810909788323419981438127423217619895147564994504542239313659142780644706012060942303490553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f90f4d515af34af6
  have hBridge52 : q11EdgeS001G005082P05AtanSeries.hi = N3.frac (896780432583812192302267201428868280216246037738684375535636795191334665884398174380379629161537061902504705528015838287284636048984402384320882822941221326343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_914bfeb0c9d415d6
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (896780432568187783644818107888168702574874497799670951328995086034275810909788323419981438127423217619895147564994504542239313659142780644706012060942303490553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (896780432568187783644818107888168702574874497799670951328995086034275810909788323419981438127423217619895147564994504542239313659142780644706012060942303490553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanH0) - ((q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanP6) / (13 : Rat))) = q11EdgeS001G005082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (896780432583812192302267201428868280216246037738684375535636795191334665884398174380379629161537061902504705528015838287284636048984402384320882822941221326343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (896780432583812192302267201428868280216246037738684375535636795191334665884398174380379629161537061902504705528015838287284636048984402384320882822941221326343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanH0) + ((q11EdgeS001G005082P05AtanDown * q11EdgeS001G005082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G005082P05AtanUp - q11EdgeS001G005082P05AtanDown)) = q11EdgeS001G005082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9e37bb2679b302e0 : q11EdgeS001G005082P05AtanShifted.lo = N3.frac (896780432568187783644818107888168702574874497799670951328995086034275810909788323419981438127423217619895147564994504542239313659142780644706012060942303490553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_70c612a8463a1f58 : q11EdgeS001G005082P05AtanShifted.hi = N3.frac (896780432583812192302267201428868280216246037738684375535636795191334665884398174380379629161537061902504705528015838287284636048984402384320882822941221326343) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P05AtanShifted_exact : atanS q11EdgeS001G005082P05AtanReduced = q11EdgeS001G005082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G005082P05AtanReduced q11EdgeS001G005082P05AtanRatio q11EdgeS001G005082P05AtanIndex q11EdgeS001G005082P05AtanSeries q11EdgeS001G005082P05AtanShifted
    q11EdgeS001G005082P05AtanIndex_exact q11EdgeS001G005082P05AtanRatio_exact q11EdgeS001G005082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P05AtanSeries.lo = N3.frac (896780432568187783644818107888168702574874497799670951328995086034275810909788323419981438127423217619895147564994504542239313659142780644706012060942303490553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f90f4d515af34af6
  have hBridge5 : q11EdgeS001G005082P05AtanSeries.hi = N3.frac (896780432583812192302267201428868280216246037738684375535636795191334665884398174380379629161537061902504705528015838287284636048984402384320882822941221326343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_914bfeb0c9d415d6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (896780432568187783644818107888168702574874497799670951328995086034275810909788323419981438127423217619895147564994504542239313659142780644706012060942303490553 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (896780432568187783644818107888168702574874497799670951328995086034275810909788323419981438127423217619895147564994504542239313659142780644706012060942303490553 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G005082P05AtanSeries.lo) = N3.frac (896780432568187783644818107888168702574874497799670951328995086034275810909788323419981438127423217619895147564994504542239313659142780644706012060942303490553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (896780432583812192302267201428868280216246037738684375535636795191334665884398174380379629161537061902504705528015838287284636048984402384320882822941221326343 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (896780432583812192302267201428868280216246037738684375535636795191334665884398174380379629161537061902504705528015838287284636048984402384320882822941221326343 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G005082P05AtanSeries.hi) = N3.frac (896780432583812192302267201428868280216246037738684375535636795191334665884398174380379629161537061902504705528015838287284636048984402384320882822941221326343) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G005082P05AtanShifted.lo = N3.frac (896780432568187783644818107888168702574874497799670951328995086034275810909788323419981438127423217619895147564994504542239313659142780644706012060942303490553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e37bb2679b302e0
  have hBridge17 : q11EdgeS001G005082P05AtanShifted.hi = N3.frac (896780432583812192302267201428868280216246037738684375535636795191334665884398174380379629161537061902504705528015838287284636048984402384320882822941221326343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70c612a8463a1f58
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (896780432568187783644818107888168702574874497799670951328995086034275810909788323419981438127423217619895147564994504542239313659142780644706012060942303490553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (896780432568187783644818107888168702574874497799670951328995086034275810909788323419981438127423217619895147564994504542239313659142780644706012060942303490553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G005082P05AtanSeries.lo) = q11EdgeS001G005082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (896780432583812192302267201428868280216246037738684375535636795191334665884398174380379629161537061902504705528015838287284636048984402384320882822941221326343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (896780432583812192302267201428868280216246037738684375535636795191334665884398174380379629161537061902504705528015838287284636048984402384320882822941221326343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G005082P05AtanSeries.hi) = q11EdgeS001G005082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G005082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_aa6a17bc8d6c80da : q11EdgeS001G005082P05AtanPositive.lo = N3.frac (497592447978904788881329326007559174435480234534722813169302752289260546488664825506070029448826550881284913052925757341718553699616709381266921366916254774231171993532281173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_caddea1ecb5a2266 : q11EdgeS001G005082P05AtanPositive.hi = N3.frac (497592447979202800827880551178897901083812497979385276487893403197732645104495400972101243211422242860403128336640009505876397146083680320441656619999395573591348700399357611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P05AtanPositive_exact : atanP q11EdgeS001G005082P05AtanMagnitude = q11EdgeS001G005082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G005082P05AtanMagnitude q11EdgeS001G005082P05AtanReduced q11EdgeS001G005082P05AtanShifted q11EdgeS001G005082P05AtanPositive
    q11EdgeS001G005082P05AtanReduced_exact q11EdgeS001G005082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P05AtanMagnitude = N3.frac (3825376050818721894853) (199872556825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (199872556825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199872556824999999999 rfl
  have hInt7 : (1 : Int) * 199872556825000000000 < (3825376050818721894853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3625503493993721894852 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G005082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G005082P05AtanShifted.lo = N3.frac (896780432568187783644818107888168702574874497799670951328995086034275810909788323419981438127423217619895147564994504542239313659142780644706012060942303490553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e37bb2679b302e0
  have hBridge24 : q11EdgeS001G005082P05AtanShifted.hi = N3.frac (896780432583812192302267201428868280216246037738684375535636795191334665884398174380379629161537061902504705528015838287284636048984402384320882822941221326343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70c612a8463a1f58
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (896780432583812192302267201428868280216246037738684375535636795191334665884398174380379629161537061902504705528015838287284636048984402384320882822941221326343 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (497592447978904788881329326007559174435480234534722813169302752289260546488664825506070029448826550881284913052925757341718553699616709381266921366916254774231171993532281173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082P05AtanShifted.hi) = N3.frac (497592447978904788881329326007559174435480234534722813169302752289260546488664825506070029448826550881284913052925757341718553699616709381266921366916254774231171993532281173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (896780432568187783644818107888168702574874497799670951328995086034275810909788323419981438127423217619895147564994504542239313659142780644706012060942303490553 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (497592447979202800827880551178897901083812497979385276487893403197732645104495400972101243211422242860403128336640009505876397146083680320441656619999395573591348700399357611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082P05AtanShifted.lo) = N3.frac (497592447979202800827880551178897901083812497979385276487893403197732645104495400972101243211422242860403128336640009505876397146083680320441656619999395573591348700399357611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G005082P05AtanPositive.lo = N3.frac (497592447978904788881329326007559174435480234534722813169302752289260546488664825506070029448826550881284913052925757341718553699616709381266921366916254774231171993532281173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa6a17bc8d6c80da
  have hBridge46 : q11EdgeS001G005082P05AtanPositive.hi = N3.frac (497592447979202800827880551178897901083812497979385276487893403197732645104495400972101243211422242860403128336640009505876397146083680320441656619999395573591348700399357611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_caddea1ecb5a2266
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (497592447978904788881329326007559174435480234534722813169302752289260546488664825506070029448826550881284913052925757341718553699616709381266921366916254774231171993532281173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (497592447978904788881329326007559174435480234534722813169302752289260546488664825506070029448826550881284913052925757341718553699616709381266921366916254774231171993532281173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082P05AtanShifted.hi) = q11EdgeS001G005082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (497592447979202800827880551178897901083812497979385276487893403197732645104495400972101243211422242860403128336640009505876397146083680320441656619999395573591348700399357611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (497592447979202800827880551178897901083812497979385276487893403197732645104495400972101243211422242860403128336640009505876397146083680320441656619999395573591348700399357611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082P05AtanShifted.lo) = q11EdgeS001G005082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G005082P05AtanValue_exact : atanI q11EdgeS001G005082P05AtanArgument = q11EdgeS001G005082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G005082P05AtanArgument q11EdgeS001G005082P05AtanMagnitude q11EdgeS001G005082P05AtanPositive q11EdgeS001G005082P05AtanValue
    q11EdgeS001G005082P05AtanMagnitude_exact q11EdgeS001G005082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P05AtanArgument = N3.frac (3825376050818721894853) (199872556825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (199872556825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199872556824999999999 rfl
  have hInt7 : (0 : Int) * 199872556825000000000 ≤ (3825376050818721894853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3825376050818721894853 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G005082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082P05AtanPositive.lo = N3.frac (497592447978904788881329326007559174435480234534722813169302752289260546488664825506070029448826550881284913052925757341718553699616709381266921366916254774231171993532281173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa6a17bc8d6c80da
  have hBridge10 : q11EdgeS001G005082P05AtanPositive.hi = N3.frac (497592447979202800827880551178897901083812497979385276487893403197732645104495400972101243211422242860403128336640009505876397146083680320441656619999395573591348700399357611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_caddea1ecb5a2266
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1669712496295 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (497592447978904788881329326007559174435480234534722813169302752289260546488664825506070029448826550881284913052925757341718553699616709381266921366916254774231171993532281173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 116860286724876769431338412000163720111024425013432793517983471537422276228650940088461704343831554489950708796552352865740021595874684496908894184119105528901416527748661248 rfl
  have hInt13 : (497592447978904788881329326007559174435480234534722813169302752289260546488664825506070029448826550881284913052925757341718553699616709381266921366916254774231171993532281173 : Int) * 1099511627776 < ((1669712496295 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 210806113125527031756981876652278955025861443795477991909293994409000716791456982855353631897991451640853048284616410242282625784368443347729291427577432071098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G005082P05AtanPositive.lo) = N3.frac (1669712496295) 1099511627776 := root129_rdn_cert (1669712496295 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1669712496297 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (497592447979202800827880551178897901083812497979385276487893403197732645104495400972101243211422242860403128336640009505876397146083680320441656619999395573591348700399357611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 116861487323704865748765961522636740713424498514019470680236343761671796095332655681249279027384436087806011979104801780390507767732200863566171539528278207319828135344603135 rfl
  have hInt17 : (497592447979202800827880551178897901083812497979385276487893403197732645104495400972101243211422242860403128336640009505876397146083680320441656619999395573591348700399357611 : Int) * 1099511627776 ≤ (1669712496297 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 210804912526698935439554327129805934423461370294891314747041122184751196924775267262566057214438570042997745102063961327632139612510926981072014072168259392680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G005082P05AtanPositive.hi) = N3.frac (1669712496297) 1099511627776 := root129_rup_cert (1669712496297 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G005082P05AtanValue.lo = N3.frac (1669712496295) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G005082P05AtanValue.hi = N3.frac (1669712496297) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1669712496295 : Int) * 1099511627776 = (1669712496295 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G005082P05AtanPositive.lo) = q11EdgeS001G005082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1669712496297 : Int) * 1099511627776 = (1669712496297 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G005082P05AtanPositive.hi) = q11EdgeS001G005082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G005082P05 : EV := ⟨⟨((-208006162215 : Rat) / 274877906944), ((-416012324429 : Rat) / 549755813888)⟩, ⟨((935708690561 : Rat) / 2199023255552), ((935708690563 : Rat) / 2199023255552)⟩, ⟨((1669712496295 : Rat) / 1099511627776), ((1669712496297 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G005082P05AtU_exact : edge q11EdgeS001G005082P05U q11EdgeS001G005082Y = q11EdgeS001G005082P05 := by
  refine q11Edge082_exact q11EdgeS001G005082P05U q11EdgeS001G005082Y q11EdgeS001G005082P05LogArgument q11EdgeS001G005082P05AtanArgument q11EdgeS001G005082P05LogValue q11EdgeS001G005082P05AtanValue q11EdgeS001G005082P05
    q11EdgeS001G005082P05LogArgument_exact q11EdgeS001G005082P05AtanArgument_exact q11EdgeS001G005082P05LogValue_exact q11EdgeS001G005082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P05U = N3.frac (3825376050818721894853) (2503047160730860422500) := rfl
  have hBridge5 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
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
  have hInt17 : 0 < (2503047160730860422500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2503047160730860422499 rfl
  have hInt18 : (0 : Int) * 2503047160730860422500 ≤ (3825376050818721894853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3825376050818721894853 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G005082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001218864292344169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001218864292344168 rfl
  have hInt22 : (0 : Int) * 1001218864292344169 ≤ (79949022730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79949022730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G005082P05LogValue.lo = N3.frac (935708690561) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G005082P05LogValue.hi = N3.frac (935708690563) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (935708690561 : Int) * (2199023255552 : Int) = (935708690561 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P05LogValue.lo) = N3.frac (935708690561) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (935708690563 : Int) * (2199023255552 : Int) = (935708690563 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P05LogValue.hi) = N3.frac (935708690563) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G005082P05AtanValue.lo = N3.frac (1669712496295) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G005082P05AtanValue.hi = N3.frac (1669712496297) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((935708690561 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1263314564991 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1263314564991) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2503047160730860422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5504258916190566897960060190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3825376050818721894853 : Int) * (-1263314564991 : Int) * (5504258916190566897960060190720000 : Int) = (-4832653281567043159994824936891323 : Int) * 2503047160730860422500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4832653281567043159994824936891323) (5504258916190566897960060190720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79949022730000000 : Int) * (1669712496295 : Int) * (8600404556547760778062594048 : Int) = (1042905330616046842073046875 : Int) * 1001218864292344169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G005082Y * q11EdgeS001G005082P05AtanValue.lo) = N3.frac (1042905330616046842073046875) (8600404556547760778062594048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5504258916190566897960060190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5504258916190566897960060190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4832653281567043159994824936891323 : Int) * 8600404556547760778062594048 + (1042905330616046842073046875 : Int) * 5504258916190566897960060190720000) * (5504258916190566897960060190720000 : Int) = (-4165193869972773181068074936891323 : Int) * 5504258916190566897960060190720000 * 8600404556547760778062594048 := rfl
  have hBridge57 : ((q11EdgeS001G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P05AtanValue.lo)) = N3.frac (-4165193869972773181068074936891323) (5504258916190566897960060190720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((935708690563 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1263314564989 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1263314564989) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2503047160730860422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5504258916190566897960060190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3825376050818721894853 : Int) * (-1263314564989 : Int) * (5504258916190566897960060190720000 : Int) = (-4832653281559392407893187493101617 : Int) * 2503047160730860422500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4832653281559392407893187493101617) (5504258916190566897960060190720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79949022730000000 : Int) * (1669712496297 : Int) * (8600404556547760778062594048 : Int) = (1042905330617296045553203125 : Int) * 1001218864292344169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G005082Y * q11EdgeS001G005082P05AtanValue.hi) = N3.frac (1042905330617296045553203125) (8600404556547760778062594048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5504258916190566897960060190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8600404556547760778062594048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5504258916190566897960060190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4832653281559392407893187493101617 : Int) * 8600404556547760778062594048 + (1042905330617296045553203125 : Int) * 5504258916190566897960060190720000) * (5504258916190566897960060190720000 : Int) = (-4165193869964322938739137493101617 : Int) * 5504258916190566897960060190720000 * 8600404556547760778062594048 := rfl
  have hBridge77 : ((q11EdgeS001G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P05AtanValue.hi)) = N3.frac (-4165193869964322938739137493101617) (5504258916190566897960060190720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5504258916190566897960060190720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-832024648860 : Int) * 5504258916190566897960060190720000 ≤ (-4165193869972773181068074936891323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1599863002561870360145605639012352 rfl
  have hInt80 : (-4165193869972773181068074936891323 : Int) * 1099511627776 < ((-832024648860 : Int)+1) * 5504258916190566897960060190720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3904395913628696537814454551707647 rfl
  have hBridge81 : (rdn ((q11EdgeS001G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P05AtanValue.lo))) = N3.frac (-832024648860) 1099511627776 := root129_rdn_cert (-832024648860 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5504258916190566897960060190720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-832024648858 : Int)-1) * 5504258916190566897960060190720000 < (-4165193869964322938739137493101617 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5386743784562969511881691740766207 rfl
  have hInt84 : (-4165193869964322938739137493101617 : Int) * 1099511627776 ≤ (-832024648858 : Int) * 5504258916190566897960060190720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117515131627597386078368449953792 rfl
  have hBridge85 : (rup ((q11EdgeS001G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P05AtanValue.hi))) = N3.frac (-832024648858) 1099511627776 := root129_rup_cert (-832024648858 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G005082P05.g.lo = N3.frac (-208006162215) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-832024648860 : Int) * 274877906944 = (-208006162215 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P05AtanValue.lo))) = q11EdgeS001G005082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G005082P05.g.hi = N3.frac (-416012324429) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-832024648858 : Int) * 549755813888 = (-416012324429 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G005082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P05AtanValue.hi))) = q11EdgeS001G005082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G005082P05.l.lo = N3.frac (935708690561) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (935708690561 : Int) * 2199023255552 = (935708690561 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P05LogValue.lo) = q11EdgeS001G005082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G005082P05.l.hi = N3.frac (935708690563) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (935708690563 : Int) * 2199023255552 = (935708690563 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P05LogValue.hi) = q11EdgeS001G005082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G005082P05.a.lo = N3.frac (1669712496295) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1669712496295 : Int) * 1099511627776 = (1669712496295 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G005082P05AtanValue.lo = q11EdgeS001G005082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G005082P05.a.hi = N3.frac (1669712496297) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1669712496297 : Int) * 1099511627776 = (1669712496297 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G005082P05AtanValue.hi = q11EdgeS001G005082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G005082P05_exact : edge (q11EdgeS001G005082X - pinnedEdge 5) q11EdgeS001G005082Y = q11EdgeS001G005082P05 := by
  rw [q11EdgeS001G005082P05U_exact]
  exact q11EdgeS001G005082P05AtU_exact

end Li2Lean.P0.Q11Data
end
