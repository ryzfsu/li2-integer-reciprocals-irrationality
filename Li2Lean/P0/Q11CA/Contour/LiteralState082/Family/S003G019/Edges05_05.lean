/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G019.Coordinates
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
def q11EdgeS003G019082P05U : Rat := ((945575978440145577653 : Rat) / 636265140031071422500)
def q11EdgeS003G019082P05LogArgument : Rat := ((931036131526127183504605218795493052988409 : Rat) / 404833328418758925974888733296173506250000)
def q11EdgeS003G019082P05AtanArgument : Rat := ((945575978440145577653 : Rat) / 192151504087500000000)
theorem q11EdgeS003G019082P05U_exact : q11EdgeS003G019082X - pinnedEdge 5 = q11EdgeS003G019082P05U := by
  have hBridge1 : q11EdgeS003G019082X = N3.frac (3004615951934666144681) (1272530280062142845000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (636265140031071422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3004615951934666144681 : Int) * 32 - (28 : Int) * 1272530280062142845000) * (636265140031071422500 : Int) = (945575978440145577653 : Int) * 1272530280062142845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G019082X - pinnedEdge 5) = N3.frac (945575978440145577653) (636265140031071422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G019082P05U = N3.frac (945575978440145577653) (636265140031071422500) := rfl
  have hInt9 : (636265140031071422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (636265140031071422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (945575978440145577653 : Int) * 636265140031071422500 = (945575978440145577653 : Int) * 636265140031071422500 := rfl
  have hBridge12 : (q11EdgeS003G019082X - pinnedEdge 5) = q11EdgeS003G019082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G019082P05LogArgument_exact : q11EdgeS003G019082P05U ^ 2 + q11EdgeS003G019082Y ^ 2 = q11EdgeS003G019082P05LogArgument := by
  have hBridge1 : q11EdgeS003G019082P05U = N3.frac (945575978440145577653) (636265140031071422500) := rfl
  have hInt2 : (636265140031071422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (636265140031071422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (404833328418758925974888733296173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945575978440145577653 : Int) * (945575978440145577653 : Int) * (404833328418758925974888733296173506250000 : Int) = (894113931003038654296948968795493052988409 : Int) * 636265140031071422500 * 636265140031071422500 := rfl
  have hBridge6 : (q11EdgeS003G019082P05U * q11EdgeS003G019082P05U) = N3.frac (894113931003038654296948968795493052988409) (404833328418758925974888733296173506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P05U ^ 2) = (q11EdgeS003G019082P05U * q11EdgeS003G019082P05U) := pow_two q11EdgeS003G019082P05U
  have hBridge8 : (q11EdgeS003G019082P05U ^ 2) = N3.frac (894113931003038654296948968795493052988409) (404833328418758925974888733296173506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
  have hInt10 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64773332547001428155982197327387761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (76860601635000000 : Int) * (76860601635000000 : Int) * (64773332547001428155982197327387761 : Int) = (5907552083694164673225000000000000 : Int) * 254506056012428569 * 254506056012428569 := rfl
  have hBridge14 : (q11EdgeS003G019082Y * q11EdgeS003G019082Y) = N3.frac (5907552083694164673225000000000000) (64773332547001428155982197327387761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G019082Y ^ 2) = (q11EdgeS003G019082Y * q11EdgeS003G019082Y) := pow_two q11EdgeS003G019082Y
  have hBridge16 : (q11EdgeS003G019082Y ^ 2) = N3.frac (5907552083694164673225000000000000) (64773332547001428155982197327387761) := hBridge15.trans hBridge14
  have hInt17 : (404833328418758925974888733296173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64773332547001428155982197327387761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (404833328418758925974888733296173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((894113931003038654296948968795493052988409 : Int) * 64773332547001428155982197327387761 + (5907552083694164673225000000000000 : Int) * 404833328418758925974888733296173506250000) * (404833328418758925974888733296173506250000 : Int) = (931036131526127183504605218795493052988409 : Int) * 404833328418758925974888733296173506250000 * 64773332547001428155982197327387761 := rfl
  have hBridge21 : ((q11EdgeS003G019082P05U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = N3.frac (931036131526127183504605218795493052988409) (404833328418758925974888733296173506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G019082P05LogArgument = N3.frac (931036131526127183504605218795493052988409) (404833328418758925974888733296173506250000) := rfl
  have hInt23 : (404833328418758925974888733296173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (404833328418758925974888733296173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (931036131526127183504605218795493052988409 : Int) * 404833328418758925974888733296173506250000 = (931036131526127183504605218795493052988409 : Int) * 404833328418758925974888733296173506250000 := rfl
  have hBridge26 : ((q11EdgeS003G019082P05U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = q11EdgeS003G019082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G019082P05AtanArgument_exact : q11EdgeS003G019082P05U / q11EdgeS003G019082Y = q11EdgeS003G019082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G019082P05U = N3.frac (945575978440145577653) (636265140031071422500) := rfl
  have hBridge2 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
  have hInt3 : (636265140031071422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (192151504087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (76860601635000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (945575978440145577653 : Int) * 254506056012428569 * (192151504087500000000 : Int) = (945575978440145577653 : Int) * 636265140031071422500 * (76860601635000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G019082P05U / q11EdgeS003G019082Y) = N3.frac (945575978440145577653) (192151504087500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G019082P05AtanArgument = N3.frac (945575978440145577653) (192151504087500000000) := rfl
  have hInt10 : (192151504087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (192151504087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (945575978440145577653 : Int) * 192151504087500000000 = (945575978440145577653 : Int) * 192151504087500000000 := rfl
  have hBridge13 : (q11EdgeS003G019082P05U / q11EdgeS003G019082Y) = q11EdgeS003G019082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G019082P05LogK : Int := 1
def q11EdgeS003G019082P05LogDown : Rat := ((316082255533 : Rat) / 274877906944)
def q11EdgeS003G019082P05LogUp : Rat := ((1264329022133 : Rat) / 1099511627776)
def q11EdgeS003G019082P05LogY : Rat := ((41204348589 : Rat) / 590960162477)
theorem q11EdgeS003G019082P05LogK_exact : logRed q11EdgeS003G019082P05LogArgument = q11EdgeS003G019082P05LogK := by
  have hBridge1 : q11EdgeS003G019082P05LogArgument = N3.frac (931036131526127183504605218795493052988409) (404833328418758925974888733296173506250000) := rfl
  have hInt2 : (404833328418758925974888733296173506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-25224715486825441297979033717181261597511 : Int) * 931036131526127183504605218795493052988409 + (58011828268763924378674707242874654993665 : Int) * 404833328418758925974888733296173506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G019082P05LogArgument.num = (931036131526127183504605218795493052988409 : Int) ∧ q11EdgeS003G019082P05LogArgument.den = (404833328418758925974888733296173506250000 : Nat) := N3.canonical hInt2 (-25224715486825441297979033717181261597511) (58011828268763924378674707242874654993665) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 931036131526127183504605218795493052988409 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (931036131526127183504605218795493052988409 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 931036131526127183504605218795493052988409 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 404833328418758925974888733296173506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (404833328418758925974888733296173506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 404833328418758925974888733296173506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (404833328418758925974888733296173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (809666656837517851949777466592347012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (931036131526127183504605218795493052988409 : Int) * 1 * (809666656837517851949777466592347012500000 : Int) = (931036131526127183504605218795493052988409 : Int) * 404833328418758925974888733296173506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G019082P05LogArgument / pow2z (1 : Int)) = N3.frac (931036131526127183504605218795493052988409) (809666656837517851949777466592347012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (809666656837517851949777466592347012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 809666656837517851949777466592347012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (931036131526127183504605218795493052988409 : Int) * 3 ≤ (4 : Int) * 809666656837517851949777466592347012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 445558232771689857285294209982908891034773 rfl
  have hBridge42 : (q11EdgeS003G019082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (809666656837517851949777466592347012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 809666656837517851949777466592347012499999 rfl
  have hInt45 : (2 : Int) * 809666656837517851949777466592347012500000 ≤ (931036131526127183504605218795493052988409 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1173775080903345846614260723201785133965227 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G019082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G019082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G019082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 931036131526127183504605218795493052988409 : Int) - (Nat.log2 404833328418758925974888733296173506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G019082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G019082P05LogDown_exact : rdn (q11EdgeS003G019082P05LogArgument / pow2z q11EdgeS003G019082P05LogK) = q11EdgeS003G019082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G019082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G019082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G019082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P05LogArgument = N3.frac (931036131526127183504605218795493052988409) (404833328418758925974888733296173506250000) := rfl
  have hInt10 : (404833328418758925974888733296173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (809666656837517851949777466592347012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (931036131526127183504605218795493052988409 : Int) * 1 * (809666656837517851949777466592347012500000 : Int) = (931036131526127183504605218795493052988409 : Int) * 404833328418758925974888733296173506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P05LogArgument / pow2z q11EdgeS003G019082P05LogK) = N3.frac (931036131526127183504605218795493052988409) (809666656837517851949777466592347012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (809666656837517851949777466592347012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1264329022132 : Int) * 809666656837517851949777466592347012500000 ≤ (931036131526127183504605218795493052988409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 297573242595446598386800154848820200448384 rfl
  have hInt18 : (931036131526127183504605218795493052988409 : Int) * 1099511627776 < ((1264329022132 : Int)+1) * 809666656837517851949777466592347012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 512093414242071253562977311743526812051615 rfl
  have hBridge19 : (rdn (q11EdgeS003G019082P05LogArgument / pow2z q11EdgeS003G019082P05LogK)) = N3.frac (1264329022132) 1099511627776 := root129_rdn_cert (1264329022132 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G019082P05LogDown = N3.frac (316082255533) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1264329022132 : Int) * 274877906944 = (316082255533 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G019082P05LogArgument / pow2z q11EdgeS003G019082P05LogK)) = q11EdgeS003G019082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G019082P05LogUp_exact : rup (q11EdgeS003G019082P05LogArgument / pow2z q11EdgeS003G019082P05LogK) = q11EdgeS003G019082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G019082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G019082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G019082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P05LogArgument = N3.frac (931036131526127183504605218795493052988409) (404833328418758925974888733296173506250000) := rfl
  have hInt10 : (404833328418758925974888733296173506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (809666656837517851949777466592347012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (931036131526127183504605218795493052988409 : Int) * 1 * (809666656837517851949777466592347012500000 : Int) = (931036131526127183504605218795493052988409 : Int) * 404833328418758925974888733296173506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P05LogArgument / pow2z q11EdgeS003G019082P05LogK) = N3.frac (931036131526127183504605218795493052988409) (809666656837517851949777466592347012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (809666656837517851949777466592347012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1264329022133 : Int)-1) * 809666656837517851949777466592347012500000 < (931036131526127183504605218795493052988409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 297573242595446598386800154848820200448383 rfl
  have hInt18 : (931036131526127183504605218795493052988409 : Int) * 1099511627776 ≤ (1264329022133 : Int) * 809666656837517851949777466592347012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 512093414242071253562977311743526812051616 rfl
  have hBridge19 : (rup (q11EdgeS003G019082P05LogArgument / pow2z q11EdgeS003G019082P05LogK)) = N3.frac (1264329022133) 1099511627776 := root129_rup_cert (1264329022133 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G019082P05LogUp = N3.frac (1264329022133) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1264329022133 : Int) * 1099511627776 = (1264329022133 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G019082P05LogArgument / pow2z q11EdgeS003G019082P05LogK)) = q11EdgeS003G019082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G019082P05LogY_exact : logCoordinate q11EdgeS003G019082P05LogDown = q11EdgeS003G019082P05LogY := by
  have hBridge1 : q11EdgeS003G019082P05LogDown = N3.frac (316082255533) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((316082255533 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (41204348589 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G019082P05LogDown - (1 : Rat)) = N3.frac (41204348589) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((316082255533 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (590960162477 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G019082P05LogDown + (1 : Rat)) = N3.frac (590960162477) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41204348589 : Int) * 274877906944 * (590960162477 : Int) = (41204348589 : Int) * 274877906944 * (590960162477 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G019082P05LogDown - (1 : Rat)) / (q11EdgeS003G019082P05LogDown + (1 : Rat))) = N3.frac (41204348589) (590960162477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G019082P05LogDown = ((q11EdgeS003G019082P05LogDown - (1 : Rat)) / (q11EdgeS003G019082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G019082P05LogDown = N3.frac (41204348589) (590960162477) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G019082P05LogY = N3.frac (41204348589) (590960162477) := rfl
  have hInt23 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41204348589 : Int) * 590960162477 = (41204348589 : Int) * 590960162477 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G019082P05LogDown = q11EdgeS003G019082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G019082P05LogH0 : Rat := ((2003309469704486559828962356880174676906958212646687918272610356303858003638148604784364829354581838668633796286019308908 : Rat) / 2000058891836672597862501359784680458265420841991164355502640050296725111067017648005565051067702973751275817369309129865)
def q11EdgeS003G019082P05LogH1 : Rat := ((5743752575618846365120533764193156318982838124074463312813332168218350097723275522041898951642049 : Rat) / 17180967945122825568704518741628858207924978066757920721669885594942168647716868245744449842499555)
def q11EdgeS003G019082P05LogH2 : Rat := ((3291176216644711420171096966533630053914434133091191233868178820343730528 : Rat) / 16398720431913900252249011290191255642736749428408019921855465699033942265)
def q11EdgeS003G019082P05LogH3 : Rat := ((1346700603338928628680547039798232769506549032615 : Rat) / 9391253135318550478562680928787942797372190697757)
def q11EdgeS003G019082P05LogH4 : Rat := ((3856853235067059063149108 : Rat) / 34574157449849381638777371)
def q11EdgeS003G019082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082P05LogP1 : Rat := ((1697798342643826290921 : Rat) / 349233913634842238775529)
def q11EdgeS003G019082P05LogP2 : Rat := ((2882519212284123382937879198845092127028241 : Rat) / 121964326432708447773541310763479776589249229841)
def q11EdgeS003G019082P05LogP3 : Rat := ((4893936341254972365428772170848307428852195647965552977248899961 : Rat) / 42594079043932208447400029325172092578537011502358493303520690127360889)
def q11EdgeS003G019082P05LogP4 : Rat := ((8308917009187083163874465683144357280783951828224170742243026288026552622518011554081 : Rat) / 14875296922184264561648933975436240872662318672517680278502065450166379781573046100211644885281)
def q11EdgeS003G019082P05LogP5 : Rat := ((14106865527362927783037510367758449998410151850864438943211424163973230641485265889373561936082193230798601 : Rat) / 5194958160614734020422081453986183008481612576600426897409454676095389898875370514300168963812215516237080045115088649)
def q11EdgeS003G019082P05LogP6 : Rat := ((23950612912256105331310211254980328382878663975698322117559022973437967287302239242648713121741518332479554259699418984585801521 : Rat) / 1814255569600744916436087326423200094976944598786669755215451382954107655897939344416085997055742910284174146252355865749983832807616046870321)
theorem q11EdgeS003G019082P05LogH6_exact : hsum (q11EdgeS003G019082P05LogY ^ 2) 6 0 = q11EdgeS003G019082P05LogH6 := by
  have hBridge1 : q11EdgeS003G019082P05LogY = N3.frac (41204348589) (590960162477) := rfl
  have hInt2 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41204348589 : Int) * (41204348589 : Int) * (349233913634842238775529 : Int) = (1697798342643826290921 : Int) * 590960162477 * 590960162477 := rfl
  have hBridge6 : (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogY) = N3.frac (1697798342643826290921) (349233913634842238775529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P05LogY ^ 2) = (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogY) := pow_two q11EdgeS003G019082P05LogY
  have hBridge8 : (q11EdgeS003G019082P05LogY ^ 2) = N3.frac (1697798342643826290921) (349233913634842238775529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G019082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G019082P05LogH5_exact : hsum (q11EdgeS003G019082P05LogY ^ 2) 5 1 = q11EdgeS003G019082P05LogH5 := by
  have hBridge1 : q11EdgeS003G019082P05LogY = N3.frac (41204348589) (590960162477) := rfl
  have hInt2 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41204348589 : Int) * (41204348589 : Int) * (349233913634842238775529 : Int) = (1697798342643826290921 : Int) * 590960162477 * 590960162477 := rfl
  have hBridge6 : (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogY) = N3.frac (1697798342643826290921) (349233913634842238775529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P05LogY ^ 2) = (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogY) := pow_two q11EdgeS003G019082P05LogY
  have hBridge8 : (q11EdgeS003G019082P05LogY ^ 2) = N3.frac (1697798342643826290921) (349233913634842238775529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1697798342643826290921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 349233913634842238775529 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G019082P05LogY ^ 2) * q11EdgeS003G019082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082P05LogY ^ 2) * q11EdgeS003G019082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082P05LogY ^ 2) * q11EdgeS003G019082P05LogH6)) = q11EdgeS003G019082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P05LogY ^ 2) 5 0 q11EdgeS003G019082P05LogH6 q11EdgeS003G019082P05LogH5 q11EdgeS003G019082P05LogH6_exact hBridge32
theorem q11EdgeS003G019082P05LogH4_exact : hsum (q11EdgeS003G019082P05LogY ^ 2) 4 2 = q11EdgeS003G019082P05LogH4 := by
  have hBridge1 : q11EdgeS003G019082P05LogY = N3.frac (41204348589) (590960162477) := rfl
  have hInt2 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41204348589 : Int) * (41204348589 : Int) * (349233913634842238775529 : Int) = (1697798342643826290921 : Int) * 590960162477 * 590960162477 := rfl
  have hBridge6 : (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogY) = N3.frac (1697798342643826290921) (349233913634842238775529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P05LogY ^ 2) = (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogY) := pow_two q11EdgeS003G019082P05LogY
  have hBridge8 : (q11EdgeS003G019082P05LogY ^ 2) = N3.frac (1697798342643826290921) (349233913634842238775529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P05LogH4 = N3.frac (3856853235067059063149108) (34574157449849381638777371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3841573049983264626530819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1697798342643826290921 : Int) * (1 : Int) * (3841573049983264626530819 : Int) = (1697798342643826290921 : Int) * 349233913634842238775529 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G019082P05LogY ^ 2) * q11EdgeS003G019082P05LogH5) = N3.frac (1697798342643826290921) (3841573049983264626530819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3841573049983264626530819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34574157449849381638777371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3841573049983264626530819 + (1697798342643826290921 : Int) * 9) * (34574157449849381638777371 : Int) = (3856853235067059063149108 : Int) * 9 * 3841573049983264626530819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082P05LogY ^ 2) * q11EdgeS003G019082P05LogH5)) = N3.frac (3856853235067059063149108) (34574157449849381638777371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34574157449849381638777371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34574157449849381638777371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3856853235067059063149108 : Int) * 34574157449849381638777371 = (3856853235067059063149108 : Int) * 34574157449849381638777371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082P05LogY ^ 2) * q11EdgeS003G019082P05LogH5)) = q11EdgeS003G019082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P05LogY ^ 2) 4 1 q11EdgeS003G019082P05LogH5 q11EdgeS003G019082P05LogH4 q11EdgeS003G019082P05LogH5_exact hBridge32
theorem q11EdgeS003G019082P05LogH3_exact : hsum (q11EdgeS003G019082P05LogY ^ 2) 3 3 = q11EdgeS003G019082P05LogH3 := by
  have hBridge1 : q11EdgeS003G019082P05LogY = N3.frac (41204348589) (590960162477) := rfl
  have hInt2 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41204348589 : Int) * (41204348589 : Int) * (349233913634842238775529 : Int) = (1697798342643826290921 : Int) * 590960162477 * 590960162477 := rfl
  have hBridge6 : (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogY) = N3.frac (1697798342643826290921) (349233913634842238775529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P05LogY ^ 2) = (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogY) := pow_two q11EdgeS003G019082P05LogY
  have hBridge8 : (q11EdgeS003G019082P05LogY ^ 2) = N3.frac (1697798342643826290921) (349233913634842238775529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P05LogH3 = N3.frac (1346700603338928628680547039798232769506549032615) (9391253135318550478562680928787942797372190697757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P05LogH4 = N3.frac (3856853235067059063149108) (34574157449849381638777371) := rfl
  have hInt19 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34574157449849381638777371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1341607590759792925508954418398277542481741528251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1697798342643826290921 : Int) * (3856853235067059063149108 : Int) * (1341607590759792925508954418398277542481741528251 : Int) = (727573225590814738798945914279318146401072052 : Int) * 349233913634842238775529 * 34574157449849381638777371 := rfl
  have hBridge23 : ((q11EdgeS003G019082P05LogY ^ 2) * q11EdgeS003G019082P05LogH4) = N3.frac (727573225590814738798945914279318146401072052) (1341607590759792925508954418398277542481741528251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1341607590759792925508954418398277542481741528251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9391253135318550478562680928787942797372190697757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1341607590759792925508954418398277542481741528251 + (727573225590814738798945914279318146401072052 : Int) * 7) * (9391253135318550478562680928787942797372190697757 : Int) = (1346700603338928628680547039798232769506549032615 : Int) * 7 * 1341607590759792925508954418398277542481741528251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082P05LogY ^ 2) * q11EdgeS003G019082P05LogH4)) = N3.frac (1346700603338928628680547039798232769506549032615) (9391253135318550478562680928787942797372190697757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9391253135318550478562680928787942797372190697757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9391253135318550478562680928787942797372190697757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1346700603338928628680547039798232769506549032615 : Int) * 9391253135318550478562680928787942797372190697757 = (1346700603338928628680547039798232769506549032615 : Int) * 9391253135318550478562680928787942797372190697757 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082P05LogY ^ 2) * q11EdgeS003G019082P05LogH4)) = q11EdgeS003G019082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P05LogY ^ 2) 3 2 q11EdgeS003G019082P05LogH4 q11EdgeS003G019082P05LogH3 q11EdgeS003G019082P05LogH4_exact hBridge32
theorem q11EdgeS003G019082P05LogH2_exact : hsum (q11EdgeS003G019082P05LogY ^ 2) 2 4 = q11EdgeS003G019082P05LogH2 := by
  have hBridge1 : q11EdgeS003G019082P05LogY = N3.frac (41204348589) (590960162477) := rfl
  have hInt2 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41204348589 : Int) * (41204348589 : Int) * (349233913634842238775529 : Int) = (1697798342643826290921 : Int) * 590960162477 * 590960162477 := rfl
  have hBridge6 : (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogY) = N3.frac (1697798342643826290921) (349233913634842238775529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P05LogY ^ 2) = (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogY) := pow_two q11EdgeS003G019082P05LogY
  have hBridge8 : (q11EdgeS003G019082P05LogY ^ 2) = N3.frac (1697798342643826290921) (349233913634842238775529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P05LogH2 = N3.frac (3291176216644711420171096966533630053914434133091191233868178820343730528) (16398720431913900252249011290191255642736749428408019921855465699033942265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P05LogH3 = N3.frac (1346700603338928628680547039798232769506549032615) (9391253135318550478562680928787942797372190697757) := rfl
  have hInt19 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9391253135318550478562680928787942797372190697757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3279744086382780050449802258038251128547349885681603984371093139806788453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1697798342643826290921 : Int) * (1346700603338928628680547039798232769506549032615 : Int) * (3279744086382780050449802258038251128547349885681603984371093139806788453 : Int) = (2286426052386273944258941699075785073416849481917449899417136107388415 : Int) * 349233913634842238775529 * 9391253135318550478562680928787942797372190697757 := rfl
  have hBridge23 : ((q11EdgeS003G019082P05LogY ^ 2) * q11EdgeS003G019082P05LogH3) = N3.frac (2286426052386273944258941699075785073416849481917449899417136107388415) (3279744086382780050449802258038251128547349885681603984371093139806788453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3279744086382780050449802258038251128547349885681603984371093139806788453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16398720431913900252249011290191255642736749428408019921855465699033942265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3279744086382780050449802258038251128547349885681603984371093139806788453 + (2286426052386273944258941699075785073416849481917449899417136107388415 : Int) * 5) * (16398720431913900252249011290191255642736749428408019921855465699033942265 : Int) = (3291176216644711420171096966533630053914434133091191233868178820343730528 : Int) * 5 * 3279744086382780050449802258038251128547349885681603984371093139806788453 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082P05LogY ^ 2) * q11EdgeS003G019082P05LogH3)) = N3.frac (3291176216644711420171096966533630053914434133091191233868178820343730528) (16398720431913900252249011290191255642736749428408019921855465699033942265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16398720431913900252249011290191255642736749428408019921855465699033942265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16398720431913900252249011290191255642736749428408019921855465699033942265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3291176216644711420171096966533630053914434133091191233868178820343730528 : Int) * 16398720431913900252249011290191255642736749428408019921855465699033942265 = (3291176216644711420171096966533630053914434133091191233868178820343730528 : Int) * 16398720431913900252249011290191255642736749428408019921855465699033942265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082P05LogY ^ 2) * q11EdgeS003G019082P05LogH3)) = q11EdgeS003G019082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P05LogY ^ 2) 2 3 q11EdgeS003G019082P05LogH3 q11EdgeS003G019082P05LogH2 q11EdgeS003G019082P05LogH3_exact hBridge32
theorem q11EdgeS003G019082P05LogH1_exact : hsum (q11EdgeS003G019082P05LogY ^ 2) 1 5 = q11EdgeS003G019082P05LogH1 := by
  have hBridge1 : q11EdgeS003G019082P05LogY = N3.frac (41204348589) (590960162477) := rfl
  have hInt2 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41204348589 : Int) * (41204348589 : Int) * (349233913634842238775529 : Int) = (1697798342643826290921 : Int) * 590960162477 * 590960162477 := rfl
  have hBridge6 : (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogY) = N3.frac (1697798342643826290921) (349233913634842238775529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P05LogY ^ 2) = (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogY) := pow_two q11EdgeS003G019082P05LogY
  have hBridge8 : (q11EdgeS003G019082P05LogY ^ 2) = N3.frac (1697798342643826290921) (349233913634842238775529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P05LogH1 = N3.frac (5743752575618846365120533764193156318982838124074463312813332168218350097723275522041898951642049) (17180967945122825568704518741628858207924978066757920721669885594942168647716868245744449842499555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P05LogH2 = N3.frac (3291176216644711420171096966533630053914434133091191233868178820343730528) (16398720431913900252249011290191255642736749428408019921855465699033942265) := rfl
  have hInt19 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16398720431913900252249011290191255642736749428408019921855465699033942265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5726989315040941856234839580542952735974992688919306907223295198314056215905622748581483280833185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1697798342643826290921 : Int) * (3291176216644711420171096966533630053914434133091191233868178820343730528 : Int) * (5726989315040941856234839580542952735974992688919306907223295198314056215905622748581483280833185 : Int) = (5587753525968169628564727883401194335948478385052135196678989968097960605884257820138556936288 : Int) * 349233913634842238775529 * 16398720431913900252249011290191255642736749428408019921855465699033942265 := rfl
  have hBridge23 : ((q11EdgeS003G019082P05LogY ^ 2) * q11EdgeS003G019082P05LogH2) = N3.frac (5587753525968169628564727883401194335948478385052135196678989968097960605884257820138556936288) (5726989315040941856234839580542952735974992688919306907223295198314056215905622748581483280833185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5726989315040941856234839580542952735974992688919306907223295198314056215905622748581483280833185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17180967945122825568704518741628858207924978066757920721669885594942168647716868245744449842499555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5726989315040941856234839580542952735974992688919306907223295198314056215905622748581483280833185 + (5587753525968169628564727883401194335948478385052135196678989968097960605884257820138556936288 : Int) * 3) * (17180967945122825568704518741628858207924978066757920721669885594942168647716868245744449842499555 : Int) = (5743752575618846365120533764193156318982838124074463312813332168218350097723275522041898951642049 : Int) * 3 * 5726989315040941856234839580542952735974992688919306907223295198314056215905622748581483280833185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082P05LogY ^ 2) * q11EdgeS003G019082P05LogH2)) = N3.frac (5743752575618846365120533764193156318982838124074463312813332168218350097723275522041898951642049) (17180967945122825568704518741628858207924978066757920721669885594942168647716868245744449842499555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17180967945122825568704518741628858207924978066757920721669885594942168647716868245744449842499555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17180967945122825568704518741628858207924978066757920721669885594942168647716868245744449842499555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5743752575618846365120533764193156318982838124074463312813332168218350097723275522041898951642049 : Int) * 17180967945122825568704518741628858207924978066757920721669885594942168647716868245744449842499555 = (5743752575618846365120533764193156318982838124074463312813332168218350097723275522041898951642049 : Int) * 17180967945122825568704518741628858207924978066757920721669885594942168647716868245744449842499555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082P05LogY ^ 2) * q11EdgeS003G019082P05LogH2)) = q11EdgeS003G019082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P05LogY ^ 2) 1 4 q11EdgeS003G019082P05LogH2 q11EdgeS003G019082P05LogH1 q11EdgeS003G019082P05LogH2_exact hBridge32
theorem q11EdgeS003G019082P05LogH0_exact : hsum (q11EdgeS003G019082P05LogY ^ 2) 0 6 = q11EdgeS003G019082P05LogH0 := by
  have hBridge1 : q11EdgeS003G019082P05LogY = N3.frac (41204348589) (590960162477) := rfl
  have hInt2 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41204348589 : Int) * (41204348589 : Int) * (349233913634842238775529 : Int) = (1697798342643826290921 : Int) * 590960162477 * 590960162477 := rfl
  have hBridge6 : (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogY) = N3.frac (1697798342643826290921) (349233913634842238775529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P05LogY ^ 2) = (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogY) := pow_two q11EdgeS003G019082P05LogY
  have hBridge8 : (q11EdgeS003G019082P05LogY ^ 2) = N3.frac (1697798342643826290921) (349233913634842238775529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P05LogH0 = N3.frac (2003309469704486559828962356880174676906958212646687918272610356303858003638148604784364829354581838668633796286019308908) (2000058891836672597862501359784680458265420841991164355502640050296725111067017648005565051067702973751275817369309129865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P05LogH1 = N3.frac (5743752575618846365120533764193156318982838124074463312813332168218350097723275522041898951642049) (17180967945122825568704518741628858207924978066757920721669885594942168647716868245744449842499555) := rfl
  have hInt19 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17180967945122825568704518741628858207924978066757920721669885594942168647716868245744449842499555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2000058891836672597862501359784680458265420841991164355502640050296725111067017648005565051067702973751275817369309129865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1697798342643826290921 : Int) * (5743752575618846365120533764193156318982838124074463312813332168218350097723275522041898951642049 : Int) * (2000058891836672597862501359784680458265420841991164355502640050296725111067017648005565051067702973751275817369309129865 : Int) = (3250577867813961966460997095494218641537370655523562769970306007132892571130956778799778286878864917357978916710179043 : Int) * 349233913634842238775529 * 17180967945122825568704518741628858207924978066757920721669885594942168647716868245744449842499555 := rfl
  have hBridge23 : ((q11EdgeS003G019082P05LogY ^ 2) * q11EdgeS003G019082P05LogH1) = N3.frac (3250577867813961966460997095494218641537370655523562769970306007132892571130956778799778286878864917357978916710179043) (2000058891836672597862501359784680458265420841991164355502640050296725111067017648005565051067702973751275817369309129865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2000058891836672597862501359784680458265420841991164355502640050296725111067017648005565051067702973751275817369309129865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2000058891836672597862501359784680458265420841991164355502640050296725111067017648005565051067702973751275817369309129865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2000058891836672597862501359784680458265420841991164355502640050296725111067017648005565051067702973751275817369309129865 + (3250577867813961966460997095494218641537370655523562769970306007132892571130956778799778286878864917357978916710179043 : Int) * 1) * (2000058891836672597862501359784680458265420841991164355502640050296725111067017648005565051067702973751275817369309129865 : Int) = (2003309469704486559828962356880174676906958212646687918272610356303858003638148604784364829354581838668633796286019308908 : Int) * 1 * 2000058891836672597862501359784680458265420841991164355502640050296725111067017648005565051067702973751275817369309129865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082P05LogY ^ 2) * q11EdgeS003G019082P05LogH1)) = N3.frac (2003309469704486559828962356880174676906958212646687918272610356303858003638148604784364829354581838668633796286019308908) (2000058891836672597862501359784680458265420841991164355502640050296725111067017648005565051067702973751275817369309129865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2000058891836672597862501359784680458265420841991164355502640050296725111067017648005565051067702973751275817369309129865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2000058891836672597862501359784680458265420841991164355502640050296725111067017648005565051067702973751275817369309129865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2003309469704486559828962356880174676906958212646687918272610356303858003638148604784364829354581838668633796286019308908 : Int) * 2000058891836672597862501359784680458265420841991164355502640050296725111067017648005565051067702973751275817369309129865 = (2003309469704486559828962356880174676906958212646687918272610356303858003638148604784364829354581838668633796286019308908 : Int) * 2000058891836672597862501359784680458265420841991164355502640050296725111067017648005565051067702973751275817369309129865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082P05LogY ^ 2) * q11EdgeS003G019082P05LogH1)) = q11EdgeS003G019082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P05LogY ^ 2) 0 5 q11EdgeS003G019082P05LogH1 q11EdgeS003G019082P05LogH0 q11EdgeS003G019082P05LogH1_exact hBridge32
theorem q11EdgeS003G019082P05LogP0_exact : (q11EdgeS003G019082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G019082P05LogP0 := by
  have hBridge1 : q11EdgeS003G019082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G019082P05LogP1_exact : (q11EdgeS003G019082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G019082P05LogP1 := by
  have hBridge1 : q11EdgeS003G019082P05LogP1 = N3.frac (1697798342643826290921) (349233913634842238775529) := rfl
  have hBridge2 : q11EdgeS003G019082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082P05LogY = N3.frac (41204348589) (590960162477) := rfl
  have hInt4 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (41204348589 : Int) * (41204348589 : Int) * (349233913634842238775529 : Int) = (1697798342643826290921 : Int) * 590960162477 * 590960162477 := rfl
  have hBridge8 : (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogY) = N3.frac (1697798342643826290921) (349233913634842238775529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P05LogY ^ 2) = (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogY) := pow_two q11EdgeS003G019082P05LogY
  have hBridge10 : (q11EdgeS003G019082P05LogY ^ 2) = N3.frac (1697798342643826290921) (349233913634842238775529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1697798342643826290921 : Int) * (349233913634842238775529 : Int) = (1697798342643826290921 : Int) * 1 * 349233913634842238775529 := rfl
  have hBridge15 : (q11EdgeS003G019082P05LogP0 * (q11EdgeS003G019082P05LogY ^ 2)) = N3.frac (1697798342643826290921) (349233913634842238775529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1697798342643826290921 : Int) * 349233913634842238775529 = (1697798342643826290921 : Int) * 349233913634842238775529 := rfl
  have hBridge19 : (q11EdgeS003G019082P05LogP0 * (q11EdgeS003G019082P05LogY ^ 2)) = q11EdgeS003G019082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P05LogY ^ 2) 0 q11EdgeS003G019082P05LogP0 q11EdgeS003G019082P05LogP1 q11EdgeS003G019082P05LogP0_exact hBridge19
theorem q11EdgeS003G019082P05LogP2_exact : (q11EdgeS003G019082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G019082P05LogP2 := by
  have hBridge1 : q11EdgeS003G019082P05LogP2 = N3.frac (2882519212284123382937879198845092127028241) (121964326432708447773541310763479776589249229841) := rfl
  have hBridge2 : q11EdgeS003G019082P05LogP1 = N3.frac (1697798342643826290921) (349233913634842238775529) := rfl
  have hBridge3 : q11EdgeS003G019082P05LogY = N3.frac (41204348589) (590960162477) := rfl
  have hInt4 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (41204348589 : Int) * (41204348589 : Int) * (349233913634842238775529 : Int) = (1697798342643826290921 : Int) * 590960162477 * 590960162477 := rfl
  have hBridge8 : (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogY) = N3.frac (1697798342643826290921) (349233913634842238775529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P05LogY ^ 2) = (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogY) := pow_two q11EdgeS003G019082P05LogY
  have hBridge10 : (q11EdgeS003G019082P05LogY ^ 2) = N3.frac (1697798342643826290921) (349233913634842238775529) := hBridge9.trans hBridge8
  have hInt11 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (121964326432708447773541310763479776589249229841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1697798342643826290921 : Int) * (1697798342643826290921 : Int) * (121964326432708447773541310763479776589249229841 : Int) = (2882519212284123382937879198845092127028241 : Int) * 349233913634842238775529 * 349233913634842238775529 := rfl
  have hBridge15 : (q11EdgeS003G019082P05LogP1 * (q11EdgeS003G019082P05LogY ^ 2)) = N3.frac (2882519212284123382937879198845092127028241) (121964326432708447773541310763479776589249229841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (121964326432708447773541310763479776589249229841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (121964326432708447773541310763479776589249229841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2882519212284123382937879198845092127028241 : Int) * 121964326432708447773541310763479776589249229841 = (2882519212284123382937879198845092127028241 : Int) * 121964326432708447773541310763479776589249229841 := rfl
  have hBridge19 : (q11EdgeS003G019082P05LogP1 * (q11EdgeS003G019082P05LogY ^ 2)) = q11EdgeS003G019082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P05LogY ^ 2) 1 q11EdgeS003G019082P05LogP1 q11EdgeS003G019082P05LogP2 q11EdgeS003G019082P05LogP1_exact hBridge19
theorem q11EdgeS003G019082P05LogP3_exact : (q11EdgeS003G019082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G019082P05LogP3 := by
  have hBridge1 : q11EdgeS003G019082P05LogP3 = N3.frac (4893936341254972365428772170848307428852195647965552977248899961) (42594079043932208447400029325172092578537011502358493303520690127360889) := rfl
  have hBridge2 : q11EdgeS003G019082P05LogP2 = N3.frac (2882519212284123382937879198845092127028241) (121964326432708447773541310763479776589249229841) := rfl
  have hBridge3 : q11EdgeS003G019082P05LogY = N3.frac (41204348589) (590960162477) := rfl
  have hInt4 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (41204348589 : Int) * (41204348589 : Int) * (349233913634842238775529 : Int) = (1697798342643826290921 : Int) * 590960162477 * 590960162477 := rfl
  have hBridge8 : (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogY) = N3.frac (1697798342643826290921) (349233913634842238775529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P05LogY ^ 2) = (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogY) := pow_two q11EdgeS003G019082P05LogY
  have hBridge10 : (q11EdgeS003G019082P05LogY ^ 2) = N3.frac (1697798342643826290921) (349233913634842238775529) := hBridge9.trans hBridge8
  have hInt11 : (121964326432708447773541310763479776589249229841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42594079043932208447400029325172092578537011502358493303520690127360889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2882519212284123382937879198845092127028241 : Int) * (1697798342643826290921 : Int) * (42594079043932208447400029325172092578537011502358493303520690127360889 : Int) = (4893936341254972365428772170848307428852195647965552977248899961 : Int) * 121964326432708447773541310763479776589249229841 * 349233913634842238775529 := rfl
  have hBridge15 : (q11EdgeS003G019082P05LogP2 * (q11EdgeS003G019082P05LogY ^ 2)) = N3.frac (4893936341254972365428772170848307428852195647965552977248899961) (42594079043932208447400029325172092578537011502358493303520690127360889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42594079043932208447400029325172092578537011502358493303520690127360889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42594079043932208447400029325172092578537011502358493303520690127360889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4893936341254972365428772170848307428852195647965552977248899961 : Int) * 42594079043932208447400029325172092578537011502358493303520690127360889 = (4893936341254972365428772170848307428852195647965552977248899961 : Int) * 42594079043932208447400029325172092578537011502358493303520690127360889 := rfl
  have hBridge19 : (q11EdgeS003G019082P05LogP2 * (q11EdgeS003G019082P05LogY ^ 2)) = q11EdgeS003G019082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P05LogY ^ 2) 2 q11EdgeS003G019082P05LogP2 q11EdgeS003G019082P05LogP3 q11EdgeS003G019082P05LogP2_exact hBridge19
theorem q11EdgeS003G019082P05LogP4_exact : (q11EdgeS003G019082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G019082P05LogP4 := by
  have hBridge1 : q11EdgeS003G019082P05LogP4 = N3.frac (8308917009187083163874465683144357280783951828224170742243026288026552622518011554081) (14875296922184264561648933975436240872662318672517680278502065450166379781573046100211644885281) := rfl
  have hBridge2 : q11EdgeS003G019082P05LogP3 = N3.frac (4893936341254972365428772170848307428852195647965552977248899961) (42594079043932208447400029325172092578537011502358493303520690127360889) := rfl
  have hBridge3 : q11EdgeS003G019082P05LogY = N3.frac (41204348589) (590960162477) := rfl
  have hInt4 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (41204348589 : Int) * (41204348589 : Int) * (349233913634842238775529 : Int) = (1697798342643826290921 : Int) * 590960162477 * 590960162477 := rfl
  have hBridge8 : (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogY) = N3.frac (1697798342643826290921) (349233913634842238775529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P05LogY ^ 2) = (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogY) := pow_two q11EdgeS003G019082P05LogY
  have hBridge10 : (q11EdgeS003G019082P05LogY ^ 2) = N3.frac (1697798342643826290921) (349233913634842238775529) := hBridge9.trans hBridge8
  have hInt11 : (42594079043932208447400029325172092578537011502358493303520690127360889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14875296922184264561648933975436240872662318672517680278502065450166379781573046100211644885281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4893936341254972365428772170848307428852195647965552977248899961 : Int) * (1697798342643826290921 : Int) * (14875296922184264561648933975436240872662318672517680278502065450166379781573046100211644885281 : Int) = (8308917009187083163874465683144357280783951828224170742243026288026552622518011554081 : Int) * 42594079043932208447400029325172092578537011502358493303520690127360889 * 349233913634842238775529 := rfl
  have hBridge15 : (q11EdgeS003G019082P05LogP3 * (q11EdgeS003G019082P05LogY ^ 2)) = N3.frac (8308917009187083163874465683144357280783951828224170742243026288026552622518011554081) (14875296922184264561648933975436240872662318672517680278502065450166379781573046100211644885281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14875296922184264561648933975436240872662318672517680278502065450166379781573046100211644885281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14875296922184264561648933975436240872662318672517680278502065450166379781573046100211644885281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8308917009187083163874465683144357280783951828224170742243026288026552622518011554081 : Int) * 14875296922184264561648933975436240872662318672517680278502065450166379781573046100211644885281 = (8308917009187083163874465683144357280783951828224170742243026288026552622518011554081 : Int) * 14875296922184264561648933975436240872662318672517680278502065450166379781573046100211644885281 := rfl
  have hBridge19 : (q11EdgeS003G019082P05LogP3 * (q11EdgeS003G019082P05LogY ^ 2)) = q11EdgeS003G019082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P05LogY ^ 2) 3 q11EdgeS003G019082P05LogP3 q11EdgeS003G019082P05LogP4 q11EdgeS003G019082P05LogP3_exact hBridge19
theorem q11EdgeS003G019082P05LogP5_exact : (q11EdgeS003G019082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G019082P05LogP5 := by
  have hBridge1 : q11EdgeS003G019082P05LogP5 = N3.frac (14106865527362927783037510367758449998410151850864438943211424163973230641485265889373561936082193230798601) (5194958160614734020422081453986183008481612576600426897409454676095389898875370514300168963812215516237080045115088649) := rfl
  have hBridge2 : q11EdgeS003G019082P05LogP4 = N3.frac (8308917009187083163874465683144357280783951828224170742243026288026552622518011554081) (14875296922184264561648933975436240872662318672517680278502065450166379781573046100211644885281) := rfl
  have hBridge3 : q11EdgeS003G019082P05LogY = N3.frac (41204348589) (590960162477) := rfl
  have hInt4 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (41204348589 : Int) * (41204348589 : Int) * (349233913634842238775529 : Int) = (1697798342643826290921 : Int) * 590960162477 * 590960162477 := rfl
  have hBridge8 : (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogY) = N3.frac (1697798342643826290921) (349233913634842238775529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P05LogY ^ 2) = (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogY) := pow_two q11EdgeS003G019082P05LogY
  have hBridge10 : (q11EdgeS003G019082P05LogY ^ 2) = N3.frac (1697798342643826290921) (349233913634842238775529) := hBridge9.trans hBridge8
  have hInt11 : (14875296922184264561648933975436240872662318672517680278502065450166379781573046100211644885281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5194958160614734020422081453986183008481612576600426897409454676095389898875370514300168963812215516237080045115088649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8308917009187083163874465683144357280783951828224170742243026288026552622518011554081 : Int) * (1697798342643826290921 : Int) * (5194958160614734020422081453986183008481612576600426897409454676095389898875370514300168963812215516237080045115088649 : Int) = (14106865527362927783037510367758449998410151850864438943211424163973230641485265889373561936082193230798601 : Int) * 14875296922184264561648933975436240872662318672517680278502065450166379781573046100211644885281 * 349233913634842238775529 := rfl
  have hBridge15 : (q11EdgeS003G019082P05LogP4 * (q11EdgeS003G019082P05LogY ^ 2)) = N3.frac (14106865527362927783037510367758449998410151850864438943211424163973230641485265889373561936082193230798601) (5194958160614734020422081453986183008481612576600426897409454676095389898875370514300168963812215516237080045115088649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5194958160614734020422081453986183008481612576600426897409454676095389898875370514300168963812215516237080045115088649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5194958160614734020422081453986183008481612576600426897409454676095389898875370514300168963812215516237080045115088649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14106865527362927783037510367758449998410151850864438943211424163973230641485265889373561936082193230798601 : Int) * 5194958160614734020422081453986183008481612576600426897409454676095389898875370514300168963812215516237080045115088649 = (14106865527362927783037510367758449998410151850864438943211424163973230641485265889373561936082193230798601 : Int) * 5194958160614734020422081453986183008481612576600426897409454676095389898875370514300168963812215516237080045115088649 := rfl
  have hBridge19 : (q11EdgeS003G019082P05LogP4 * (q11EdgeS003G019082P05LogY ^ 2)) = q11EdgeS003G019082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P05LogY ^ 2) 4 q11EdgeS003G019082P05LogP4 q11EdgeS003G019082P05LogP5 q11EdgeS003G019082P05LogP4_exact hBridge19
theorem q11EdgeS003G019082P05LogP6_exact : (q11EdgeS003G019082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G019082P05LogP6 := by
  have hBridge1 : q11EdgeS003G019082P05LogP6 = N3.frac (23950612912256105331310211254980328382878663975698322117559022973437967287302239242648713121741518332479554259699418984585801521) (1814255569600744916436087326423200094976944598786669755215451382954107655897939344416085997055742910284174146252355865749983832807616046870321) := rfl
  have hBridge2 : q11EdgeS003G019082P05LogP5 = N3.frac (14106865527362927783037510367758449998410151850864438943211424163973230641485265889373561936082193230798601) (5194958160614734020422081453986183008481612576600426897409454676095389898875370514300168963812215516237080045115088649) := rfl
  have hBridge3 : q11EdgeS003G019082P05LogY = N3.frac (41204348589) (590960162477) := rfl
  have hInt4 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (41204348589 : Int) * (41204348589 : Int) * (349233913634842238775529 : Int) = (1697798342643826290921 : Int) * 590960162477 * 590960162477 := rfl
  have hBridge8 : (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogY) = N3.frac (1697798342643826290921) (349233913634842238775529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P05LogY ^ 2) = (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogY) := pow_two q11EdgeS003G019082P05LogY
  have hBridge10 : (q11EdgeS003G019082P05LogY ^ 2) = N3.frac (1697798342643826290921) (349233913634842238775529) := hBridge9.trans hBridge8
  have hInt11 : (5194958160614734020422081453986183008481612576600426897409454676095389898875370514300168963812215516237080045115088649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1814255569600744916436087326423200094976944598786669755215451382954107655897939344416085997055742910284174146252355865749983832807616046870321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14106865527362927783037510367758449998410151850864438943211424163973230641485265889373561936082193230798601 : Int) * (1697798342643826290921 : Int) * (1814255569600744916436087326423200094976944598786669755215451382954107655897939344416085997055742910284174146252355865749983832807616046870321 : Int) = (23950612912256105331310211254980328382878663975698322117559022973437967287302239242648713121741518332479554259699418984585801521 : Int) * 5194958160614734020422081453986183008481612576600426897409454676095389898875370514300168963812215516237080045115088649 * 349233913634842238775529 := rfl
  have hBridge15 : (q11EdgeS003G019082P05LogP5 * (q11EdgeS003G019082P05LogY ^ 2)) = N3.frac (23950612912256105331310211254980328382878663975698322117559022973437967287302239242648713121741518332479554259699418984585801521) (1814255569600744916436087326423200094976944598786669755215451382954107655897939344416085997055742910284174146252355865749983832807616046870321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1814255569600744916436087326423200094976944598786669755215451382954107655897939344416085997055742910284174146252355865749983832807616046870321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1814255569600744916436087326423200094976944598786669755215451382954107655897939344416085997055742910284174146252355865749983832807616046870321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23950612912256105331310211254980328382878663975698322117559022973437967287302239242648713121741518332479554259699418984585801521 : Int) * 1814255569600744916436087326423200094976944598786669755215451382954107655897939344416085997055742910284174146252355865749983832807616046870321 = (23950612912256105331310211254980328382878663975698322117559022973437967287302239242648713121741518332479554259699418984585801521 : Int) * 1814255569600744916436087326423200094976944598786669755215451382954107655897939344416085997055742910284174146252355865749983832807616046870321 := rfl
  have hBridge19 : (q11EdgeS003G019082P05LogP5 * (q11EdgeS003G019082P05LogY ^ 2)) = q11EdgeS003G019082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P05LogY ^ 2) 5 q11EdgeS003G019082P05LogP5 q11EdgeS003G019082P05LogP6 q11EdgeS003G019082P05LogP5_exact hBridge19
def q11EdgeS003G019082P05LogPositive : QI := ⟨((228924543661 : Rat) / 274877906944), ((457849087323 : Rat) / 549755813888)⟩
theorem q11EdgeS003G019082P05LogPositive_exact : logPos q11EdgeS003G019082P05LogArgument q11EdgeS003G019082P05LogK = q11EdgeS003G019082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G019082P05LogArgument q11EdgeS003G019082P05LogK q11EdgeS003G019082P05LogDown q11EdgeS003G019082P05LogUp q11EdgeS003G019082P05LogY q11EdgeS003G019082P05LogH0 q11EdgeS003G019082P05LogP6 q11EdgeS003G019082P05LogPositive
    q11EdgeS003G019082P05LogDown_exact q11EdgeS003G019082P05LogUp_exact q11EdgeS003G019082P05LogY_exact q11EdgeS003G019082P05LogH0_exact q11EdgeS003G019082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P05LogDown = N3.frac (316082255533) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G019082P05LogUp = N3.frac (1264329022133) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G019082P05LogY = N3.frac (41204348589) (590960162477) := rfl
  have hBridge7 : q11EdgeS003G019082P05LogH0 = N3.frac (2003309469704486559828962356880174676906958212646687918272610356303858003638148604784364829354581838668633796286019308908) (2000058891836672597862501359784680458265420841991164355502640050296725111067017648005565051067702973751275817369309129865) := rfl
  have hBridge8 : q11EdgeS003G019082P05LogP6 = N3.frac (23950612912256105331310211254980328382878663975698322117559022973437967287302239242648713121741518332479554259699418984585801521) (1814255569600744916436087326423200094976944598786669755215451382954107655897939344416085997055742910284174146252355865749983832807616046870321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (316082255533 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316082255532 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G019082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (590960162477 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 590960162476 rfl
  have hInt15 : (0 : Int) * 590960162477 ≤ (41204348589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41204348589 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G019082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2000058891836672597862501359784680458265420841991164355502640050296725111067017648005565051067702973751275817369309129865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1181955127683368607379877486483988197352059918373880631726251153125800123697170620101195117579162551695230023218607902098259893075605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41204348589 : Int) * (2003309469704486559828962356880174676906958212646687918272610356303858003638148604784364829354581838668633796286019308908 : Int) * (1181955127683368607379877486483988197352059918373880631726251153125800123697170620101195117579162551695230023218607902098259893075605 : Int) = (82545061721348399028457969171049739890484754513550517280799379852115658787463905330118961605677689964830946602555553151430104930812 : Int) * 590960162477 * 2000058891836672597862501359784680458265420841991164355502640050296725111067017648005565051067702973751275817369309129865 := rfl
  have hBridge21 : (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogH0) = N3.frac (82545061721348399028457969171049739890484754513550517280799379852115658787463905330118961605677689964830946602555553151430104930812) (1181955127683368607379877486483988197352059918373880631726251153125800123697170620101195117579162551695230023218607902098259893075605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1181955127683368607379877486483988197352059918373880631726251153125800123697170620101195117579162551695230023218607902098259893075605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1181955127683368607379877486483988197352059918373880631726251153125800123697170620101195117579162551695230023218607902098259893075605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (82545061721348399028457969171049739890484754513550517280799379852115658787463905330118961605677689964830946602555553151430104930812 : Int) * (1181955127683368607379877486483988197352059918373880631726251153125800123697170620101195117579162551695230023218607902098259893075605 : Int) = (165090123442696798056915938342099479780969509027101034561598759704231317574927810660237923211355379929661893205111106302860209861624 : Int) * 1 * 1181955127683368607379877486483988197352059918373880631726251153125800123697170620101195117579162551695230023218607902098259893075605 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogH0)) = N3.frac (165090123442696798056915938342099479780969509027101034561598759704231317574927810660237923211355379929661893205111106302860209861624) (1181955127683368607379877486483988197352059918373880631726251153125800123697170620101195117579162551695230023218607902098259893075605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1814255569600744916436087326423200094976944598786669755215451382954107655897939344416085997055742910284174146252355865749983832807616046870321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1072152766186058397837301954209214863389857011667997935603864967411453808563995842305621043512466373887476387711054983067634445296111982141517345509145117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41204348589 : Int) * (23950612912256105331310211254980328382878663975698322117559022973437967287302239242648713121741518332479554259699418984585801521 : Int) * (1072152766186058397837301954209214863389857011667997935603864967411453808563995842305621043512466373887476387711054983067634445296111982141517345509145117 : Int) = (986869403356805034514807280645440613025823129745270289234310620379797291873580179154372931140495916125621554431994694201637783651250403869 : Int) * 590960162477 * 1814255569600744916436087326423200094976944598786669755215451382954107655897939344416085997055742910284174146252355865749983832807616046870321 := rfl
  have hBridge31 : (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogP6) = N3.frac (986869403356805034514807280645440613025823129745270289234310620379797291873580179154372931140495916125621554431994694201637783651250403869) (1072152766186058397837301954209214863389857011667997935603864967411453808563995842305621043512466373887476387711054983067634445296111982141517345509145117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (590960162477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (41204348589 : Int) * (41204348589 : Int) * (349233913634842238775529 : Int) = (1697798342643826290921 : Int) * 590960162477 * 590960162477 := rfl
  have hBridge36 : (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogY) = N3.frac (1697798342643826290921) (349233913634842238775529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G019082P05LogY ^ 2) = (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogY) := pow_two q11EdgeS003G019082P05LogY
  have hBridge38 : (q11EdgeS003G019082P05LogY ^ 2) = N3.frac (1697798342643826290921) (349233913634842238775529) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 349233913634842238775529 - (1697798342643826290921 : Int) * 1) * (349233913634842238775529 : Int) = (347536115292198412484608 : Int) * 1 * 349233913634842238775529 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G019082P05LogY ^ 2)) = N3.frac (347536115292198412484608) (349233913634842238775529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1072152766186058397837301954209214863389857011667997935603864967411453808563995842305621043512466373887476387711054983067634445296111982141517345509145117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (349233913634842238775529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1066940502661746202230871187615698296633529025823175734140186143020539304135991857116402151822580027777744030482523928869225923209083921856078200526864384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (347536115292198412484608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (986869403356805034514807280645440613025823129745270289234310620379797291873580179154372931140495916125621554431994694201637783651250403869 : Int) * 349233913634842238775529 * (1066940502661746202230871187615698296633529025823175734140186143020539304135991857116402151822580027777744030482523928869225923209083921856078200526864384 : Int) = (986869403356805034514807280645440613025823129745270289234310620379797291873580179154372931140495916125621554431994694201637783651250403869 : Int) * 1072152766186058397837301954209214863389857011667997935603864967411453808563995842305621043512466373887476387711054983067634445296111982141517345509145117 * (347536115292198412484608 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogP6) / ((1 : Rat) - (q11EdgeS003G019082P05LogY ^ 2))) = N3.frac (986869403356805034514807280645440613025823129745270289234310620379797291873580179154372931140495916125621554431994694201637783651250403869) (1066940502661746202230871187615698296633529025823175734140186143020539304135991857116402151822580027777744030482523928869225923209083921856078200526864384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1066940502661746202230871187615698296633529025823175734140186143020539304135991857116402151822580027777744030482523928869225923209083921856078200526864384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (533470251330873101115435593807849148316764512911587867070093071510269652067995928558201075911290013888872015241261964434612961604541960928039100263432192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (986869403356805034514807280645440613025823129745270289234310620379797291873580179154372931140495916125621554431994694201637783651250403869 : Int) * (533470251330873101115435593807849148316764512911587867070093071510269652067995928558201075911290013888872015241261964434612961604541960928039100263432192 : Int) = (986869403356805034514807280645440613025823129745270289234310620379797291873580179154372931140495916125621554431994694201637783651250403869 : Int) * 1 * 1066940502661746202230871187615698296633529025823175734140186143020539304135991857116402151822580027777744030482523928869225923209083921856078200526864384 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogP6) / ((1 : Rat) - (q11EdgeS003G019082P05LogY ^ 2)))) = N3.frac (986869403356805034514807280645440613025823129745270289234310620379797291873580179154372931140495916125621554431994694201637783651250403869) (533470251330873101115435593807849148316764512911587867070093071510269652067995928558201075911290013888872015241261964434612961604541960928039100263432192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G019082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G019082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G019082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G019082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1264329022133 : Int) * 274877906944 - (316082255533 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS003G019082P05LogUp - q11EdgeS003G019082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1264329022132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (316082255533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1264329022132 : Int) = (1 : Int) * 1099511627776 * (316082255533 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G019082P05LogUp - q11EdgeS003G019082P05LogDown) / q11EdgeS003G019082P05LogDown) = N3.frac (1) (1264329022132) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1181955127683368607379877486483988197352059918373880631726251153125800123697170620101195117579162551695230023218607902098259893075605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (533470251330873101115435593807849148316764512911587867070093071510269652067995928558201075911290013888872015241261964434612961604541960928039100263432192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (18671458796580558539040245783274720191086757951905575347453257502859437822379857499537037656895150486110520533444168755211453656158968632481368509220126720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((165090123442696798056915938342099479780969509027101034561598759704231317574927810660237923211355379929661893205111106302860209861624 : Int) * 533470251330873101115435593807849148316764512911587867070093071510269652067995928558201075911290013888872015241261964434612961604541960928039100263432192 - (986869403356805034514807280645440613025823129745270289234310620379797291873580179154372931140495916125621554431994694201637783651250403869 : Int) * 1181955127683368607379877486483988197352059918373880631726251153125800123697170620101195117579162551695230023218607902098259893075605) * (18671458796580558539040245783274720191086757951905575347453257502859437822379857499537037656895150486110520533444168755211453656158968632481368509220126720 : Int) = (2607944553381071928047431876552279566309563495344438019820159835062092848896235122600438990396074224132693241859371824893262926140017485110742802677222921 : Int) * 1181955127683368607379877486483988197352059918373880631726251153125800123697170620101195117579162551695230023218607902098259893075605 * 533470251330873101115435593807849148316764512911587867070093071510269652067995928558201075911290013888872015241261964434612961604541960928039100263432192 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogP6) / ((1 : Rat) - (q11EdgeS003G019082P05LogY ^ 2))))) = N3.frac (2607944553381071928047431876552279566309563495344438019820159835062092848896235122600438990396074224132693241859371824893262926140017485110742802677222921) (18671458796580558539040245783274720191086757951905575347453257502859437822379857499537037656895150486110520533444168755211453656158968632481368509220126720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G019082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (18671458796580558539040245783274720191086757951905575347453257502859437822379857499537037656895150486110520533444168755211453656158968632481368509220126720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1780649070413642743972801760032150286778140826407010588403058767591422826993928670839027181329264687167217305511872172852654805770775664566170550272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2607944553381071928047431876552279566309563495344438019820159835062092848896235122600438990396074224132693241859371824893262926140017485110742802677222921 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 18671458796580558539040245783274720191086757951905575347453257502859437822379857499537037656895150486110520533444168755211453656158968632481368509220126720) * (1780649070413642743972801760032150286778140826407010588403058767591422826993928670839027181329264687167217305511872172852654805770775664566170550272000000000000000000000 : Int) = (1482964856641013669521919771236955159319105494114163898950200848358161513066041842548136705657328588895565551797888418767024927324155556982417049983819484958030078277049 : Int) * 18671458796580558539040245783274720191086757951905575347453257502859437822379857499537037656895150486110520533444168755211453656158968632481368509220126720 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogP6) / ((1 : Rat) - (q11EdgeS003G019082P05LogY ^ 2))))) + ((q11EdgeS003G019082P05LogK : Rat) * L2.lo)) = N3.frac (1482964856641013669521919771236955159319105494114163898950200848358161513066041842548136705657328588895565551797888418767024927324155556982417049983819484958030078277049) (1780649070413642743972801760032150286778140826407010588403058767591422826993928670839027181329264687167217305511872172852654805770775664566170550272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1181955127683368607379877486483988197352059918373880631726251153125800123697170620101195117579162551695230023218607902098259893075605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (533470251330873101115435593807849148316764512911587867070093071510269652067995928558201075911290013888872015241261964434612961604541960928039100263432192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (18671458796580558539040245783274720191086757951905575347453257502859437822379857499537037656895150486110520533444168755211453656158968632481368509220126720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((165090123442696798056915938342099479780969509027101034561598759704231317574927810660237923211355379929661893205111106302860209861624 : Int) * 533470251330873101115435593807849148316764512911587867070093071510269652067995928558201075911290013888872015241261964434612961604541960928039100263432192 + (986869403356805034514807280645440613025823129745270289234310620379797291873580179154372931140495916125621554431994694201637783651250403869 : Int) * 1181955127683368607379877486483988197352059918373880631726251153125800123697170620101195117579162551695230023218607902098259893075605) * (18671458796580558539040245783274720191086757951905575347453257502859437822379857499537037656895150486110520533444168755211453656158968632481368509220126720 : Int) = (2607944553381141008905666852904695602819208676187349827439242003982339250639661708410870141008615030237873076573500618402073165768611599755598390205493751 : Int) * 1181955127683368607379877486483988197352059918373880631726251153125800123697170620101195117579162551695230023218607902098259893075605 * 533470251330873101115435593807849148316764512911587867070093071510269652067995928558201075911290013888872015241261964434612961604541960928039100263432192 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogP6) / ((1 : Rat) - (q11EdgeS003G019082P05LogY ^ 2))))) = N3.frac (2607944553381141008905666852904695602819208676187349827439242003982339250639661708410870141008615030237873076573500618402073165768611599755598390205493751) (18671458796580558539040245783274720191086757951905575347453257502859437822379857499537037656895150486110520533444168755211453656158968632481368509220126720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (18671458796580558539040245783274720191086757951905575347453257502859437822379857499537037656895150486110520533444168755211453656158968632481368509220126720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1264329022132 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (18671458796580558539040245783274720191086757951905575347453257502859437822379857499537037656895150486110520533444168755211453656158968632481368509220126720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2607944553381141008905666852904695602819208676187349827439242003982339250639661708410870141008615030237873076573500618402073165768611599755598390205493751 : Int) * 1264329022132 + (1 : Int) * 18671458796580558539040245783274720191086757951905575347453257502859437822379857499537037656895150486110520533444168755211453656158968632481368509220126720) * (18671458796580558539040245783274720191086757951905575347453257502859437822379857499537037656895150486110520533444168755211453656158968632481368509220126720 : Int) = (2607944553395908888523818336284505458973202600071792274414218721986330723301065634825741711688081716028469084866152028755298595872347442720742187530334711 : Int) * 18671458796580558539040245783274720191086757951905575347453257502859437822379857499537037656895150486110520533444168755211453656158968632481368509220126720 * 1264329022132 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogP6) / ((1 : Rat) - (q11EdgeS003G019082P05LogY ^ 2))))) + ((q11EdgeS003G019082P05LogUp - q11EdgeS003G019082P05LogDown) / q11EdgeS003G019082P05LogDown)) = N3.frac (2607944553395908888523818336284505458973202600071792274414218721986330723301065634825741711688081716028469084866152028755298595872347442720742187530334711) (18671458796580558539040245783274720191086757951905575347453257502859437822379857499537037656895150486110520533444168755211453656158968632481368509220126720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G019082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (18671458796580558539040245783274720191086757951905575347453257502859437822379857499537037656895150486110520533444168755211453656158968632481368509220126720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1780649070413642743972801760032150286778140826407010588403058767591422826993928670839027181329264687167217305511872172852654805770775664566170550272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2607944553395908888523818336284505458973202600071792274414218721986330723301065634825741711688081716028469084866152028755298595872347442720742187530334711 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 18671458796580558539040245783274720191086757951905575347453257502859437822379857499537037656895150486110520533444168755211453656158968632481368509220126720) * (1780649070413642743972801760032150286778140826407010588403058767591422826993928670839027181329264687167217305511872172852654805770775664566170550272000000000000000000000 : Int) = (1482964856642428632337686860940401209124048516890827581390495652442571555805174129547663889105584828728950340374365026504389332981520795779148125128517700312232479296071 : Int) * 18671458796580558539040245783274720191086757951905575347453257502859437822379857499537037656895150486110520533444168755211453656158968632481368509220126720 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogP6) / ((1 : Rat) - (q11EdgeS003G019082P05LogY ^ 2))))) + ((q11EdgeS003G019082P05LogUp - q11EdgeS003G019082P05LogDown) / q11EdgeS003G019082P05LogDown)) + ((q11EdgeS003G019082P05LogK : Rat) * L2.hi)) = N3.frac (1482964856642428632337686860940401209124048516890827581390495652442571555805174129547663889105584828728950340374365026504389332981520795779148125128517700312232479296071) (1780649070413642743972801760032150286778140826407010588403058767591422826993928670839027181329264687167217305511872172852654805770775664566170550272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1780649070413642743972801760032150286778140826407010588403058767591422826993928670839027181329264687167217305511872172852654805770775664566170550272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (915698174644 : Int) * 1780649070413642743972801760032150286778140826407010588403058767591422826993928670839027181329264687167217305511872172852654805770775664566170550272000000000000000000000 ≤ (1482964856641013669521919771236955159319105494114163898950200848358161513066041842548136705657328588895565551797888418767024927324155556982417049983819484958030078277049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 655336768082922941311579871846415108855866906528803910692195216824065331793782973155473262515820071298509925916268741216742939114890201345878664781598408766843491713024 rfl
  have hInt114 : (1482964856641013669521919771236955159319105494114163898950200848358161513066041842548136705657328588895565551797888418767024927324155556982417049983819484958030078277049 : Int) * 1099511627776 < ((915698174644 : Int)+1) * 1780649070413642743972801760032150286778140826407010588403058767591422826993928670839027181329264687167217305511872172852654805770775664566170550272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1125312302330719802661221888185735177922273919878206677710863550767357495200145697683553918813444615868707379595603431635911866655885463220291885490401591233156508286975 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogP6) / ((1 : Rat) - (q11EdgeS003G019082P05LogY ^ 2))))) + ((q11EdgeS003G019082P05LogK : Rat) * L2.lo))) = N3.frac (915698174644) 1099511627776 := root129_rdn_cert (915698174644 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1780649070413642743972801760032150286778140826407010588403058767591422826993928670839027181329264687167217305511872172852654805770775664566170550272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((915698174646 : Int)-1) * 1780649070413642743972801760032150286778140826407010588403058767591422826993928670839027181329264687167217305511872172852654805770775664566170550272000000000000000000000 < (1482964856642428632337686860940401209124048516890827581390495652442571555805174129547663889105584828728950340374365026504389332981520795779148125128517700312232479296071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 430455766475865395264953449444335086181054866552681294453835845977713117447590717869229009140515299610697456500570528776525166096846556849417614890876755359243851268095 rfl
  have hInt118 : (1482964856642428632337686860940401209124048516890827581390495652442571555805174129547663889105584828728950340374365026504389332981520795779148125128517700312232479296071 : Int) * 1099511627776 ≤ (915698174646 : Int) * 1780649070413642743972801760032150286778140826407010588403058767591422826993928670839027181329264687167217305511872172852654805770775664566170550272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1350193303937777348707848310587815200597085959854329293949222921613709709546337952969798172188749387556519849011301644076129639673929107716752935381123244640756148731904 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogP6) / ((1 : Rat) - (q11EdgeS003G019082P05LogY ^ 2))))) + ((q11EdgeS003G019082P05LogUp - q11EdgeS003G019082P05LogDown) / q11EdgeS003G019082P05LogDown)) + ((q11EdgeS003G019082P05LogK : Rat) * L2.hi))) = N3.frac (915698174646) 1099511627776 := root129_rup_cert (915698174646 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G019082P05LogPositive.lo = N3.frac (228924543661) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G019082P05LogPositive.hi = N3.frac (457849087323) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (915698174644 : Int) * 274877906944 = (228924543661 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogP6) / ((1 : Rat) - (q11EdgeS003G019082P05LogY ^ 2))))) + ((q11EdgeS003G019082P05LogK : Rat) * L2.lo))) = q11EdgeS003G019082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (915698174646 : Int) * 549755813888 = (457849087323 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G019082P05LogY * q11EdgeS003G019082P05LogP6) / ((1 : Rat) - (q11EdgeS003G019082P05LogY ^ 2))))) + ((q11EdgeS003G019082P05LogUp - q11EdgeS003G019082P05LogDown) / q11EdgeS003G019082P05LogDown)) + ((q11EdgeS003G019082P05LogK : Rat) * L2.hi))) = q11EdgeS003G019082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G019082P05LogValue : QI := ⟨((228924543661 : Rat) / 274877906944), ((457849087323 : Rat) / 549755813888)⟩
theorem q11EdgeS003G019082P05LogValue_exact : logI q11EdgeS003G019082P05LogArgument = q11EdgeS003G019082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G019082P05LogArgument q11EdgeS003G019082P05LogK q11EdgeS003G019082P05LogPositive q11EdgeS003G019082P05LogValue q11EdgeS003G019082P05LogK_exact q11EdgeS003G019082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P05LogArgument = N3.frac (931036131526127183504605218795493052988409) (404833328418758925974888733296173506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (404833328418758925974888733296173506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404833328418758925974888733296173506249999 rfl
  have hInt7 : (0 : Int) * 404833328418758925974888733296173506250000 < (931036131526127183504605218795493052988409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 931036131526127183504605218795493052988408 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G019082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082P05LogPositive.lo = N3.frac (228924543661) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G019082P05LogPositive.hi = N3.frac (457849087323) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G019082P05LogValue.lo = N3.frac (228924543661) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G019082P05LogValue.hi = N3.frac (457849087323) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (228924543661 : Int) * 274877906944 = (228924543661 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G019082P05LogPositive.lo = q11EdgeS003G019082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (457849087323 : Int) * 549755813888 = (457849087323 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G019082P05LogPositive.hi = q11EdgeS003G019082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G019082P05AtanMagnitude : Rat := ((945575978440145577653 : Rat) / 192151504087500000000)
def q11EdgeS003G019082P05AtanReduced : Rat := ((192151504087500000000 : Rat) / 945575978440145577653)
def q11EdgeS003G019082P05AtanRatio : Rat := ((-176969962090145577653 : Rat) / 3974455417848082310612)
def q11EdgeS003G019082P05AtanDown : Rat := ((-12239446077 : Rat) / 274877906944)
def q11EdgeS003G019082P05AtanUp : Rat := ((-48957784307 : Rat) / 1099511627776)
def q11EdgeS003G019082P05AtanIndex : Nat := 1
theorem q11EdgeS003G019082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G019082P05AtanArgument = q11EdgeS003G019082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G019082P05AtanArgument = N3.frac (945575978440145577653) (192151504087500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (192151504087500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192151504087499999999 rfl
  have hInt5 : (0 : Int) * 192151504087500000000 ≤ (945575978440145577653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 945575978440145577653 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G019082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G019082P05AtanMagnitude = N3.frac (945575978440145577653) (192151504087500000000) := rfl
  have hInt8 : (192151504087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (192151504087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (945575978440145577653 : Int) * 192151504087500000000 = (945575978440145577653 : Int) * 192151504087500000000 := rfl
  have hBridge11 : q11EdgeS003G019082P05AtanArgument = q11EdgeS003G019082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G019082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G019082P05AtanMagnitude = q11EdgeS003G019082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G019082P05AtanMagnitude = N3.frac (945575978440145577653) (192151504087500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (192151504087500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192151504087499999999 rfl
  have hInt5 : (1 : Int) * 192151504087500000000 < (945575978440145577653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 753424474352645577652 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G019082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (192151504087500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (945575978440145577653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (945575978440145577653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 192151504087500000000 * (945575978440145577653 : Int) = (192151504087500000000 : Int) * 1 * (945575978440145577653 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G019082P05AtanMagnitude) = N3.frac (192151504087500000000) (945575978440145577653) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G019082P05AtanReduced = N3.frac (192151504087500000000) (945575978440145577653) := rfl
  have hInt14 : (945575978440145577653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (945575978440145577653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (192151504087500000000 : Int) * 945575978440145577653 = (192151504087500000000 : Int) * 945575978440145577653 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G019082P05AtanMagnitude) = q11EdgeS003G019082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G019082P05AtanIndex_exact : atIdx q11EdgeS003G019082P05AtanReduced = q11EdgeS003G019082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G019082P05AtanReduced = N3.frac (192151504087500000000) (945575978440145577653) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (945575978440145577653 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 945575978440145577652 rfl
  have hInt12 : (1 : Int) * 945575978440145577653 ≤ (192151504087500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 591636054259854422347 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G019082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (945575978440145577653 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 945575978440145577652 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (192151504087500000000 : Int) * 8 < (3 : Int) * 945575978440145577653 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1299515902620436732958 rfl
  have hBridge25 : q11EdgeS003G019082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G019082P05AtanIndex]
theorem q11EdgeS003G019082P05AtanRatio_exact : (q11EdgeS003G019082P05AtanReduced - (q11EdgeS003G019082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G019082P05AtanReduced * ((q11EdgeS003G019082P05AtanIndex : Rat) / 4)) = q11EdgeS003G019082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G019082P05AtanReduced = N3.frac (192151504087500000000) (945575978440145577653) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G019082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G019082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G019082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G019082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (945575978440145577653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3782303913760582310612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((192151504087500000000 : Int) * 4 - (1 : Int) * 945575978440145577653) * (3782303913760582310612 : Int) = (-176969962090145577653 : Int) * 945575978440145577653 * 4 := rfl
  have hBridge16 : (q11EdgeS003G019082P05AtanReduced - ((q11EdgeS003G019082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-176969962090145577653) (3782303913760582310612) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (945575978440145577653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (945575978440145577653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192151504087500000000 : Int) * (1 : Int) * (945575978440145577653 : Int) = (48037876021875000000 : Int) * 945575978440145577653 * 4 := rfl
  have hBridge22 : (q11EdgeS003G019082P05AtanReduced * ((q11EdgeS003G019082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (48037876021875000000) (945575978440145577653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (945575978440145577653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (945575978440145577653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 945575978440145577653 + (48037876021875000000 : Int) * 1) * (945575978440145577653 : Int) = (993613854462020577653 : Int) * 1 * 945575978440145577653 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G019082P05AtanReduced * ((q11EdgeS003G019082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (993613854462020577653) (945575978440145577653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3782303913760582310612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (945575978440145577653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3974455417848082310612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (993613854462020577653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-176969962090145577653 : Int) * 945575978440145577653 * (3974455417848082310612 : Int) = (-176969962090145577653 : Int) * 3782303913760582310612 * (993613854462020577653 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G019082P05AtanReduced - ((q11EdgeS003G019082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082P05AtanReduced * ((q11EdgeS003G019082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-176969962090145577653) (3974455417848082310612) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G019082P05AtanRatio = N3.frac (-176969962090145577653) (3974455417848082310612) := rfl
  have hInt35 : (3974455417848082310612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3974455417848082310612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-176969962090145577653 : Int) * 3974455417848082310612 = (-176969962090145577653 : Int) * 3974455417848082310612 := rfl
  have hBridge38 : ((q11EdgeS003G019082P05AtanReduced - ((q11EdgeS003G019082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082P05AtanReduced * ((q11EdgeS003G019082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G019082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G019082P05AtanDown_exact : rdn q11EdgeS003G019082P05AtanRatio = q11EdgeS003G019082P05AtanDown := by
  have hBridge1 : q11EdgeS003G019082P05AtanRatio = N3.frac (-176969962090145577653) (3974455417848082310612) := rfl
  have hInt2 : 0 < (3974455417848082310612 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-48957784308 : Int) * 3974455417848082310612 ≤ (-176969962090145577653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3575451940314715786768 rfl
  have hInt4 : (-176969962090145577653 : Int) * 1099511627776 < ((-48957784308 : Int)+1) * 3974455417848082310612 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399003477533366523843 rfl
  have hBridge5 : (rdn q11EdgeS003G019082P05AtanRatio) = N3.frac (-48957784308) 1099511627776 := root129_rdn_cert (-48957784308 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082P05AtanDown = N3.frac (-12239446077) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-48957784308 : Int) * 274877906944 = (-12239446077 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G019082P05AtanRatio) = q11EdgeS003G019082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G019082P05AtanUp_exact : rup q11EdgeS003G019082P05AtanRatio = q11EdgeS003G019082P05AtanUp := by
  have hBridge1 : q11EdgeS003G019082P05AtanRatio = N3.frac (-176969962090145577653) (3974455417848082310612) := rfl
  have hInt2 : 0 < (3974455417848082310612 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-48957784307 : Int)-1) * 3974455417848082310612 < (-176969962090145577653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3575451940314715786767 rfl
  have hInt4 : (-176969962090145577653 : Int) * 1099511627776 ≤ (-48957784307 : Int) * 3974455417848082310612 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 399003477533366523844 rfl
  have hBridge5 : (rup q11EdgeS003G019082P05AtanRatio) = N3.frac (-48957784307) 1099511627776 := root129_rup_cert (-48957784307 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082P05AtanUp = N3.frac (-48957784307) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-48957784307 : Int) * 1099511627776 = (-48957784307 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G019082P05AtanRatio) = q11EdgeS003G019082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G019082P05AtanH0 : Rat := ((947484930987922811259139468338789147846600748058539878235531592264540521680241201741815477913928817645466076735135077 : Rat) / (385 * 2 ^ 380))
def q11EdgeS003G019082P05AtanH1 : Rat := ((12533235652734182561935165960807722438836678605878995342715505574352001954100234999093832662281 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS003G019082P05AtanH2 : Rat := ((33167689067236820835305780762356993254026239294664750470505880200962517 : Rat) / (385 * 2 ^ 228))
def q11EdgeS003G019082P05AtanH3 : Rat := ((62702216318809557548846564512399727617212441911 : Rat) / (77 * 2 ^ 152))
def q11EdgeS003G019082P05AtanH4 : Rat := ((829788264622611441401135 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G019082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082P05AtanP1 : Rat := ((149804040271790689929 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G019082P05AtanP2 : Rat := ((22441250481752286845373205452081822025041 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G019082P05AtanP3 : Rat := ((3361789990917761799980719151049377801223705723185281304512089 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G019082P05AtanP4 : Rat := ((503609723184747246422728774449807591070921618045044806926974658290845810031051681 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G019082P05AtanP5 : Rat := ((75442771253233238012335479471546385159645817464951900597024533063989238057292069915889645292445220649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G019082P05AtanP6 : Rat := ((11301631943034844965601414391502042122487596772418456653191161872164291223504810849985164370875427225772395451630347143921 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G019082P05AtanH6_exact : hsum (-q11EdgeS003G019082P05AtanDown ^ 2) 6 0 = q11EdgeS003G019082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G019082P05AtanDown = N3.frac (-12239446077) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12239446077 : Int) * (-12239446077 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (149804040271790689929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanDown) = N3.frac (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P05AtanDown ^ 2) = (q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanDown) := pow_two q11EdgeS003G019082P05AtanDown
  have hBridge8 : (q11EdgeS003G019082P05AtanDown ^ 2) = N3.frac (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P05AtanDown ^ 2)) = N3.frac (-149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G019082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G019082P05AtanH5_exact : hsum (-q11EdgeS003G019082P05AtanDown ^ 2) 5 1 = q11EdgeS003G019082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G019082P05AtanDown = N3.frac (-12239446077) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12239446077 : Int) * (-12239446077 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (149804040271790689929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanDown) = N3.frac (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P05AtanDown ^ 2) = (q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanDown) := pow_two q11EdgeS003G019082P05AtanDown
  have hBridge8 : (q11EdgeS003G019082P05AtanDown ^ 2) = N3.frac (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P05AtanDown ^ 2)) = N3.frac (-149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-149804040271790689929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P05AtanDown ^ 2)) * q11EdgeS003G019082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082P05AtanDown ^ 2)) * q11EdgeS003G019082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082P05AtanDown ^ 2)) * q11EdgeS003G019082P05AtanH6)) = q11EdgeS003G019082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P05AtanDown ^ 2) 5 0 q11EdgeS003G019082P05AtanH6 q11EdgeS003G019082P05AtanH5 q11EdgeS003G019082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cf8b942151e15347 : q11EdgeS003G019082P05AtanH4 = N3.frac (829788264622611441401135) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G019082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P05AtanH4_exact : hsum (-q11EdgeS003G019082P05AtanDown ^ 2) 4 2 = q11EdgeS003G019082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G019082P05AtanDown = N3.frac (-12239446077) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12239446077 : Int) * (-12239446077 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (149804040271790689929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanDown) = N3.frac (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P05AtanDown ^ 2) = (q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanDown) := pow_two q11EdgeS003G019082P05AtanDown
  have hBridge8 : (q11EdgeS003G019082P05AtanDown ^ 2) = N3.frac (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P05AtanDown ^ 2)) = N3.frac (-149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P05AtanH4 = N3.frac (829788264622611441401135) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_cf8b942151e15347
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-149804040271790689929 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-149804040271790689929 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P05AtanDown ^ 2)) * q11EdgeS003G019082P05AtanH5) = N3.frac (-149804040271790689929) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-149804040271790689929 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829788264622611441401135 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082P05AtanDown ^ 2)) * q11EdgeS003G019082P05AtanH5)) = N3.frac (829788264622611441401135) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829788264622611441401135 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829788264622611441401135 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082P05AtanDown ^ 2)) * q11EdgeS003G019082P05AtanH5)) = q11EdgeS003G019082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P05AtanDown ^ 2) 4 1 q11EdgeS003G019082P05AtanH5 q11EdgeS003G019082P05AtanH4 q11EdgeS003G019082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_160156e910cd3e62 : q11EdgeS003G019082P05AtanH3 = N3.frac (62702216318809557548846564512399727617212441911) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G019082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P05AtanH3_exact : hsum (-q11EdgeS003G019082P05AtanDown ^ 2) 3 3 = q11EdgeS003G019082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G019082P05AtanDown = N3.frac (-12239446077) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12239446077 : Int) * (-12239446077 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (149804040271790689929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanDown) = N3.frac (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P05AtanDown ^ 2) = (q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanDown) := pow_two q11EdgeS003G019082P05AtanDown
  have hBridge8 : (q11EdgeS003G019082P05AtanDown ^ 2) = N3.frac (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P05AtanDown ^ 2)) = N3.frac (-149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P05AtanH3 = N3.frac (62702216318809557548846564512399727617212441911) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_160156e910cd3e62
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P05AtanH4 = N3.frac (829788264622611441401135) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_cf8b942151e15347
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-149804040271790689929 : Int) * (829788264622611441401135 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-13811737178953888245431163339722626232629935 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P05AtanDown ^ 2)) * q11EdgeS003G019082P05AtanH4) = N3.frac (-13811737178953888245431163339722626232629935) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-13811737178953888245431163339722626232629935 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62702216318809557548846564512399727617212441911 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082P05AtanDown ^ 2)) * q11EdgeS003G019082P05AtanH4)) = N3.frac (62702216318809557548846564512399727617212441911) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62702216318809557548846564512399727617212441911 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62702216318809557548846564512399727617212441911 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082P05AtanDown ^ 2)) * q11EdgeS003G019082P05AtanH4)) = q11EdgeS003G019082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P05AtanDown ^ 2) 3 2 q11EdgeS003G019082P05AtanH4 q11EdgeS003G019082P05AtanH3 q11EdgeS003G019082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7cb8545cea17e0e7 : q11EdgeS003G019082P05AtanH2 = N3.frac (33167689067236820835305780762356993254026239294664750470505880200962517) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G019082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P05AtanH2_exact : hsum (-q11EdgeS003G019082P05AtanDown ^ 2) 2 4 = q11EdgeS003G019082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G019082P05AtanDown = N3.frac (-12239446077) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12239446077 : Int) * (-12239446077 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (149804040271790689929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanDown) = N3.frac (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P05AtanDown ^ 2) = (q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanDown) := pow_two q11EdgeS003G019082P05AtanDown
  have hBridge8 : (q11EdgeS003G019082P05AtanDown ^ 2) = N3.frac (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P05AtanDown ^ 2)) = N3.frac (-149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P05AtanH2 = N3.frac (33167689067236820835305780762356993254026239294664750470505880200962517) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7cb8545cea17e0e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P05AtanH3 = N3.frac (62702216318809557548846564512399727617212441911) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_160156e910cd3e62
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-149804040271790689929 : Int) * (62702216318809557548846564512399727617212441911 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-9393045338553478344796364970238347178944526781046965242753525214319 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P05AtanDown ^ 2)) * q11EdgeS003G019082P05AtanH3) = N3.frac (-9393045338553478344796364970238347178944526781046965242753525214319) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-9393045338553478344796364970238347178944526781046965242753525214319 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33167689067236820835305780762356993254026239294664750470505880200962517 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082P05AtanDown ^ 2)) * q11EdgeS003G019082P05AtanH3)) = N3.frac (33167689067236820835305780762356993254026239294664750470505880200962517) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33167689067236820835305780762356993254026239294664750470505880200962517 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33167689067236820835305780762356993254026239294664750470505880200962517 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082P05AtanDown ^ 2)) * q11EdgeS003G019082P05AtanH3)) = q11EdgeS003G019082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P05AtanDown ^ 2) 2 3 q11EdgeS003G019082P05AtanH3 q11EdgeS003G019082P05AtanH2 q11EdgeS003G019082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_41fc13dbabbf754a : q11EdgeS003G019082P05AtanH1 = N3.frac (12533235652734182561935165960807722438836678605878995342715505574352001954100234999093832662281) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G019082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P05AtanH1_exact : hsum (-q11EdgeS003G019082P05AtanDown ^ 2) 1 5 = q11EdgeS003G019082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G019082P05AtanDown = N3.frac (-12239446077) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12239446077 : Int) * (-12239446077 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (149804040271790689929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanDown) = N3.frac (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P05AtanDown ^ 2) = (q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanDown) := pow_two q11EdgeS003G019082P05AtanDown
  have hBridge8 : (q11EdgeS003G019082P05AtanDown ^ 2) = N3.frac (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P05AtanDown ^ 2)) = N3.frac (-149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P05AtanH1 = N3.frac (12533235652734182561935165960807722438836678605878995342715505574352001954100234999093832662281) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_41fc13dbabbf754a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P05AtanH2 = N3.frac (33167689067236820835305780762356993254026239294664750470505880200962517) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7cb8545cea17e0e7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-149804040271790689929 : Int) * (33167689067236820835305780762356993254026239294664750470505880200962517 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-4968653828750576492819826598015677746788899701057320401039864556995617480639703665298391293 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P05AtanDown ^ 2)) * q11EdgeS003G019082P05AtanH2) = N3.frac (-4968653828750576492819826598015677746788899701057320401039864556995617480639703665298391293) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-4968653828750576492819826598015677746788899701057320401039864556995617480639703665298391293 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12533235652734182561935165960807722438836678605878995342715505574352001954100234999093832662281 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082P05AtanDown ^ 2)) * q11EdgeS003G019082P05AtanH2)) = N3.frac (12533235652734182561935165960807722438836678605878995342715505574352001954100234999093832662281) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12533235652734182561935165960807722438836678605878995342715505574352001954100234999093832662281 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12533235652734182561935165960807722438836678605878995342715505574352001954100234999093832662281 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082P05AtanDown ^ 2)) * q11EdgeS003G019082P05AtanH2)) = q11EdgeS003G019082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P05AtanDown ^ 2) 1 4 q11EdgeS003G019082P05AtanH2 q11EdgeS003G019082P05AtanH1 q11EdgeS003G019082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d62d7b30ef468f55 : q11EdgeS003G019082P05AtanH0 = N3.frac (947484930987922811259139468338789147846600748058539878235531592264540521680241201741815477913928817645466076735135077) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G019082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P05AtanH0_exact : hsum (-q11EdgeS003G019082P05AtanDown ^ 2) 0 6 = q11EdgeS003G019082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G019082P05AtanDown = N3.frac (-12239446077) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12239446077 : Int) * (-12239446077 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (149804040271790689929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanDown) = N3.frac (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P05AtanDown ^ 2) = (q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanDown) := pow_two q11EdgeS003G019082P05AtanDown
  have hBridge8 : (q11EdgeS003G019082P05AtanDown ^ 2) = N3.frac (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P05AtanDown ^ 2)) = N3.frac (-149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P05AtanH0 = N3.frac (947484930987922811259139468338789147846600748058539878235531592264540521680241201741815477913928817645466076735135077) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d62d7b30ef468f55
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P05AtanH1 = N3.frac (12533235652734182561935165960807722438836678605878995342715505574352001954100234999093832662281) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_41fc13dbabbf754a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-149804040271790689929 : Int) * (12533235652734182561935165960807722438836678605878995342715505574352001954100234999093832662281 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-625843112819344786324934070916559338130478137034932211974217775122158446410428595340303844239464961443409281622683 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P05AtanDown ^ 2)) * q11EdgeS003G019082P05AtanH1) = N3.frac (-625843112819344786324934070916559338130478137034932211974217775122158446410428595340303844239464961443409281622683) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-625843112819344786324934070916559338130478137034932211974217775122158446410428595340303844239464961443409281622683 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947484930987922811259139468338789147846600748058539878235531592264540521680241201741815477913928817645466076735135077 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082P05AtanDown ^ 2)) * q11EdgeS003G019082P05AtanH1)) = N3.frac (947484930987922811259139468338789147846600748058539878235531592264540521680241201741815477913928817645466076735135077) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947484930987922811259139468338789147846600748058539878235531592264540521680241201741815477913928817645466076735135077 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947484930987922811259139468338789147846600748058539878235531592264540521680241201741815477913928817645466076735135077 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082P05AtanDown ^ 2)) * q11EdgeS003G019082P05AtanH1)) = q11EdgeS003G019082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P05AtanDown ^ 2) 0 5 q11EdgeS003G019082P05AtanH1 q11EdgeS003G019082P05AtanH0 q11EdgeS003G019082P05AtanH1_exact hBridge33
theorem q11EdgeS003G019082P05AtanP0_exact : (q11EdgeS003G019082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G019082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G019082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0fb9ca2809ed6e5f : q11EdgeS003G019082P05AtanP1 = N3.frac (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G019082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P05AtanP1_exact : (q11EdgeS003G019082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G019082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G019082P05AtanP1 = N3.frac (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0fb9ca2809ed6e5f
  have hBridge2 : q11EdgeS003G019082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082P05AtanDown = N3.frac (-12239446077) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12239446077 : Int) * (-12239446077 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (149804040271790689929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanDown) = N3.frac (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P05AtanDown ^ 2) = (q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanDown) := pow_two q11EdgeS003G019082P05AtanDown
  have hBridge10 : (q11EdgeS003G019082P05AtanDown ^ 2) = N3.frac (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (149804040271790689929 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (149804040271790689929 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P05AtanP0 * (q11EdgeS003G019082P05AtanDown ^ 2)) = N3.frac (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (149804040271790689929 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (149804040271790689929 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P05AtanP0 * (q11EdgeS003G019082P05AtanDown ^ 2)) = q11EdgeS003G019082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P05AtanDown ^ 2) 0 q11EdgeS003G019082P05AtanP0 q11EdgeS003G019082P05AtanP1 q11EdgeS003G019082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b89ebc5b489a21db : q11EdgeS003G019082P05AtanP2 = N3.frac (22441250481752286845373205452081822025041) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G019082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P05AtanP2_exact : (q11EdgeS003G019082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G019082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G019082P05AtanP2 = N3.frac (22441250481752286845373205452081822025041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b89ebc5b489a21db
  have hBridge2 : q11EdgeS003G019082P05AtanP1 = N3.frac (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0fb9ca2809ed6e5f
  have hBridge3 : q11EdgeS003G019082P05AtanDown = N3.frac (-12239446077) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12239446077 : Int) * (-12239446077 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (149804040271790689929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanDown) = N3.frac (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P05AtanDown ^ 2) = (q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanDown) := pow_two q11EdgeS003G019082P05AtanDown
  have hBridge10 : (q11EdgeS003G019082P05AtanDown ^ 2) = N3.frac (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (149804040271790689929 : Int) * (149804040271790689929 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (22441250481752286845373205452081822025041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P05AtanP1 * (q11EdgeS003G019082P05AtanDown ^ 2)) = N3.frac (22441250481752286845373205452081822025041) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22441250481752286845373205452081822025041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (22441250481752286845373205452081822025041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P05AtanP1 * (q11EdgeS003G019082P05AtanDown ^ 2)) = q11EdgeS003G019082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P05AtanDown ^ 2) 1 q11EdgeS003G019082P05AtanP1 q11EdgeS003G019082P05AtanP2 q11EdgeS003G019082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8cbf23007c3a49cc : q11EdgeS003G019082P05AtanP3 = N3.frac (3361789990917761799980719151049377801223705723185281304512089) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G019082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P05AtanP3_exact : (q11EdgeS003G019082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G019082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G019082P05AtanP3 = N3.frac (3361789990917761799980719151049377801223705723185281304512089) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8cbf23007c3a49cc
  have hBridge2 : q11EdgeS003G019082P05AtanP2 = N3.frac (22441250481752286845373205452081822025041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b89ebc5b489a21db
  have hBridge3 : q11EdgeS003G019082P05AtanDown = N3.frac (-12239446077) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12239446077 : Int) * (-12239446077 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (149804040271790689929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanDown) = N3.frac (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P05AtanDown ^ 2) = (q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanDown) := pow_two q11EdgeS003G019082P05AtanDown
  have hBridge10 : (q11EdgeS003G019082P05AtanDown ^ 2) = N3.frac (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22441250481752286845373205452081822025041 : Int) * (149804040271790689929 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (3361789990917761799980719151049377801223705723185281304512089 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P05AtanP2 * (q11EdgeS003G019082P05AtanDown ^ 2)) = N3.frac (3361789990917761799980719151049377801223705723185281304512089) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3361789990917761799980719151049377801223705723185281304512089 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (3361789990917761799980719151049377801223705723185281304512089 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P05AtanP2 * (q11EdgeS003G019082P05AtanDown ^ 2)) = q11EdgeS003G019082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P05AtanDown ^ 2) 2 q11EdgeS003G019082P05AtanP2 q11EdgeS003G019082P05AtanP3 q11EdgeS003G019082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6c6109945ad2bd3b : q11EdgeS003G019082P05AtanP4 = N3.frac (503609723184747246422728774449807591070921618045044806926974658290845810031051681) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G019082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P05AtanP4_exact : (q11EdgeS003G019082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G019082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G019082P05AtanP4 = N3.frac (503609723184747246422728774449807591070921618045044806926974658290845810031051681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6c6109945ad2bd3b
  have hBridge2 : q11EdgeS003G019082P05AtanP3 = N3.frac (3361789990917761799980719151049377801223705723185281304512089) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8cbf23007c3a49cc
  have hBridge3 : q11EdgeS003G019082P05AtanDown = N3.frac (-12239446077) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12239446077 : Int) * (-12239446077 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (149804040271790689929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanDown) = N3.frac (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P05AtanDown ^ 2) = (q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanDown) := pow_two q11EdgeS003G019082P05AtanDown
  have hBridge10 : (q11EdgeS003G019082P05AtanDown ^ 2) = N3.frac (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3361789990917761799980719151049377801223705723185281304512089 : Int) * (149804040271790689929 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (503609723184747246422728774449807591070921618045044806926974658290845810031051681 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P05AtanP3 * (q11EdgeS003G019082P05AtanDown ^ 2)) = N3.frac (503609723184747246422728774449807591070921618045044806926974658290845810031051681) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (503609723184747246422728774449807591070921618045044806926974658290845810031051681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (503609723184747246422728774449807591070921618045044806926974658290845810031051681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P05AtanP3 * (q11EdgeS003G019082P05AtanDown ^ 2)) = q11EdgeS003G019082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P05AtanDown ^ 2) 3 q11EdgeS003G019082P05AtanP3 q11EdgeS003G019082P05AtanP4 q11EdgeS003G019082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6f744d414ab4c84a : q11EdgeS003G019082P05AtanP5 = N3.frac (75442771253233238012335479471546385159645817464951900597024533063989238057292069915889645292445220649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G019082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P05AtanP5_exact : (q11EdgeS003G019082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G019082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G019082P05AtanP5 = N3.frac (75442771253233238012335479471546385159645817464951900597024533063989238057292069915889645292445220649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6f744d414ab4c84a
  have hBridge2 : q11EdgeS003G019082P05AtanP4 = N3.frac (503609723184747246422728774449807591070921618045044806926974658290845810031051681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6c6109945ad2bd3b
  have hBridge3 : q11EdgeS003G019082P05AtanDown = N3.frac (-12239446077) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12239446077 : Int) * (-12239446077 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (149804040271790689929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanDown) = N3.frac (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P05AtanDown ^ 2) = (q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanDown) := pow_two q11EdgeS003G019082P05AtanDown
  have hBridge10 : (q11EdgeS003G019082P05AtanDown ^ 2) = N3.frac (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (503609723184747246422728774449807591070921618045044806926974658290845810031051681 : Int) * (149804040271790689929 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (75442771253233238012335479471546385159645817464951900597024533063989238057292069915889645292445220649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P05AtanP4 * (q11EdgeS003G019082P05AtanDown ^ 2)) = N3.frac (75442771253233238012335479471546385159645817464951900597024533063989238057292069915889645292445220649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75442771253233238012335479471546385159645817464951900597024533063989238057292069915889645292445220649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (75442771253233238012335479471546385159645817464951900597024533063989238057292069915889645292445220649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P05AtanP4 * (q11EdgeS003G019082P05AtanDown ^ 2)) = q11EdgeS003G019082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P05AtanDown ^ 2) 4 q11EdgeS003G019082P05AtanP4 q11EdgeS003G019082P05AtanP5 q11EdgeS003G019082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3f58335ffd0585b9 : q11EdgeS003G019082P05AtanP6 = N3.frac (11301631943034844965601414391502042122487596772418456653191161872164291223504810849985164370875427225772395451630347143921) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G019082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P05AtanP6_exact : (q11EdgeS003G019082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G019082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G019082P05AtanP6 = N3.frac (11301631943034844965601414391502042122487596772418456653191161872164291223504810849985164370875427225772395451630347143921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3f58335ffd0585b9
  have hBridge2 : q11EdgeS003G019082P05AtanP5 = N3.frac (75442771253233238012335479471546385159645817464951900597024533063989238057292069915889645292445220649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6f744d414ab4c84a
  have hBridge3 : q11EdgeS003G019082P05AtanDown = N3.frac (-12239446077) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12239446077 : Int) * (-12239446077 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (149804040271790689929 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanDown) = N3.frac (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P05AtanDown ^ 2) = (q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanDown) := pow_two q11EdgeS003G019082P05AtanDown
  have hBridge10 : (q11EdgeS003G019082P05AtanDown ^ 2) = N3.frac (149804040271790689929) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75442771253233238012335479471546385159645817464951900597024533063989238057292069915889645292445220649 : Int) * (149804040271790689929 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (11301631943034844965601414391502042122487596772418456653191161872164291223504810849985164370875427225772395451630347143921 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P05AtanP5 * (q11EdgeS003G019082P05AtanDown ^ 2)) = N3.frac (11301631943034844965601414391502042122487596772418456653191161872164291223504810849985164370875427225772395451630347143921) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11301631943034844965601414391502042122487596772418456653191161872164291223504810849985164370875427225772395451630347143921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (11301631943034844965601414391502042122487596772418456653191161872164291223504810849985164370875427225772395451630347143921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P05AtanP5 * (q11EdgeS003G019082P05AtanDown ^ 2)) = q11EdgeS003G019082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P05AtanDown ^ 2) 5 q11EdgeS003G019082P05AtanP5 q11EdgeS003G019082P05AtanP6 q11EdgeS003G019082P05AtanP5_exact hBridge19
def q11EdgeS003G019082P05AtanSeries : QI := ⟨((-11390875303781767281315217165580057957321561980386166200416875538908955918801358716404204094048340113808583349031500282898413297629984802761957026209517 : Rat) / (5005 * 2 ^ 494)), ((-11390875303548946194638048009764993625008134251756828872712945073891684341752577244989148990689649338115924816881282805059711235395049383463010036703507 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS003G019082P05AtanShifted : QI := ⟨((4894357636429651213642572099590070989662786755894428046663294772626385854222410798066420509178806415928212833589015509045077442292330008305384629523512573985595291299 : Rat) / (477313995361328125 * 2 ^ 494)), ((4894357636451854762759579155404939942573227027238496479242842143063168183712967754544190459087311798970774364181749457268008630177067176775312643900881490235561642333 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS003G019082P05AtanPositive : QI := ⟨((33453570388311174603927309095411919291020436900230370554291377265423478154234449962648720893791972939673648104026611702179537533123162424632903666935683580684105905827 : Rat) / (477313995361328125 * 2 ^ 494)), ((33453570388333378153166381397276253408915759157005023341248047555423058769741023173680592293331673064346695041227414223181022891244326469255891971299574667777493993821 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS003G019082P05AtanValue : QI := ⟨((1506677405035 : Rat) / 1099511627776), ((1506677405037 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bc2db0013a572865 : q11EdgeS003G019082P05AtanSeries.lo = N3.frac (-11390875303781767281315217165580057957321561980386166200416875538908955918801358716404204094048340113808583349031500282898413297629984802761957026209517) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G019082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f92dd96d4353b7d7 : q11EdgeS003G019082P05AtanSeries.hi = N3.frac (-11390875303548946194638048009764993625008134251756828872712945073891684341752577244989148990689649338115924816881282805059711235395049383463010036703507) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G019082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P05AtanSeries_exact : atser q11EdgeS003G019082P05AtanRatio = q11EdgeS003G019082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G019082P05AtanRatio q11EdgeS003G019082P05AtanDown q11EdgeS003G019082P05AtanUp q11EdgeS003G019082P05AtanH0 q11EdgeS003G019082P05AtanP6 q11EdgeS003G019082P05AtanSeries
    q11EdgeS003G019082P05AtanDown_exact q11EdgeS003G019082P05AtanUp_exact q11EdgeS003G019082P05AtanH0_exact q11EdgeS003G019082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P05AtanDown = N3.frac (-12239446077) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G019082P05AtanUp = N3.frac (-48957784307) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G019082P05AtanH0 = N3.frac (947484930987922811259139468338789147846600748058539878235531592264540521680241201741815477913928817645466076735135077) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d62d7b30ef468f55
  have hBridge7 : q11EdgeS003G019082P05AtanP6 = N3.frac (11301631943034844965601414391502042122487596772418456653191161872164291223504810849985164370875427225772395451630347143921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3f58335ffd0585b9
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-12239446077 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12239446076 rfl
  have hBridge11 : q11EdgeS003G019082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-12239446077 : Int) * (947484930987922811259139468338789147846600748058539878235531592264540521680241201741815477913928817645466076735135077 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-11596690721596747586644485996155058542541250523610361279017934828951794034286761625072629018011516210788048149732429986252742929 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanH0) = N3.frac (-11596690721596747586644485996155058542541250523610361279017934828951794034286761625072629018011516210788048149732429986252742929) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G019082P05AtanDown) = N3.frac (12239446077) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-12239446077) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (12239446077 : Int) * (11301631943034844965601414391502042122487596772418456653191161872164291223504810849985164370875427225772395451630347143921 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (138325714748875720688533431319721011593569569797334941086295115707333209715011487348477955567311420814178938805349695604812037847917 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G019082P05AtanDown) * q11EdgeS003G019082P05AtanP6) = N3.frac (138325714748875720688533431319721011593569569797334941086295115707333209715011487348477955567311420814178938805349695604812037847917) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (138325714748875720688533431319721011593569569797334941086295115707333209715011487348477955567311420814178938805349695604812037847917 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (138325714748875720688533431319721011593569569797334941086295115707333209715011487348477955567311420814178938805349695604812037847917 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G019082P05AtanDown) * q11EdgeS003G019082P05AtanP6) / (13 : Rat)) = N3.frac (138325714748875720688533431319721011593569569797334941086295115707333209715011487348477955567311420814178938805349695604812037847917) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-11596690721596747586644485996155058542541250523610361279017934828951794034286761625072629018011516210788048149732429986252742929 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (138325714748875720688533431319721011593569569797334941086295115707333209715011487348477955567311420814178938805349695604812037847917 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-11390875303781767281315217165580057957321561980386166200416875538908955918801358716404204094048340113808583349031500282898413297629984802761957026209517 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanH0) - (((-q11EdgeS003G019082P05AtanDown) * q11EdgeS003G019082P05AtanP6) / (13 : Rat))) = N3.frac (-11390875303781767281315217165580057957321561980386166200416875538908955918801358716404204094048340113808583349031500282898413297629984802761957026209517) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-11596690721596747586644485996155058542541250523610361279017934828951794034286761625072629018011516210788048149732429986252742929 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (138325714748875720688533431319721011593569569797334941086295115707333209715011487348477955567311420814178938805349695604812037847917 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-11390875303781767174804416808945753027150819864200987273368306794961051282354119621757632613489494855480557562201706255980630417510719187056687883313427 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanH0) + (((-q11EdgeS003G019082P05AtanDown) * q11EdgeS003G019082P05AtanP6) / (13 : Rat))) = N3.frac (-11390875303781767174804416808945753027150819864200987273368306794961051282354119621757632613489494855480557562201706255980630417510719187056687883313427) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-48957784307 : Int) * 274877906944 - (-12239446077 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G019082P05AtanUp - q11EdgeS003G019082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-11390875303781767174804416808945753027150819864200987273368306794961051282354119621757632613489494855480557562201706255980630417510719187056687883313427 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-11390875303548946194638048009764993625008134251756828872712945073891684341752577244989148990689649338115924816881282805059711235395049383463010036703507 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanH0) + (((-q11EdgeS003G019082P05AtanDown) * q11EdgeS003G019082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G019082P05AtanUp - q11EdgeS003G019082P05AtanDown)) = N3.frac (-11390875303548946194638048009764993625008134251756828872712945073891684341752577244989148990689649338115924816881282805059711235395049383463010036703507) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G019082P05AtanSeries.lo = N3.frac (-11390875303781767281315217165580057957321561980386166200416875538908955918801358716404204094048340113808583349031500282898413297629984802761957026209517) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bc2db0013a572865
  have hBridge53 : q11EdgeS003G019082P05AtanSeries.hi = N3.frac (-11390875303548946194638048009764993625008134251756828872712945073891684341752577244989148990689649338115924816881282805059711235395049383463010036703507) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f92dd96d4353b7d7
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-11390875303781767281315217165580057957321561980386166200416875538908955918801358716404204094048340113808583349031500282898413297629984802761957026209517 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-11390875303781767281315217165580057957321561980386166200416875538908955918801358716404204094048340113808583349031500282898413297629984802761957026209517 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanH0) - (((-q11EdgeS003G019082P05AtanDown) * q11EdgeS003G019082P05AtanP6) / (13 : Rat))) = q11EdgeS003G019082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-11390875303548946194638048009764993625008134251756828872712945073891684341752577244989148990689649338115924816881282805059711235395049383463010036703507 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-11390875303548946194638048009764993625008134251756828872712945073891684341752577244989148990689649338115924816881282805059711235395049383463010036703507 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G019082P05AtanDown * q11EdgeS003G019082P05AtanH0) + (((-q11EdgeS003G019082P05AtanDown) * q11EdgeS003G019082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G019082P05AtanUp - q11EdgeS003G019082P05AtanDown)) = q11EdgeS003G019082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ff9a433a66190850 : q11EdgeS003G019082P05AtanShifted.lo = N3.frac (4894357636429651213642572099590070989662786755894428046663294772626385854222410798066420509178806415928212833589015509045077442292330008305384629523512573985595291299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G019082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_11f5d97c5532f6de : q11EdgeS003G019082P05AtanShifted.hi = N3.frac (4894357636451854762759579155404939942573227027238496479242842143063168183712967754544190459087311798970774364181749457268008630177067176775312643900881490235561642333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G019082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P05AtanShifted_exact : atanS q11EdgeS003G019082P05AtanReduced = q11EdgeS003G019082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G019082P05AtanReduced q11EdgeS003G019082P05AtanRatio q11EdgeS003G019082P05AtanIndex q11EdgeS003G019082P05AtanSeries q11EdgeS003G019082P05AtanShifted
    q11EdgeS003G019082P05AtanIndex_exact q11EdgeS003G019082P05AtanRatio_exact q11EdgeS003G019082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G019082P05AtanSeries.lo = N3.frac (-11390875303781767281315217165580057957321561980386166200416875538908955918801358716404204094048340113808583349031500282898413297629984802761957026209517) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bc2db0013a572865
  have hBridge9 : q11EdgeS003G019082P05AtanSeries.hi = N3.frac (-11390875303548946194638048009764993625008134251756828872712945073891684341752577244989148990689649338115924816881282805059711235395049383463010036703507) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f92dd96d4353b7d7
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-11390875303781767281315217165580057957321561980386166200416875538908955918801358716404204094048340113808583349031500282898413297629984802761957026209517 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (4894357636429651213642572099590070989662786755894428046663294772626385854222410798066420509178806415928212833589015509045077442292330008305384629523512573985595291299 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G019082P05AtanSeries.lo) = N3.frac (4894357636429651213642572099590070989662786755894428046663294772626385854222410798066420509178806415928212833589015509045077442292330008305384629523512573985595291299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-11390875303548946194638048009764993625008134251756828872712945073891684341752577244989148990689649338115924816881282805059711235395049383463010036703507 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (4894357636451854762759579155404939942573227027238496479242842143063168183712967754544190459087311798970774364181749457268008630177067176775312643900881490235561642333 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G019082P05AtanSeries.hi) = N3.frac (4894357636451854762759579155404939942573227027238496479242842143063168183712967754544190459087311798970774364181749457268008630177067176775312643900881490235561642333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G019082P05AtanShifted.lo = N3.frac (4894357636429651213642572099590070989662786755894428046663294772626385854222410798066420509178806415928212833589015509045077442292330008305384629523512573985595291299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ff9a433a66190850
  have hBridge21 : q11EdgeS003G019082P05AtanShifted.hi = N3.frac (4894357636451854762759579155404939942573227027238496479242842143063168183712967754544190459087311798970774364181749457268008630177067176775312643900881490235561642333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_11f5d97c5532f6de
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (4894357636429651213642572099590070989662786755894428046663294772626385854222410798066420509178806415928212833589015509045077442292330008305384629523512573985595291299 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (4894357636429651213642572099590070989662786755894428046663294772626385854222410798066420509178806415928212833589015509045077442292330008305384629523512573985595291299 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G019082P05AtanSeries.lo) = q11EdgeS003G019082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (4894357636451854762759579155404939942573227027238496479242842143063168183712967754544190459087311798970774364181749457268008630177067176775312643900881490235561642333 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (4894357636451854762759579155404939942573227027238496479242842143063168183712967754544190459087311798970774364181749457268008630177067176775312643900881490235561642333 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G019082P05AtanSeries.hi) = q11EdgeS003G019082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G019082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_334f4e07ced3f675 : q11EdgeS003G019082P05AtanPositive.lo = N3.frac (33453570388311174603927309095411919291020436900230370554291377265423478154234449962648720893791972939673648104026611702179537533123162424632903666935683580684105905827) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G019082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_203e3db1471c36b7 : q11EdgeS003G019082P05AtanPositive.hi = N3.frac (33453570388333378153166381397276253408915759157005023341248047555423058769741023173680592293331673064346695041227414223181022891244326469255891971299574667777493993821) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G019082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P05AtanPositive_exact : atanP q11EdgeS003G019082P05AtanMagnitude = q11EdgeS003G019082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G019082P05AtanMagnitude q11EdgeS003G019082P05AtanReduced q11EdgeS003G019082P05AtanShifted q11EdgeS003G019082P05AtanPositive
    q11EdgeS003G019082P05AtanReduced_exact q11EdgeS003G019082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P05AtanMagnitude = N3.frac (945575978440145577653) (192151504087500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (192151504087500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192151504087499999999 rfl
  have hInt7 : (1 : Int) * 192151504087500000000 < (945575978440145577653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 753424474352645577652 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G019082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G019082P05AtanShifted.lo = N3.frac (4894357636429651213642572099590070989662786755894428046663294772626385854222410798066420509178806415928212833589015509045077442292330008305384629523512573985595291299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ff9a433a66190850
  have hBridge24 : q11EdgeS003G019082P05AtanShifted.hi = N3.frac (4894357636451854762759579155404939942573227027238496479242842143063168183712967754544190459087311798970774364181749457268008630177067176775312643900881490235561642333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_11f5d97c5532f6de
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (4894357636451854762759579155404939942573227027238496479242842143063168183712967754544190459087311798970774364181749457268008630177067176775312643900881490235561642333 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (33453570388311174603927309095411919291020436900230370554291377265423478154234449962648720893791972939673648104026611702179537533123162424632903666935683580684105905827 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082P05AtanShifted.hi) = N3.frac (33453570388311174603927309095411919291020436900230370554291377265423478154234449962648720893791972939673648104026611702179537533123162424632903666935683580684105905827) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (4894357636429651213642572099590070989662786755894428046663294772626385854222410798066420509178806415928212833589015509045077442292330008305384629523512573985595291299 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (33453570388333378153166381397276253408915759157005023341248047555423058769741023173680592293331673064346695041227414223181022891244326469255891971299574667777493993821 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082P05AtanShifted.lo) = N3.frac (33453570388333378153166381397276253408915759157005023341248047555423058769741023173680592293331673064346695041227414223181022891244326469255891971299574667777493993821) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G019082P05AtanPositive.lo = N3.frac (33453570388311174603927309095411919291020436900230370554291377265423478154234449962648720893791972939673648104026611702179537533123162424632903666935683580684105905827) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_334f4e07ced3f675
  have hBridge46 : q11EdgeS003G019082P05AtanPositive.hi = N3.frac (33453570388333378153166381397276253408915759157005023341248047555423058769741023173680592293331673064346695041227414223181022891244326469255891971299574667777493993821) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_203e3db1471c36b7
  have hInt47 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (33453570388311174603927309095411919291020436900230370554291377265423478154234449962648720893791972939673648104026611702179537533123162424632903666935683580684105905827 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (33453570388311174603927309095411919291020436900230370554291377265423478154234449962648720893791972939673648104026611702179537533123162424632903666935683580684105905827 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082P05AtanShifted.hi) = q11EdgeS003G019082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (33453570388333378153166381397276253408915759157005023341248047555423058769741023173680592293331673064346695041227414223181022891244326469255891971299574667777493993821 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (33453570388333378153166381397276253408915759157005023341248047555423058769741023173680592293331673064346695041227414223181022891244326469255891971299574667777493993821 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082P05AtanShifted.lo) = q11EdgeS003G019082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G019082P05AtanValue_exact : atanI q11EdgeS003G019082P05AtanArgument = q11EdgeS003G019082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G019082P05AtanArgument q11EdgeS003G019082P05AtanMagnitude q11EdgeS003G019082P05AtanPositive q11EdgeS003G019082P05AtanValue
    q11EdgeS003G019082P05AtanMagnitude_exact q11EdgeS003G019082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P05AtanArgument = N3.frac (945575978440145577653) (192151504087500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (192151504087500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192151504087499999999 rfl
  have hInt7 : (0 : Int) * 192151504087500000000 ≤ (945575978440145577653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 945575978440145577653 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G019082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082P05AtanPositive.lo = N3.frac (33453570388311174603927309095411919291020436900230370554291377265423478154234449962648720893791972939673648104026611702179537533123162424632903666935683580684105905827) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_334f4e07ced3f675
  have hBridge10 : q11EdgeS003G019082P05AtanPositive.hi = N3.frac (33453570388333378153166381397276253408915759157005023341248047555423058769741023173680592293331673064346695041227414223181022891244326469255891971299574667777493993821) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_203e3db1471c36b7
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1506677405035 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (33453570388311174603927309095411919291020436900230370554291377265423478154234449962648720893791972939673648104026611702179537533123162424632903666935683580684105905827 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17619986564640743021547037583335593034998777989151827315973438037845844256510055281194074557509294871060374120473201883571936424642841480822884977257516167019733450752 rfl
  have hInt13 : (33453570388311174603927309095411919291020436900230370554291377265423478154234449962648720893791972939673648104026611702179537533123162424632903666935683580684105905827 : Int) * 1099511627776 < ((1506677405035 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6793062645252289975429359502781277840425805923407829887229812872974445669728893044903006764104419684650459926812173347040121572661592687861462414742483832980266549247 rfl
  have hBridge14 : (rdn q11EdgeS003G019082P05AtanPositive.lo) = N3.frac (1506677405035) 1099511627776 := root129_rdn_cert (1506677405035 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1506677405037 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (33453570388333378153166381397276253408915759157005023341248047555423058769741023173680592293331673064346695041227414223181022891244326469255891971299574667777493993821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17619997921004662827579885982637587881954523480535661851147044039993852419639190078491934450067558030655168913055418474591258166684178072690550992486837324190995972095 rfl
  have hInt17 : (33453570388333378153166381397276253408915759157005023341248047555423058769741023173680592293331673064346695041227414223181022891244326469255891971299574667777493993821 : Int) * 1099511627776 ≤ (1506677405037 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6793051288888370169396511103479282993470060432023995352056206870826437506599758247605146871546156525055665134229956756020799830620256095993796399513162675809004027904 rfl
  have hBridge18 : (rup q11EdgeS003G019082P05AtanPositive.hi) = N3.frac (1506677405037) 1099511627776 := root129_rup_cert (1506677405037 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G019082P05AtanValue.lo = N3.frac (1506677405035) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G019082P05AtanValue.hi = N3.frac (1506677405037) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1506677405035 : Int) * 1099511627776 = (1506677405035 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G019082P05AtanPositive.lo) = q11EdgeS003G019082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1506677405037 : Int) * 1099511627776 = (1506677405037 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G019082P05AtanPositive.hi) = q11EdgeS003G019082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G019082P05 : EV := ⟨⟨((-249291007009 : Rat) / 549755813888), ((-498582014015 : Rat) / 1099511627776)⟩, ⟨((228924543661 : Rat) / 549755813888), ((457849087323 : Rat) / 1099511627776)⟩, ⟨((1506677405035 : Rat) / 1099511627776), ((1506677405037 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G019082P05AtU_exact : edge q11EdgeS003G019082P05U q11EdgeS003G019082Y = q11EdgeS003G019082P05 := by
  refine q11Edge082_exact q11EdgeS003G019082P05U q11EdgeS003G019082Y q11EdgeS003G019082P05LogArgument q11EdgeS003G019082P05AtanArgument q11EdgeS003G019082P05LogValue q11EdgeS003G019082P05AtanValue q11EdgeS003G019082P05
    q11EdgeS003G019082P05LogArgument_exact q11EdgeS003G019082P05AtanArgument_exact q11EdgeS003G019082P05LogValue_exact q11EdgeS003G019082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P05U = N3.frac (945575978440145577653) (636265140031071422500) := rfl
  have hBridge5 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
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
  have hInt17 : 0 < (636265140031071422500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 636265140031071422499 rfl
  have hInt18 : (0 : Int) * 636265140031071422500 ≤ (945575978440145577653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 945575978440145577653 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G019082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254506056012428569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254506056012428568 rfl
  have hInt22 : (0 : Int) * 254506056012428569 ≤ (76860601635000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76860601635000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G019082P05LogValue.lo = N3.frac (228924543661) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G019082P05LogValue.hi = N3.frac (457849087323) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (228924543661 : Int) * (549755813888 : Int) = (228924543661 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P05LogValue.lo) = N3.frac (228924543661) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (457849087323 : Int) * (1099511627776 : Int) = (457849087323 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P05LogValue.hi) = N3.frac (457849087323) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G019082P05AtanValue.lo = N3.frac (1506677405035) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G019082P05AtanValue.hi = N3.frac (1506677405037) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((228924543661 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-320831270227 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P05LogValue.lo) - (1 : Rat)) = N3.frac (-320831270227) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (636265140031071422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (349790459906343959485145415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (945575978440145577653 : Int) * (-320831270227 : Int) * (349790459906343959485145415680000 : Int) = (-303370342259090271769208655437231 : Int) * 636265140031071422500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P05LogValue.lo) - (1 : Rat))) = N3.frac (-303370342259090271769208655437231) (349790459906343959485145415680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76860601635000000 : Int) * (1506677405035 : Int) * (4372380748829299493564317696 : Int) = (1809439559700791847378515625 : Int) * 254506056012428569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G019082Y * q11EdgeS003G019082P05AtanValue.lo) = N3.frac (1809439559700791847378515625) (4372380748829299493564317696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (349790459906343959485145415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (349790459906343959485145415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-303370342259090271769208655437231 : Int) * 4372380748829299493564317696 + (1809439559700791847378515625 : Int) * 349790459906343959485145415680000) * (349790459906343959485145415680000 : Int) = (-158615177483026923978927405437231 : Int) * 349790459906343959485145415680000 * 4372380748829299493564317696 := rfl
  have hBridge57 : ((q11EdgeS003G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P05AtanValue.lo)) = N3.frac (-158615177483026923978927405437231) (349790459906343959485145415680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((457849087323 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-641662540453 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P05LogValue.hi) - (1 : Rat)) = N3.frac (-641662540453) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (636265140031071422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (699580919812687918970290831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (945575978440145577653 : Int) * (-641662540453 : Int) * (699580919812687918970290831360000 : Int) = (-606740684517234967559977165296809 : Int) * 636265140031071422500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P05LogValue.hi) - (1 : Rat))) = N3.frac (-606740684517234967559977165296809) (699580919812687918970290831360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (76860601635000000 : Int) * (1506677405037 : Int) * (4372380748829299493564317696 : Int) = (1809439559703193741179609375 : Int) * 254506056012428569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G019082Y * q11EdgeS003G019082P05AtanValue.hi) = N3.frac (1809439559703193741179609375) (4372380748829299493564317696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (699580919812687918970290831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4372380748829299493564317696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (699580919812687918970290831360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-606740684517234967559977165296809 : Int) * 4372380748829299493564317696 + (1809439559703193741179609375 : Int) * 699580919812687918970290831360000) * (699580919812687918970290831360000 : Int) = (-317230354964723968971239665296809 : Int) * 699580919812687918970290831360000 * 4372380748829299493564317696 := rfl
  have hBridge77 : ((q11EdgeS003G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P05AtanValue.hi)) = N3.frac (-317230354964723968971239665296809) (699580919812687918970290831360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (349790459906343959485145415680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-498582014018 : Int) * 349790459906343959485145415680000 ≤ (-158615177483026923978927405437231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45375179447717428508027198111744 rfl
  have hInt80 : (-158615177483026923978927405437231 : Int) * 1099511627776 < ((-498582014018 : Int)+1) * 349790459906343959485145415680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304415280458626530977118217568255 rfl
  have hBridge81 : (rdn ((q11EdgeS003G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P05AtanValue.lo))) = N3.frac (-498582014018) 1099511627776 := root129_rdn_cert (-498582014018 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (699580919812687918970290831360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-498582014015 : Int)-1) * 699580919812687918970290831360000 < (-317230354964723968971239665296809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153805928588375049615930573193215 rfl
  have hInt84 : (-317230354964723968971239665296809 : Int) * 1099511627776 ≤ (-498582014015 : Int) * 699580919812687918970290831360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 545774991224312869354360258166784 rfl
  have hBridge85 : (rup ((q11EdgeS003G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P05AtanValue.hi))) = N3.frac (-498582014015) 1099511627776 := root129_rup_cert (-498582014015 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G019082P05.g.lo = N3.frac (-249291007009) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-498582014018 : Int) * 549755813888 = (-249291007009 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P05AtanValue.lo))) = q11EdgeS003G019082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G019082P05.g.hi = N3.frac (-498582014015) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-498582014015 : Int) * 1099511627776 = (-498582014015 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G019082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P05AtanValue.hi))) = q11EdgeS003G019082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G019082P05.l.lo = N3.frac (228924543661) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (228924543661 : Int) * 549755813888 = (228924543661 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P05LogValue.lo) = q11EdgeS003G019082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G019082P05.l.hi = N3.frac (457849087323) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (457849087323 : Int) * 1099511627776 = (457849087323 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P05LogValue.hi) = q11EdgeS003G019082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G019082P05.a.lo = N3.frac (1506677405035) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1506677405035 : Int) * 1099511627776 = (1506677405035 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G019082P05AtanValue.lo = q11EdgeS003G019082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G019082P05.a.hi = N3.frac (1506677405037) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1506677405037 : Int) * 1099511627776 = (1506677405037 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G019082P05AtanValue.hi = q11EdgeS003G019082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G019082P05_exact : edge (q11EdgeS003G019082X - pinnedEdge 5) q11EdgeS003G019082Y = q11EdgeS003G019082P05 := by
  rw [q11EdgeS003G019082P05U_exact]
  exact q11EdgeS003G019082P05AtU_exact

end Li2Lean.P0.Q11Data
end
