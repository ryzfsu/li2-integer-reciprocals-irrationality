/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G022.Coordinates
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
def q11EdgeS003G022082P03U : Rat := ((2206758280675670678151 : Rat) / 1275789111615491901250)
def q11EdgeS003G022082P03LogArgument : Rat := ((5038832959609143476763805795873032228778801 : Rat) / 1627637857316646052425704858004339751562500)
def q11EdgeS003G022082P03AtanArgument : Rat := ((2206758280675670678151 : Rat) / 411157938362500000000)
theorem q11EdgeS003G022082P03U_exact : q11EdgeS003G022082X - pinnedEdge 3 = q11EdgeS003G022082P03U := by
  have hBridge1 : q11EdgeS003G022082X = N3.frac (12016505901741412465729) (5103156446461967605000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5103156446461967605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1275789111615491901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12016505901741412465729 : Int) * 32 - (20 : Int) * 5103156446461967605000) * (1275789111615491901250 : Int) = (2206758280675670678151 : Int) * 5103156446461967605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G022082X - pinnedEdge 3) = N3.frac (2206758280675670678151) (1275789111615491901250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G022082P03U = N3.frac (2206758280675670678151) (1275789111615491901250) := rfl
  have hInt9 : (1275789111615491901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1275789111615491901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2206758280675670678151 : Int) * 1275789111615491901250 = (2206758280675670678151 : Int) * 1275789111615491901250 := rfl
  have hBridge12 : (q11EdgeS003G022082X - pinnedEdge 3) = q11EdgeS003G022082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G022082P03LogArgument_exact : q11EdgeS003G022082P03U ^ 2 + q11EdgeS003G022082Y ^ 2 = q11EdgeS003G022082P03LogArgument := by
  have hBridge1 : q11EdgeS003G022082P03U = N3.frac (2206758280675670678151) (1275789111615491901250) := rfl
  have hInt2 : (1275789111615491901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1275789111615491901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1627637857316646052425704858004339751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2206758280675670678151 : Int) * (2206758280675670678151 : Int) * (1627637857316646052425704858004339751562500 : Int) = (4869782109330642127582399545873032228778801 : Int) * 1275789111615491901250 * 1275789111615491901250 := rfl
  have hBridge6 : (q11EdgeS003G022082P03U * q11EdgeS003G022082P03U) = N3.frac (4869782109330642127582399545873032228778801) (1627637857316646052425704858004339751562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P03U ^ 2) = (q11EdgeS003G022082P03U * q11EdgeS003G022082P03U) := pow_two q11EdgeS003G022082P03U
  have hBridge8 : (q11EdgeS003G022082P03U ^ 2) = N3.frac (4869782109330642127582399545873032228778801) (1627637857316646052425704858004339751562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
  have hInt10 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1041688228682653473552451109122777441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (328926350690000000 : Int) * (328926350690000000 : Int) * (1041688228682653473552451109122777441 : Int) = (108192544178240863476100000000000000 : Int) * 1020631289292393521 * 1020631289292393521 := rfl
  have hBridge14 : (q11EdgeS003G022082Y * q11EdgeS003G022082Y) = N3.frac (108192544178240863476100000000000000) (1041688228682653473552451109122777441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G022082Y ^ 2) = (q11EdgeS003G022082Y * q11EdgeS003G022082Y) := pow_two q11EdgeS003G022082Y
  have hBridge16 : (q11EdgeS003G022082Y ^ 2) = N3.frac (108192544178240863476100000000000000) (1041688228682653473552451109122777441) := hBridge15.trans hBridge14
  have hInt17 : (1627637857316646052425704858004339751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1041688228682653473552451109122777441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1627637857316646052425704858004339751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4869782109330642127582399545873032228778801 : Int) * 1041688228682653473552451109122777441 + (108192544178240863476100000000000000 : Int) * 1627637857316646052425704858004339751562500) * (1627637857316646052425704858004339751562500 : Int) = (5038832959609143476763805795873032228778801 : Int) * 1627637857316646052425704858004339751562500 * 1041688228682653473552451109122777441 := rfl
  have hBridge21 : ((q11EdgeS003G022082P03U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = N3.frac (5038832959609143476763805795873032228778801) (1627637857316646052425704858004339751562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G022082P03LogArgument = N3.frac (5038832959609143476763805795873032228778801) (1627637857316646052425704858004339751562500) := rfl
  have hInt23 : (1627637857316646052425704858004339751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1627637857316646052425704858004339751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5038832959609143476763805795873032228778801 : Int) * 1627637857316646052425704858004339751562500 = (5038832959609143476763805795873032228778801 : Int) * 1627637857316646052425704858004339751562500 := rfl
  have hBridge26 : ((q11EdgeS003G022082P03U ^ 2) + (q11EdgeS003G022082Y ^ 2)) = q11EdgeS003G022082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G022082P03AtanArgument_exact : q11EdgeS003G022082P03U / q11EdgeS003G022082Y = q11EdgeS003G022082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G022082P03U = N3.frac (2206758280675670678151) (1275789111615491901250) := rfl
  have hBridge2 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
  have hInt3 : (1275789111615491901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (411157938362500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (328926350690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2206758280675670678151 : Int) * 1020631289292393521 * (411157938362500000000 : Int) = (2206758280675670678151 : Int) * 1275789111615491901250 * (328926350690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G022082P03U / q11EdgeS003G022082Y) = N3.frac (2206758280675670678151) (411157938362500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G022082P03AtanArgument = N3.frac (2206758280675670678151) (411157938362500000000) := rfl
  have hInt10 : (411157938362500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (411157938362500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2206758280675670678151 : Int) * 411157938362500000000 = (2206758280675670678151 : Int) * 411157938362500000000 := rfl
  have hBridge13 : (q11EdgeS003G022082P03U / q11EdgeS003G022082Y) = q11EdgeS003G022082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G022082P03LogK : Int := 2
def q11EdgeS003G022082P03LogDown : Rat := ((212741404845 : Rat) / 274877906944)
def q11EdgeS003G022082P03LogUp : Rat := ((850965619381 : Rat) / 1099511627776)
def q11EdgeS003G022082P03LogY : Rat := ((-62136502099 : Rat) / 487619311789)
theorem q11EdgeS003G022082P03LogK_exact : logRed q11EdgeS003G022082P03LogArgument = q11EdgeS003G022082P03LogK := by
  have hBridge1 : q11EdgeS003G022082P03LogArgument = N3.frac (5038832959609143476763805795873032228778801) (1627637857316646052425704858004339751562500) := rfl
  have hInt2 : (1627637857316646052425704858004339751562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (739899496729063980595850871602065584911201 : Int) * 5038832959609143476763805795873032228778801 + (-2290577080249936113584449998138979891725604 : Int) * 1627637857316646052425704858004339751562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G022082P03LogArgument.num = (5038832959609143476763805795873032228778801 : Int) ∧ q11EdgeS003G022082P03LogArgument.den = (1627637857316646052425704858004339751562500 : Nat) := N3.canonical hInt2 (739899496729063980595850871602065584911201) (-2290577080249936113584449998138979891725604) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 5038832959609143476763805795873032228778801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5038832959609143476763805795873032228778801 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5038832959609143476763805795873032228778801 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1627637857316646052425704858004339751562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1627637857316646052425704858004339751562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1627637857316646052425704858004339751562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1627637857316646052425704858004339751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3255275714633292104851409716008679503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5038832959609143476763805795873032228778801 : Int) * 1 * (3255275714633292104851409716008679503125000 : Int) = (5038832959609143476763805795873032228778801 : Int) * 1627637857316646052425704858004339751562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G022082P03LogArgument / pow2z (1 : Int)) = N3.frac (5038832959609143476763805795873032228778801) (3255275714633292104851409716008679503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3255275714633292104851409716008679503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3255275714633292104851409716008679503124999 rfl
  have hInt41 : (4 : Int) * 3255275714633292104851409716008679503125000 < (5038832959609143476763805795873032228778801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095396020294262010885778523584378673836402 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G022082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G022082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G022082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5038832959609143476763805795873032228778801 : Int) - (Nat.log2 1627637857316646052425704858004339751562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G022082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G022082P03LogDown_exact : rdn (q11EdgeS003G022082P03LogArgument / pow2z q11EdgeS003G022082P03LogK) = q11EdgeS003G022082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G022082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G022082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G022082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P03LogArgument = N3.frac (5038832959609143476763805795873032228778801) (1627637857316646052425704858004339751562500) := rfl
  have hInt10 : (1627637857316646052425704858004339751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6510551429266584209702819432017359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5038832959609143476763805795873032228778801 : Int) * 1 * (6510551429266584209702819432017359006250000 : Int) = (5038832959609143476763805795873032228778801 : Int) * 1627637857316646052425704858004339751562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P03LogArgument / pow2z q11EdgeS003G022082P03LogK) = N3.frac (5038832959609143476763805795873032228778801) (6510551429266584209702819432017359006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6510551429266584209702819432017359006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (850965619380 : Int) * 6510551429266584209702819432017359006250000 ≤ (5038832959609143476763805795873032228778801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25913723016599602149139220136179026576576 rfl
  have hInt18 : (5038832959609143476763805795873032228778801 : Int) * 1099511627776 < ((850965619380 : Int)+1) * 6510551429266584209702819432017359006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6484637706249984607553680211881179979673423 rfl
  have hBridge19 : (rdn (q11EdgeS003G022082P03LogArgument / pow2z q11EdgeS003G022082P03LogK)) = N3.frac (850965619380) 1099511627776 := root129_rdn_cert (850965619380 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G022082P03LogDown = N3.frac (212741404845) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (850965619380 : Int) * 274877906944 = (212741404845 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G022082P03LogArgument / pow2z q11EdgeS003G022082P03LogK)) = q11EdgeS003G022082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G022082P03LogUp_exact : rup (q11EdgeS003G022082P03LogArgument / pow2z q11EdgeS003G022082P03LogK) = q11EdgeS003G022082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G022082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G022082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G022082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P03LogArgument = N3.frac (5038832959609143476763805795873032228778801) (1627637857316646052425704858004339751562500) := rfl
  have hInt10 : (1627637857316646052425704858004339751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6510551429266584209702819432017359006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5038832959609143476763805795873032228778801 : Int) * 1 * (6510551429266584209702819432017359006250000 : Int) = (5038832959609143476763805795873032228778801 : Int) * 1627637857316646052425704858004339751562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P03LogArgument / pow2z q11EdgeS003G022082P03LogK) = N3.frac (5038832959609143476763805795873032228778801) (6510551429266584209702819432017359006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6510551429266584209702819432017359006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((850965619381 : Int)-1) * 6510551429266584209702819432017359006250000 < (5038832959609143476763805795873032228778801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25913723016599602149139220136179026576575 rfl
  have hInt18 : (5038832959609143476763805795873032228778801 : Int) * 1099511627776 ≤ (850965619381 : Int) * 6510551429266584209702819432017359006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6484637706249984607553680211881179979673424 rfl
  have hBridge19 : (rup (q11EdgeS003G022082P03LogArgument / pow2z q11EdgeS003G022082P03LogK)) = N3.frac (850965619381) 1099511627776 := root129_rup_cert (850965619381 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G022082P03LogUp = N3.frac (850965619381) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (850965619381 : Int) * 1099511627776 = (850965619381 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G022082P03LogArgument / pow2z q11EdgeS003G022082P03LogK)) = q11EdgeS003G022082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G022082P03LogY_exact : logCoordinate q11EdgeS003G022082P03LogDown = q11EdgeS003G022082P03LogY := by
  have hBridge1 : q11EdgeS003G022082P03LogDown = N3.frac (212741404845) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((212741404845 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-62136502099 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G022082P03LogDown - (1 : Rat)) = N3.frac (-62136502099) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((212741404845 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (487619311789 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G022082P03LogDown + (1 : Rat)) = N3.frac (487619311789) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-62136502099 : Int) * 274877906944 * (487619311789 : Int) = (-62136502099 : Int) * 274877906944 * (487619311789 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G022082P03LogDown - (1 : Rat)) / (q11EdgeS003G022082P03LogDown + (1 : Rat))) = N3.frac (-62136502099) (487619311789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G022082P03LogDown = ((q11EdgeS003G022082P03LogDown - (1 : Rat)) / (q11EdgeS003G022082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G022082P03LogDown = N3.frac (-62136502099) (487619311789) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G022082P03LogY = N3.frac (-62136502099) (487619311789) := rfl
  have hInt23 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-62136502099 : Int) * 487619311789 = (-62136502099 : Int) * 487619311789 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G022082P03LogDown = q11EdgeS003G022082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G022082P03LogH0 : Rat := ((378252289286300813940756933298454024078403706597682311905119004308785506587327854542488552318468718916478653598247126484 : Rat) / 376195997670747577219162151959496671082123368547946345304573570812417277044406406171648925086134972037657555746959867495)
def q11EdgeS003G022082P03LogH1 : Rat := ((532587662473144191718407252916702342608483963978290972267264187740680935462713517616568312482789 : Rat) / 1582167198334405198041060270275351391047108921593812676774424711400507238940562666389239603558095)
def q11EdgeS003G022082P03LogH2 : Rat := ((1346457021691153891244741033039848523559557814685066885996366984331864224 : Rat) / 6654119286181842824713985225610169569471357844006551956753169748849576695)
def q11EdgeS003G022082P03LogH3 : Rat := ((5668672007160419283619055379550341887309657142239 : Rat) / 39179313621145022850685223373402152575199152388613)
def q11EdgeS003G022082P03LogH4 : Rat := ((2650247029563249220837940 : Rat) / 23539486729728221443671579)
def q11EdgeS003G022082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082P03LogP1 : Rat := ((3860944893099031405801 : Rat) / 237772593229577994380521)
def q11EdgeS003G022082P03LogP2 : Rat := ((14906895467547491049957770267920922336451601 : Rat) / 56535806091118359091897869225688531854544231441)
def q11EdgeS003G022082P03LogP3 : Rat := ((57554701927388583618577444194004310334088045975103036553027137401 : Rat) / 13442665224609783484270677223454888019134056250518286781319534846160761)
def q11EdgeS003G022082P03LogP4 : Rat := ((222215532480387931790976858746379407082706237147761485292426023394470409791923815463201 : Rat) / 3196297370372535753618303576313841194034563477967298336918029720001024725132449831089372936481)
def q11EdgeS003G022082P03LogP5 : Rat := ((857961925297435724479555039605111292025055630137213847962140575053931787800295966609311101724105497013429001 : Rat) / 759991914486358741856893236281811456731562360702921909706209233964479347564457386205351363810373680884156678276686601)
def q11EdgeS003G022082P03LogP6 : Rat := ((3312543713950547142011030717931416424295818566373473394706023300491616595850685832506942755467078847427119736047513573944533034801 : Rat) / 180705248340933200652721803327021087872044051531376105730389320786315117646507547141723382487361637627776758368382584572311663198781456099121)
theorem q11EdgeS003G022082P03LogH6_exact : hsum (q11EdgeS003G022082P03LogY ^ 2) 6 0 = q11EdgeS003G022082P03LogH6 := by
  have hBridge1 : q11EdgeS003G022082P03LogY = N3.frac (-62136502099) (487619311789) := rfl
  have hInt2 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62136502099 : Int) * (-62136502099 : Int) * (237772593229577994380521 : Int) = (3860944893099031405801 : Int) * 487619311789 * 487619311789 := rfl
  have hBridge6 : (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogY) = N3.frac (3860944893099031405801) (237772593229577994380521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P03LogY ^ 2) = (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogY) := pow_two q11EdgeS003G022082P03LogY
  have hBridge8 : (q11EdgeS003G022082P03LogY ^ 2) = N3.frac (3860944893099031405801) (237772593229577994380521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G022082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G022082P03LogH5_exact : hsum (q11EdgeS003G022082P03LogY ^ 2) 5 1 = q11EdgeS003G022082P03LogH5 := by
  have hBridge1 : q11EdgeS003G022082P03LogY = N3.frac (-62136502099) (487619311789) := rfl
  have hInt2 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62136502099 : Int) * (-62136502099 : Int) * (237772593229577994380521 : Int) = (3860944893099031405801 : Int) * 487619311789 * 487619311789 := rfl
  have hBridge6 : (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogY) = N3.frac (3860944893099031405801) (237772593229577994380521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P03LogY ^ 2) = (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogY) := pow_two q11EdgeS003G022082P03LogY
  have hBridge8 : (q11EdgeS003G022082P03LogY ^ 2) = N3.frac (3860944893099031405801) (237772593229577994380521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3860944893099031405801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 237772593229577994380521 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G022082P03LogY ^ 2) * q11EdgeS003G022082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082P03LogY ^ 2) * q11EdgeS003G022082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G022082P03LogY ^ 2) * q11EdgeS003G022082P03LogH6)) = q11EdgeS003G022082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P03LogY ^ 2) 5 0 q11EdgeS003G022082P03LogH6 q11EdgeS003G022082P03LogH5 q11EdgeS003G022082P03LogH6_exact hBridge32
theorem q11EdgeS003G022082P03LogH4_exact : hsum (q11EdgeS003G022082P03LogY ^ 2) 4 2 = q11EdgeS003G022082P03LogH4 := by
  have hBridge1 : q11EdgeS003G022082P03LogY = N3.frac (-62136502099) (487619311789) := rfl
  have hInt2 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62136502099 : Int) * (-62136502099 : Int) * (237772593229577994380521 : Int) = (3860944893099031405801 : Int) * 487619311789 * 487619311789 := rfl
  have hBridge6 : (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogY) = N3.frac (3860944893099031405801) (237772593229577994380521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P03LogY ^ 2) = (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogY) := pow_two q11EdgeS003G022082P03LogY
  have hBridge8 : (q11EdgeS003G022082P03LogY ^ 2) = N3.frac (3860944893099031405801) (237772593229577994380521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P03LogH4 = N3.frac (2650247029563249220837940) (23539486729728221443671579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2615498525525357938185731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3860944893099031405801 : Int) * (1 : Int) * (2615498525525357938185731 : Int) = (3860944893099031405801 : Int) * 237772593229577994380521 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G022082P03LogY ^ 2) * q11EdgeS003G022082P03LogH5) = N3.frac (3860944893099031405801) (2615498525525357938185731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2615498525525357938185731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23539486729728221443671579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2615498525525357938185731 + (3860944893099031405801 : Int) * 9) * (23539486729728221443671579 : Int) = (2650247029563249220837940 : Int) * 9 * 2615498525525357938185731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082P03LogY ^ 2) * q11EdgeS003G022082P03LogH5)) = N3.frac (2650247029563249220837940) (23539486729728221443671579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23539486729728221443671579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23539486729728221443671579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2650247029563249220837940 : Int) * 23539486729728221443671579 = (2650247029563249220837940 : Int) * 23539486729728221443671579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G022082P03LogY ^ 2) * q11EdgeS003G022082P03LogH5)) = q11EdgeS003G022082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P03LogY ^ 2) 4 1 q11EdgeS003G022082P03LogH5 q11EdgeS003G022082P03LogH4 q11EdgeS003G022082P03LogH5_exact hBridge32
theorem q11EdgeS003G022082P03LogH3_exact : hsum (q11EdgeS003G022082P03LogY ^ 2) 3 3 = q11EdgeS003G022082P03LogH3 := by
  have hBridge1 : q11EdgeS003G022082P03LogY = N3.frac (-62136502099) (487619311789) := rfl
  have hInt2 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62136502099 : Int) * (-62136502099 : Int) * (237772593229577994380521 : Int) = (3860944893099031405801 : Int) * 487619311789 * 487619311789 := rfl
  have hBridge6 : (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogY) = N3.frac (3860944893099031405801) (237772593229577994380521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P03LogY ^ 2) = (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogY) := pow_two q11EdgeS003G022082P03LogY
  have hBridge8 : (q11EdgeS003G022082P03LogY ^ 2) = N3.frac (3860944893099031405801) (237772593229577994380521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P03LogH3 = N3.frac (5668672007160419283619055379550341887309657142239) (39179313621145022850685223373402152575199152388613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P03LogH4 = N3.frac (2650247029563249220837940) (23539486729728221443671579) := rfl
  have hInt19 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23539486729728221443671579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5597044803020717550097889053343164653599878912659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3860944893099031405801 : Int) * (2650247029563249220837940 : Int) * (5597044803020717550097889053343164653599878912659 : Int) = (10232457734243104788738046601025319101396889940 : Int) * 237772593229577994380521 * 23539486729728221443671579 := rfl
  have hBridge23 : ((q11EdgeS003G022082P03LogY ^ 2) * q11EdgeS003G022082P03LogH4) = N3.frac (10232457734243104788738046601025319101396889940) (5597044803020717550097889053343164653599878912659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5597044803020717550097889053343164653599878912659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39179313621145022850685223373402152575199152388613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5597044803020717550097889053343164653599878912659 + (10232457734243104788738046601025319101396889940 : Int) * 7) * (39179313621145022850685223373402152575199152388613 : Int) = (5668672007160419283619055379550341887309657142239 : Int) * 7 * 5597044803020717550097889053343164653599878912659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082P03LogY ^ 2) * q11EdgeS003G022082P03LogH4)) = N3.frac (5668672007160419283619055379550341887309657142239) (39179313621145022850685223373402152575199152388613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39179313621145022850685223373402152575199152388613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39179313621145022850685223373402152575199152388613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5668672007160419283619055379550341887309657142239 : Int) * 39179313621145022850685223373402152575199152388613 = (5668672007160419283619055379550341887309657142239 : Int) * 39179313621145022850685223373402152575199152388613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G022082P03LogY ^ 2) * q11EdgeS003G022082P03LogH4)) = q11EdgeS003G022082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P03LogY ^ 2) 3 2 q11EdgeS003G022082P03LogH4 q11EdgeS003G022082P03LogH3 q11EdgeS003G022082P03LogH4_exact hBridge32
theorem q11EdgeS003G022082P03LogH2_exact : hsum (q11EdgeS003G022082P03LogY ^ 2) 2 4 = q11EdgeS003G022082P03LogH2 := by
  have hBridge1 : q11EdgeS003G022082P03LogY = N3.frac (-62136502099) (487619311789) := rfl
  have hInt2 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62136502099 : Int) * (-62136502099 : Int) * (237772593229577994380521 : Int) = (3860944893099031405801 : Int) * 487619311789 * 487619311789 := rfl
  have hBridge6 : (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogY) = N3.frac (3860944893099031405801) (237772593229577994380521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P03LogY ^ 2) = (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogY) := pow_two q11EdgeS003G022082P03LogY
  have hBridge8 : (q11EdgeS003G022082P03LogY ^ 2) = N3.frac (3860944893099031405801) (237772593229577994380521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P03LogH2 = N3.frac (1346457021691153891244741033039848523559557814685066885996366984331864224) (6654119286181842824713985225610169569471357844006551956753169748849576695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P03LogH3 = N3.frac (5668672007160419283619055379550341887309657142239) (39179313621145022850685223373402152575199152388613) := rfl
  have hInt19 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39179313621145022850685223373402152575199152388613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1330823857236368564942797045122033913894271568801310391350633949769915339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3860944893099031405801 : Int) * (5668672007160419283619055379550341887309657142239 : Int) * (1330823857236368564942797045122033913894271568801310391350633949769915339 : Int) = (3126632890957065260388797583562921933057249176751298929146606912389777 : Int) * 237772593229577994380521 * 39179313621145022850685223373402152575199152388613 := rfl
  have hBridge23 : ((q11EdgeS003G022082P03LogY ^ 2) * q11EdgeS003G022082P03LogH3) = N3.frac (3126632890957065260388797583562921933057249176751298929146606912389777) (1330823857236368564942797045122033913894271568801310391350633949769915339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1330823857236368564942797045122033913894271568801310391350633949769915339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6654119286181842824713985225610169569471357844006551956753169748849576695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1330823857236368564942797045122033913894271568801310391350633949769915339 + (3126632890957065260388797583562921933057249176751298929146606912389777 : Int) * 5) * (6654119286181842824713985225610169569471357844006551956753169748849576695 : Int) = (1346457021691153891244741033039848523559557814685066885996366984331864224 : Int) * 5 * 1330823857236368564942797045122033913894271568801310391350633949769915339 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082P03LogY ^ 2) * q11EdgeS003G022082P03LogH3)) = N3.frac (1346457021691153891244741033039848523559557814685066885996366984331864224) (6654119286181842824713985225610169569471357844006551956753169748849576695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6654119286181842824713985225610169569471357844006551956753169748849576695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6654119286181842824713985225610169569471357844006551956753169748849576695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1346457021691153891244741033039848523559557814685066885996366984331864224 : Int) * 6654119286181842824713985225610169569471357844006551956753169748849576695 = (1346457021691153891244741033039848523559557814685066885996366984331864224 : Int) * 6654119286181842824713985225610169569471357844006551956753169748849576695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G022082P03LogY ^ 2) * q11EdgeS003G022082P03LogH3)) = q11EdgeS003G022082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P03LogY ^ 2) 2 3 q11EdgeS003G022082P03LogH3 q11EdgeS003G022082P03LogH2 q11EdgeS003G022082P03LogH3_exact hBridge32
theorem q11EdgeS003G022082P03LogH1_exact : hsum (q11EdgeS003G022082P03LogY ^ 2) 1 5 = q11EdgeS003G022082P03LogH1 := by
  have hBridge1 : q11EdgeS003G022082P03LogY = N3.frac (-62136502099) (487619311789) := rfl
  have hInt2 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62136502099 : Int) * (-62136502099 : Int) * (237772593229577994380521 : Int) = (3860944893099031405801 : Int) * 487619311789 * 487619311789 := rfl
  have hBridge6 : (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogY) = N3.frac (3860944893099031405801) (237772593229577994380521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P03LogY ^ 2) = (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogY) := pow_two q11EdgeS003G022082P03LogY
  have hBridge8 : (q11EdgeS003G022082P03LogY ^ 2) = N3.frac (3860944893099031405801) (237772593229577994380521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P03LogH1 = N3.frac (532587662473144191718407252916702342608483963978290972267264187740680935462713517616568312482789) (1582167198334405198041060270275351391047108921593812676774424711400507238940562666389239603558095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P03LogH2 = N3.frac (1346457021691153891244741033039848523559557814685066885996366984331864224) (6654119286181842824713985225610169569471357844006551956753169748849576695) := rfl
  have hInt19 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6654119286181842824713985225610169569471357844006551956753169748849576695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1582167198334405198041060270275351391047108921593812676774424711400507238940562666389239603558095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3860944893099031405801 : Int) * (1346457021691153891244741033039848523559557814685066885996366984331864224 : Int) * (1582167198334405198041060270275351391047108921593812676774424711400507238940562666389239603558095 : Int) = (5198596361675792371387162824918545592780990113686746675789283940511855815859295486821777963424 : Int) * 237772593229577994380521 * 6654119286181842824713985225610169569471357844006551956753169748849576695 := rfl
  have hBridge23 : ((q11EdgeS003G022082P03LogY ^ 2) * q11EdgeS003G022082P03LogH2) = N3.frac (5198596361675792371387162824918545592780990113686746675789283940511855815859295486821777963424) (1582167198334405198041060270275351391047108921593812676774424711400507238940562666389239603558095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1582167198334405198041060270275351391047108921593812676774424711400507238940562666389239603558095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1582167198334405198041060270275351391047108921593812676774424711400507238940562666389239603558095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1582167198334405198041060270275351391047108921593812676774424711400507238940562666389239603558095 + (5198596361675792371387162824918545592780990113686746675789283940511855815859295486821777963424 : Int) * 3) * (1582167198334405198041060270275351391047108921593812676774424711400507238940562666389239603558095 : Int) = (532587662473144191718407252916702342608483963978290972267264187740680935462713517616568312482789 : Int) * 3 * 1582167198334405198041060270275351391047108921593812676774424711400507238940562666389239603558095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082P03LogY ^ 2) * q11EdgeS003G022082P03LogH2)) = N3.frac (532587662473144191718407252916702342608483963978290972267264187740680935462713517616568312482789) (1582167198334405198041060270275351391047108921593812676774424711400507238940562666389239603558095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1582167198334405198041060270275351391047108921593812676774424711400507238940562666389239603558095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1582167198334405198041060270275351391047108921593812676774424711400507238940562666389239603558095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (532587662473144191718407252916702342608483963978290972267264187740680935462713517616568312482789 : Int) * 1582167198334405198041060270275351391047108921593812676774424711400507238940562666389239603558095 = (532587662473144191718407252916702342608483963978290972267264187740680935462713517616568312482789 : Int) * 1582167198334405198041060270275351391047108921593812676774424711400507238940562666389239603558095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G022082P03LogY ^ 2) * q11EdgeS003G022082P03LogH2)) = q11EdgeS003G022082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P03LogY ^ 2) 1 4 q11EdgeS003G022082P03LogH2 q11EdgeS003G022082P03LogH1 q11EdgeS003G022082P03LogH2_exact hBridge32
theorem q11EdgeS003G022082P03LogH0_exact : hsum (q11EdgeS003G022082P03LogY ^ 2) 0 6 = q11EdgeS003G022082P03LogH0 := by
  have hBridge1 : q11EdgeS003G022082P03LogY = N3.frac (-62136502099) (487619311789) := rfl
  have hInt2 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62136502099 : Int) * (-62136502099 : Int) * (237772593229577994380521 : Int) = (3860944893099031405801 : Int) * 487619311789 * 487619311789 := rfl
  have hBridge6 : (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogY) = N3.frac (3860944893099031405801) (237772593229577994380521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P03LogY ^ 2) = (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogY) := pow_two q11EdgeS003G022082P03LogY
  have hBridge8 : (q11EdgeS003G022082P03LogY ^ 2) = N3.frac (3860944893099031405801) (237772593229577994380521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G022082P03LogH0 = N3.frac (378252289286300813940756933298454024078403706597682311905119004308785506587327854542488552318468718916478653598247126484) (376195997670747577219162151959496671082123368547946345304573570812417277044406406171648925086134972037657555746959867495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G022082P03LogH1 = N3.frac (532587662473144191718407252916702342608483963978290972267264187740680935462713517616568312482789) (1582167198334405198041060270275351391047108921593812676774424711400507238940562666389239603558095) := rfl
  have hInt19 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1582167198334405198041060270275351391047108921593812676774424711400507238940562666389239603558095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (376195997670747577219162151959496671082123368547946345304573570812417277044406406171648925086134972037657555746959867495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3860944893099031405801 : Int) * (532587662473144191718407252916702342608483963978290972267264187740680935462713517616568312482789 : Int) * (376195997670747577219162151959496671082123368547946345304573570812417277044406406171648925086134972037657555746959867495 : Int) = (2056291615553236721594781338957352996280338049735966600545433496368229542921448370839627232333746878821097851287258989 : Int) * 237772593229577994380521 * 1582167198334405198041060270275351391047108921593812676774424711400507238940562666389239603558095 := rfl
  have hBridge23 : ((q11EdgeS003G022082P03LogY ^ 2) * q11EdgeS003G022082P03LogH1) = N3.frac (2056291615553236721594781338957352996280338049735966600545433496368229542921448370839627232333746878821097851287258989) (376195997670747577219162151959496671082123368547946345304573570812417277044406406171648925086134972037657555746959867495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (376195997670747577219162151959496671082123368547946345304573570812417277044406406171648925086134972037657555746959867495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (376195997670747577219162151959496671082123368547946345304573570812417277044406406171648925086134972037657555746959867495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 376195997670747577219162151959496671082123368547946345304573570812417277044406406171648925086134972037657555746959867495 + (2056291615553236721594781338957352996280338049735966600545433496368229542921448370839627232333746878821097851287258989 : Int) * 1) * (376195997670747577219162151959496671082123368547946345304573570812417277044406406171648925086134972037657555746959867495 : Int) = (378252289286300813940756933298454024078403706597682311905119004308785506587327854542488552318468718916478653598247126484 : Int) * 1 * 376195997670747577219162151959496671082123368547946345304573570812417277044406406171648925086134972037657555746959867495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082P03LogY ^ 2) * q11EdgeS003G022082P03LogH1)) = N3.frac (378252289286300813940756933298454024078403706597682311905119004308785506587327854542488552318468718916478653598247126484) (376195997670747577219162151959496671082123368547946345304573570812417277044406406171648925086134972037657555746959867495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (376195997670747577219162151959496671082123368547946345304573570812417277044406406171648925086134972037657555746959867495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (376195997670747577219162151959496671082123368547946345304573570812417277044406406171648925086134972037657555746959867495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (378252289286300813940756933298454024078403706597682311905119004308785506587327854542488552318468718916478653598247126484 : Int) * 376195997670747577219162151959496671082123368547946345304573570812417277044406406171648925086134972037657555746959867495 = (378252289286300813940756933298454024078403706597682311905119004308785506587327854542488552318468718916478653598247126484 : Int) * 376195997670747577219162151959496671082123368547946345304573570812417277044406406171648925086134972037657555746959867495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G022082P03LogY ^ 2) * q11EdgeS003G022082P03LogH1)) = q11EdgeS003G022082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G022082P03LogY ^ 2) 0 5 q11EdgeS003G022082P03LogH1 q11EdgeS003G022082P03LogH0 q11EdgeS003G022082P03LogH1_exact hBridge32
theorem q11EdgeS003G022082P03LogP0_exact : (q11EdgeS003G022082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G022082P03LogP0 := by
  have hBridge1 : q11EdgeS003G022082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G022082P03LogP1_exact : (q11EdgeS003G022082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G022082P03LogP1 := by
  have hBridge1 : q11EdgeS003G022082P03LogP1 = N3.frac (3860944893099031405801) (237772593229577994380521) := rfl
  have hBridge2 : q11EdgeS003G022082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082P03LogY = N3.frac (-62136502099) (487619311789) := rfl
  have hInt4 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62136502099 : Int) * (-62136502099 : Int) * (237772593229577994380521 : Int) = (3860944893099031405801 : Int) * 487619311789 * 487619311789 := rfl
  have hBridge8 : (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogY) = N3.frac (3860944893099031405801) (237772593229577994380521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P03LogY ^ 2) = (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogY) := pow_two q11EdgeS003G022082P03LogY
  have hBridge10 : (q11EdgeS003G022082P03LogY ^ 2) = N3.frac (3860944893099031405801) (237772593229577994380521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3860944893099031405801 : Int) * (237772593229577994380521 : Int) = (3860944893099031405801 : Int) * 1 * 237772593229577994380521 := rfl
  have hBridge15 : (q11EdgeS003G022082P03LogP0 * (q11EdgeS003G022082P03LogY ^ 2)) = N3.frac (3860944893099031405801) (237772593229577994380521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3860944893099031405801 : Int) * 237772593229577994380521 = (3860944893099031405801 : Int) * 237772593229577994380521 := rfl
  have hBridge19 : (q11EdgeS003G022082P03LogP0 * (q11EdgeS003G022082P03LogY ^ 2)) = q11EdgeS003G022082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P03LogY ^ 2) 0 q11EdgeS003G022082P03LogP0 q11EdgeS003G022082P03LogP1 q11EdgeS003G022082P03LogP0_exact hBridge19
theorem q11EdgeS003G022082P03LogP2_exact : (q11EdgeS003G022082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G022082P03LogP2 := by
  have hBridge1 : q11EdgeS003G022082P03LogP2 = N3.frac (14906895467547491049957770267920922336451601) (56535806091118359091897869225688531854544231441) := rfl
  have hBridge2 : q11EdgeS003G022082P03LogP1 = N3.frac (3860944893099031405801) (237772593229577994380521) := rfl
  have hBridge3 : q11EdgeS003G022082P03LogY = N3.frac (-62136502099) (487619311789) := rfl
  have hInt4 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62136502099 : Int) * (-62136502099 : Int) * (237772593229577994380521 : Int) = (3860944893099031405801 : Int) * 487619311789 * 487619311789 := rfl
  have hBridge8 : (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogY) = N3.frac (3860944893099031405801) (237772593229577994380521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P03LogY ^ 2) = (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogY) := pow_two q11EdgeS003G022082P03LogY
  have hBridge10 : (q11EdgeS003G022082P03LogY ^ 2) = N3.frac (3860944893099031405801) (237772593229577994380521) := hBridge9.trans hBridge8
  have hInt11 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56535806091118359091897869225688531854544231441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3860944893099031405801 : Int) * (3860944893099031405801 : Int) * (56535806091118359091897869225688531854544231441 : Int) = (14906895467547491049957770267920922336451601 : Int) * 237772593229577994380521 * 237772593229577994380521 := rfl
  have hBridge15 : (q11EdgeS003G022082P03LogP1 * (q11EdgeS003G022082P03LogY ^ 2)) = N3.frac (14906895467547491049957770267920922336451601) (56535806091118359091897869225688531854544231441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56535806091118359091897869225688531854544231441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (56535806091118359091897869225688531854544231441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14906895467547491049957770267920922336451601 : Int) * 56535806091118359091897869225688531854544231441 = (14906895467547491049957770267920922336451601 : Int) * 56535806091118359091897869225688531854544231441 := rfl
  have hBridge19 : (q11EdgeS003G022082P03LogP1 * (q11EdgeS003G022082P03LogY ^ 2)) = q11EdgeS003G022082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P03LogY ^ 2) 1 q11EdgeS003G022082P03LogP1 q11EdgeS003G022082P03LogP2 q11EdgeS003G022082P03LogP1_exact hBridge19
theorem q11EdgeS003G022082P03LogP3_exact : (q11EdgeS003G022082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G022082P03LogP3 := by
  have hBridge1 : q11EdgeS003G022082P03LogP3 = N3.frac (57554701927388583618577444194004310334088045975103036553027137401) (13442665224609783484270677223454888019134056250518286781319534846160761) := rfl
  have hBridge2 : q11EdgeS003G022082P03LogP2 = N3.frac (14906895467547491049957770267920922336451601) (56535806091118359091897869225688531854544231441) := rfl
  have hBridge3 : q11EdgeS003G022082P03LogY = N3.frac (-62136502099) (487619311789) := rfl
  have hInt4 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62136502099 : Int) * (-62136502099 : Int) * (237772593229577994380521 : Int) = (3860944893099031405801 : Int) * 487619311789 * 487619311789 := rfl
  have hBridge8 : (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogY) = N3.frac (3860944893099031405801) (237772593229577994380521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P03LogY ^ 2) = (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogY) := pow_two q11EdgeS003G022082P03LogY
  have hBridge10 : (q11EdgeS003G022082P03LogY ^ 2) = N3.frac (3860944893099031405801) (237772593229577994380521) := hBridge9.trans hBridge8
  have hInt11 : (56535806091118359091897869225688531854544231441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13442665224609783484270677223454888019134056250518286781319534846160761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14906895467547491049957770267920922336451601 : Int) * (3860944893099031405801 : Int) * (13442665224609783484270677223454888019134056250518286781319534846160761 : Int) = (57554701927388583618577444194004310334088045975103036553027137401 : Int) * 56535806091118359091897869225688531854544231441 * 237772593229577994380521 := rfl
  have hBridge15 : (q11EdgeS003G022082P03LogP2 * (q11EdgeS003G022082P03LogY ^ 2)) = N3.frac (57554701927388583618577444194004310334088045975103036553027137401) (13442665224609783484270677223454888019134056250518286781319534846160761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13442665224609783484270677223454888019134056250518286781319534846160761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13442665224609783484270677223454888019134056250518286781319534846160761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57554701927388583618577444194004310334088045975103036553027137401 : Int) * 13442665224609783484270677223454888019134056250518286781319534846160761 = (57554701927388583618577444194004310334088045975103036553027137401 : Int) * 13442665224609783484270677223454888019134056250518286781319534846160761 := rfl
  have hBridge19 : (q11EdgeS003G022082P03LogP2 * (q11EdgeS003G022082P03LogY ^ 2)) = q11EdgeS003G022082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P03LogY ^ 2) 2 q11EdgeS003G022082P03LogP2 q11EdgeS003G022082P03LogP3 q11EdgeS003G022082P03LogP2_exact hBridge19
theorem q11EdgeS003G022082P03LogP4_exact : (q11EdgeS003G022082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G022082P03LogP4 := by
  have hBridge1 : q11EdgeS003G022082P03LogP4 = N3.frac (222215532480387931790976858746379407082706237147761485292426023394470409791923815463201) (3196297370372535753618303576313841194034563477967298336918029720001024725132449831089372936481) := rfl
  have hBridge2 : q11EdgeS003G022082P03LogP3 = N3.frac (57554701927388583618577444194004310334088045975103036553027137401) (13442665224609783484270677223454888019134056250518286781319534846160761) := rfl
  have hBridge3 : q11EdgeS003G022082P03LogY = N3.frac (-62136502099) (487619311789) := rfl
  have hInt4 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62136502099 : Int) * (-62136502099 : Int) * (237772593229577994380521 : Int) = (3860944893099031405801 : Int) * 487619311789 * 487619311789 := rfl
  have hBridge8 : (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogY) = N3.frac (3860944893099031405801) (237772593229577994380521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P03LogY ^ 2) = (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogY) := pow_two q11EdgeS003G022082P03LogY
  have hBridge10 : (q11EdgeS003G022082P03LogY ^ 2) = N3.frac (3860944893099031405801) (237772593229577994380521) := hBridge9.trans hBridge8
  have hInt11 : (13442665224609783484270677223454888019134056250518286781319534846160761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3196297370372535753618303576313841194034563477967298336918029720001024725132449831089372936481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57554701927388583618577444194004310334088045975103036553027137401 : Int) * (3860944893099031405801 : Int) * (3196297370372535753618303576313841194034563477967298336918029720001024725132449831089372936481 : Int) = (222215532480387931790976858746379407082706237147761485292426023394470409791923815463201 : Int) * 13442665224609783484270677223454888019134056250518286781319534846160761 * 237772593229577994380521 := rfl
  have hBridge15 : (q11EdgeS003G022082P03LogP3 * (q11EdgeS003G022082P03LogY ^ 2)) = N3.frac (222215532480387931790976858746379407082706237147761485292426023394470409791923815463201) (3196297370372535753618303576313841194034563477967298336918029720001024725132449831089372936481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3196297370372535753618303576313841194034563477967298336918029720001024725132449831089372936481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3196297370372535753618303576313841194034563477967298336918029720001024725132449831089372936481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (222215532480387931790976858746379407082706237147761485292426023394470409791923815463201 : Int) * 3196297370372535753618303576313841194034563477967298336918029720001024725132449831089372936481 = (222215532480387931790976858746379407082706237147761485292426023394470409791923815463201 : Int) * 3196297370372535753618303576313841194034563477967298336918029720001024725132449831089372936481 := rfl
  have hBridge19 : (q11EdgeS003G022082P03LogP3 * (q11EdgeS003G022082P03LogY ^ 2)) = q11EdgeS003G022082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P03LogY ^ 2) 3 q11EdgeS003G022082P03LogP3 q11EdgeS003G022082P03LogP4 q11EdgeS003G022082P03LogP3_exact hBridge19
theorem q11EdgeS003G022082P03LogP5_exact : (q11EdgeS003G022082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G022082P03LogP5 := by
  have hBridge1 : q11EdgeS003G022082P03LogP5 = N3.frac (857961925297435724479555039605111292025055630137213847962140575053931787800295966609311101724105497013429001) (759991914486358741856893236281811456731562360702921909706209233964479347564457386205351363810373680884156678276686601) := rfl
  have hBridge2 : q11EdgeS003G022082P03LogP4 = N3.frac (222215532480387931790976858746379407082706237147761485292426023394470409791923815463201) (3196297370372535753618303576313841194034563477967298336918029720001024725132449831089372936481) := rfl
  have hBridge3 : q11EdgeS003G022082P03LogY = N3.frac (-62136502099) (487619311789) := rfl
  have hInt4 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62136502099 : Int) * (-62136502099 : Int) * (237772593229577994380521 : Int) = (3860944893099031405801 : Int) * 487619311789 * 487619311789 := rfl
  have hBridge8 : (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogY) = N3.frac (3860944893099031405801) (237772593229577994380521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P03LogY ^ 2) = (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogY) := pow_two q11EdgeS003G022082P03LogY
  have hBridge10 : (q11EdgeS003G022082P03LogY ^ 2) = N3.frac (3860944893099031405801) (237772593229577994380521) := hBridge9.trans hBridge8
  have hInt11 : (3196297370372535753618303576313841194034563477967298336918029720001024725132449831089372936481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (759991914486358741856893236281811456731562360702921909706209233964479347564457386205351363810373680884156678276686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (222215532480387931790976858746379407082706237147761485292426023394470409791923815463201 : Int) * (3860944893099031405801 : Int) * (759991914486358741856893236281811456731562360702921909706209233964479347564457386205351363810373680884156678276686601 : Int) = (857961925297435724479555039605111292025055630137213847962140575053931787800295966609311101724105497013429001 : Int) * 3196297370372535753618303576313841194034563477967298336918029720001024725132449831089372936481 * 237772593229577994380521 := rfl
  have hBridge15 : (q11EdgeS003G022082P03LogP4 * (q11EdgeS003G022082P03LogY ^ 2)) = N3.frac (857961925297435724479555039605111292025055630137213847962140575053931787800295966609311101724105497013429001) (759991914486358741856893236281811456731562360702921909706209233964479347564457386205351363810373680884156678276686601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (759991914486358741856893236281811456731562360702921909706209233964479347564457386205351363810373680884156678276686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (759991914486358741856893236281811456731562360702921909706209233964479347564457386205351363810373680884156678276686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (857961925297435724479555039605111292025055630137213847962140575053931787800295966609311101724105497013429001 : Int) * 759991914486358741856893236281811456731562360702921909706209233964479347564457386205351363810373680884156678276686601 = (857961925297435724479555039605111292025055630137213847962140575053931787800295966609311101724105497013429001 : Int) * 759991914486358741856893236281811456731562360702921909706209233964479347564457386205351363810373680884156678276686601 := rfl
  have hBridge19 : (q11EdgeS003G022082P03LogP4 * (q11EdgeS003G022082P03LogY ^ 2)) = q11EdgeS003G022082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P03LogY ^ 2) 4 q11EdgeS003G022082P03LogP4 q11EdgeS003G022082P03LogP5 q11EdgeS003G022082P03LogP4_exact hBridge19
theorem q11EdgeS003G022082P03LogP6_exact : (q11EdgeS003G022082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G022082P03LogP6 := by
  have hBridge1 : q11EdgeS003G022082P03LogP6 = N3.frac (3312543713950547142011030717931416424295818566373473394706023300491616595850685832506942755467078847427119736047513573944533034801) (180705248340933200652721803327021087872044051531376105730389320786315117646507547141723382487361637627776758368382584572311663198781456099121) := rfl
  have hBridge2 : q11EdgeS003G022082P03LogP5 = N3.frac (857961925297435724479555039605111292025055630137213847962140575053931787800295966609311101724105497013429001) (759991914486358741856893236281811456731562360702921909706209233964479347564457386205351363810373680884156678276686601) := rfl
  have hBridge3 : q11EdgeS003G022082P03LogY = N3.frac (-62136502099) (487619311789) := rfl
  have hInt4 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62136502099 : Int) * (-62136502099 : Int) * (237772593229577994380521 : Int) = (3860944893099031405801 : Int) * 487619311789 * 487619311789 := rfl
  have hBridge8 : (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogY) = N3.frac (3860944893099031405801) (237772593229577994380521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P03LogY ^ 2) = (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogY) := pow_two q11EdgeS003G022082P03LogY
  have hBridge10 : (q11EdgeS003G022082P03LogY ^ 2) = N3.frac (3860944893099031405801) (237772593229577994380521) := hBridge9.trans hBridge8
  have hInt11 : (759991914486358741856893236281811456731562360702921909706209233964479347564457386205351363810373680884156678276686601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180705248340933200652721803327021087872044051531376105730389320786315117646507547141723382487361637627776758368382584572311663198781456099121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (857961925297435724479555039605111292025055630137213847962140575053931787800295966609311101724105497013429001 : Int) * (3860944893099031405801 : Int) * (180705248340933200652721803327021087872044051531376105730389320786315117646507547141723382487361637627776758368382584572311663198781456099121 : Int) = (3312543713950547142011030717931416424295818566373473394706023300491616595850685832506942755467078847427119736047513573944533034801 : Int) * 759991914486358741856893236281811456731562360702921909706209233964479347564457386205351363810373680884156678276686601 * 237772593229577994380521 := rfl
  have hBridge15 : (q11EdgeS003G022082P03LogP5 * (q11EdgeS003G022082P03LogY ^ 2)) = N3.frac (3312543713950547142011030717931416424295818566373473394706023300491616595850685832506942755467078847427119736047513573944533034801) (180705248340933200652721803327021087872044051531376105730389320786315117646507547141723382487361637627776758368382584572311663198781456099121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180705248340933200652721803327021087872044051531376105730389320786315117646507547141723382487361637627776758368382584572311663198781456099121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180705248340933200652721803327021087872044051531376105730389320786315117646507547141723382487361637627776758368382584572311663198781456099121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3312543713950547142011030717931416424295818566373473394706023300491616595850685832506942755467078847427119736047513573944533034801 : Int) * 180705248340933200652721803327021087872044051531376105730389320786315117646507547141723382487361637627776758368382584572311663198781456099121 = (3312543713950547142011030717931416424295818566373473394706023300491616595850685832506942755467078847427119736047513573944533034801 : Int) * 180705248340933200652721803327021087872044051531376105730389320786315117646507547141723382487361637627776758368382584572311663198781456099121 := rfl
  have hBridge19 : (q11EdgeS003G022082P03LogP5 * (q11EdgeS003G022082P03LogY ^ 2)) = q11EdgeS003G022082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P03LogY ^ 2) 5 q11EdgeS003G022082P03LogP5 q11EdgeS003G022082P03LogP6 q11EdgeS003G022082P03LogP5_exact hBridge19
def q11EdgeS003G022082P03LogPositive : QI := ⟨((621248645517 : Rat) / 549755813888), ((621248645523 : Rat) / 549755813888)⟩
theorem q11EdgeS003G022082P03LogPositive_exact : logPos q11EdgeS003G022082P03LogArgument q11EdgeS003G022082P03LogK = q11EdgeS003G022082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G022082P03LogArgument q11EdgeS003G022082P03LogK q11EdgeS003G022082P03LogDown q11EdgeS003G022082P03LogUp q11EdgeS003G022082P03LogY q11EdgeS003G022082P03LogH0 q11EdgeS003G022082P03LogP6 q11EdgeS003G022082P03LogPositive
    q11EdgeS003G022082P03LogDown_exact q11EdgeS003G022082P03LogUp_exact q11EdgeS003G022082P03LogY_exact q11EdgeS003G022082P03LogH0_exact q11EdgeS003G022082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P03LogDown = N3.frac (212741404845) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G022082P03LogUp = N3.frac (850965619381) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G022082P03LogY = N3.frac (-62136502099) (487619311789) := rfl
  have hBridge7 : q11EdgeS003G022082P03LogH0 = N3.frac (378252289286300813940756933298454024078403706597682311905119004308785506587327854542488552318468718916478653598247126484) (376195997670747577219162151959496671082123368547946345304573570812417277044406406171648925086134972037657555746959867495) := rfl
  have hBridge8 : q11EdgeS003G022082P03LogP6 = N3.frac (3312543713950547142011030717931416424295818566373473394706023300491616595850685832506942755467078847427119736047513573944533034801) (180705248340933200652721803327021087872044051531376105730389320786315117646507547141723382487361637627776758368382584572311663198781456099121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (212741404845 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212741404844 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G022082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (487619311789 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487619311788 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-62136502099 : Int) * 1 < (0 : Int) * 487619311789 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62136502098 rfl
  have hBridge16 : q11EdgeS003G022082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G022082P03LogY) = N3.frac (62136502099) (487619311789) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-62136502099) (487619311789))
  have hInt18 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (376195997670747577219162151959496671082123368547946345304573570812417277044406406171648925086134972037657555746959867495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (183440433481986180620746982961686004555901494872144005146713916193669170247886799769442251053822752610967336324988472416914531398555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-62136502099 : Int) * (378252289286300813940756933298454024078403706597682311905119004308785506587327854542488552318468718916478653598247126484 : Int) * (183440433481986180620746982961686004555901494872144005146713916193669170247886799769442251053822752610967336324988472416914531398555 : Int) = (-23503274167189785737375251647548191460602728455576267122227599700077640674204275560580506615820002869419616864996176477493784489916 : Int) * 487619311789 * 376195997670747577219162151959496671082123368547946345304573570812417277044406406171648925086134972037657555746959867495 := rfl
  have hBridge22 : (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogH0) = N3.frac (-23503274167189785737375251647548191460602728455576267122227599700077640674204275560580506615820002869419616864996176477493784489916) (183440433481986180620746982961686004555901494872144005146713916193669170247886799769442251053822752610967336324988472416914531398555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (183440433481986180620746982961686004555901494872144005146713916193669170247886799769442251053822752610967336324988472416914531398555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (183440433481986180620746982961686004555901494872144005146713916193669170247886799769442251053822752610967336324988472416914531398555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-23503274167189785737375251647548191460602728455576267122227599700077640674204275560580506615820002869419616864996176477493784489916 : Int) * (183440433481986180620746982961686004555901494872144005146713916193669170247886799769442251053822752610967336324988472416914531398555 : Int) = (-47006548334379571474750503295096382921205456911152534244455199400155281348408551121161013231640005738839233729992352954987568979832 : Int) * 1 * 183440433481986180620746982961686004555901494872144005146713916193669170247886799769442251053822752610967336324988472416914531398555 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogH0)) = N3.frac (-47006548334379571474750503295096382921205456911152534244455199400155281348408551121161013231640005738839233729992352954987568979832) (183440433481986180620746982961686004555901494872144005146713916193669170247886799769442251053822752610967336324988472416914531398555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (180705248340933200652721803327021087872044051531376105730389320786315117646507547141723382487361637627776758368382584572311663198781456099121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88115368832666181340301251327997033375656214900420868216371339784858129996076579516641629815896496730416509465720062426203702113807771926468698587837469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62136502099 : Int) * (3312543713950547142011030717931416424295818566373473394706023300491616595850685832506942755467078847427119736047513573944533034801 : Int) * (88115368832666181340301251327997033375656214900420868216371339784858129996076579516641629815896496730416509465720062426203702113807771926468698587837469 : Int) = (205829879434917428071766861285898933586300204946388500408071472298940242339979374922157210957152988528553726228440653151135468626487176547299 : Int) * 487619311789 * 180705248340933200652721803327021087872044051531376105730389320786315117646507547141723382487361637627776758368382584572311663198781456099121 := rfl
  have hBridge32 : ((-q11EdgeS003G022082P03LogY) * q11EdgeS003G022082P03LogP6) = N3.frac (205829879434917428071766861285898933586300204946388500408071472298940242339979374922157210957152988528553726228440653151135468626487176547299) (88115368832666181340301251327997033375656214900420868216371339784858129996076579516641629815896496730416509465720062426203702113807771926468698587837469) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (487619311789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-62136502099 : Int) * (-62136502099 : Int) * (237772593229577994380521 : Int) = (3860944893099031405801 : Int) * 487619311789 * 487619311789 := rfl
  have hBridge37 : (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogY) = N3.frac (3860944893099031405801) (237772593229577994380521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G022082P03LogY ^ 2) = (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogY) := pow_two q11EdgeS003G022082P03LogY
  have hBridge39 : (q11EdgeS003G022082P03LogY ^ 2) = N3.frac (3860944893099031405801) (237772593229577994380521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 237772593229577994380521 - (3860944893099031405801 : Int) * 1) * (237772593229577994380521 : Int) = (233911648336478962974720 : Int) * 1 * 237772593229577994380521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G022082P03LogY ^ 2)) = N3.frac (233911648336478962974720) (237772593229577994380521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (88115368832666181340301251327997033375656214900420868216371339784858129996076579516641629815896496730416509465720062426203702113807771926468698587837469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (237772593229577994380521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (86684553873393156864396777480345302324122663851552205791401972867596371127033437616605461997522032702893150286164666124327513208253619132438639888302080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (233911648336478962974720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (205829879434917428071766861285898933586300204946388500408071472298940242339979374922157210957152988528553726228440653151135468626487176547299 : Int) * 237772593229577994380521 * (86684553873393156864396777480345302324122663851552205791401972867596371127033437616605461997522032702893150286164666124327513208253619132438639888302080 : Int) = (205829879434917428071766861285898933586300204946388500408071472298940242339979374922157210957152988528553726228440653151135468626487176547299 : Int) * 88115368832666181340301251327997033375656214900420868216371339784858129996076579516641629815896496730416509465720062426203702113807771926468698587837469 * (233911648336478962974720 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G022082P03LogY) * q11EdgeS003G022082P03LogP6) / ((1 : Rat) - (q11EdgeS003G022082P03LogY ^ 2))) = N3.frac (205829879434917428071766861285898933586300204946388500408071472298940242339979374922157210957152988528553726228440653151135468626487176547299) (86684553873393156864396777480345302324122663851552205791401972867596371127033437616605461997522032702893150286164666124327513208253619132438639888302080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (86684553873393156864396777480345302324122663851552205791401972867596371127033437616605461997522032702893150286164666124327513208253619132438639888302080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (43342276936696578432198388740172651162061331925776102895700986433798185563516718808302730998761016351446575143082333062163756604126809566219319944151040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (205829879434917428071766861285898933586300204946388500408071472298940242339979374922157210957152988528553726228440653151135468626487176547299 : Int) * (43342276936696578432198388740172651162061331925776102895700986433798185563516718808302730998761016351446575143082333062163756604126809566219319944151040 : Int) = (205829879434917428071766861285898933586300204946388500408071472298940242339979374922157210957152988528553726228440653151135468626487176547299 : Int) * 1 * 86684553873393156864396777480345302324122663851552205791401972867596371127033437616605461997522032702893150286164666124327513208253619132438639888302080 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G022082P03LogY) * q11EdgeS003G022082P03LogP6) / ((1 : Rat) - (q11EdgeS003G022082P03LogY ^ 2)))) = N3.frac (205829879434917428071766861285898933586300204946388500408071472298940242339979374922157210957152988528553726228440653151135468626487176547299) (43342276936696578432198388740172651162061331925776102895700986433798185563516718808302730998761016351446575143082333062163756604126809566219319944151040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G022082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G022082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G022082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G022082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((850965619381 : Int) * 274877906944 - (212741404845 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G022082P03LogUp - q11EdgeS003G022082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (850965619380 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (212741404845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (850965619380 : Int) = (1 : Int) * 1099511627776 * (212741404845 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G022082P03LogUp - q11EdgeS003G022082P03LogDown) / q11EdgeS003G022082P03LogDown) = N3.frac (1) (850965619380) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (183440433481986180620746982961686004555901494872144005146713916193669170247886799769442251053822752610967336324988472416914531398555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (43342276936696578432198388740172651162061331925776102895700986433798185563516718808302730998761016351446575143082333062163756604126809566219319944151040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (286059027782197417652509365685139497669604790710122279111626510463068024719210344134798024591822707919547395944343398210280793587236943137047511631396864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-47006548334379571474750503295096382921205456911152534244455199400155281348408551121161013231640005738839233729992352954987568979832 : Int) * 43342276936696578432198388740172651162061331925776102895700986433798185563516718808302730998761016351446575143082333062163756604126809566219319944151040 - (205829879434917428071766861285898933586300204946388500408071472298940242339979374922157210957152988528553726228440653151135468626487176547299 : Int) * 183440433481986180620746982961686004555901494872144005146713916193669170247886799769442251053822752610967336324988472416914531398555) * (286059027782197417652509365685139497669604790710122279111626510463068024719210344134798024591822707919547395944343398210280793587236943137047511631396864 : Int) = (-73302528024712445589375591897945259374611224693394682390343927172968413347390005841396168857524213598783211555371875601130409451572014683993172234584487 : Int) * 183440433481986180620746982961686004555901494872144005146713916193669170247886799769442251053822752610967336324988472416914531398555 * 43342276936696578432198388740172651162061331925776102895700986433798185563516718808302730998761016351446575143082333062163756604126809566219319944151040 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082P03LogY) * q11EdgeS003G022082P03LogP6) / ((1 : Rat) - (q11EdgeS003G022082P03LogY ^ 2))))) = N3.frac (-73302528024712445589375591897945259374611224693394682390343927172968413347390005841396168857524213598783211555371875601130409451572014683993172234584487) (286059027782197417652509365685139497669604790710122279111626510463068024719210344134798024591822707919547395944343398210280793587236943137047511631396864) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G022082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (286059027782197417652509365685139497669604790710122279111626510463068024719210344134798024591822707919547395944343398210280793587236943137047511631396864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (136403573886011799646620447962350605807115931849537982517064337951215755805592701022528660102759698829435060474559496979847332757585975235484844032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-73302528024712445589375591897945259374611224693394682390343927172968413347390005841396168857524213598783211555371875601130409451572014683993172234584487 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 286059027782197417652509365685139497669604790710122279111626510463068024719210344134798024591822707919547395944343398210280793587236943137047511631396864) * (136403573886011799646620447962350605807115931849537982517064337951215755805592701022528660102759698829435060474559496979847332757585975235484844032000000000000000000000 : Int) = (154142136162369711186847708807833972534230573911599081989774517140671568958262016292270609738442406932711486732003124795112561587454115658689450839037891176906531776813 : Int) * 286059027782197417652509365685139497669604790710122279111626510463068024719210344134798024591822707919547395944343398210280793587236943137047511631396864 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082P03LogY) * q11EdgeS003G022082P03LogP6) / ((1 : Rat) - (q11EdgeS003G022082P03LogY ^ 2))))) + ((q11EdgeS003G022082P03LogK : Rat) * L2.lo)) = N3.frac (154142136162369711186847708807833972534230573911599081989774517140671568958262016292270609738442406932711486732003124795112561587454115658689450839037891176906531776813) (136403573886011799646620447962350605807115931849537982517064337951215755805592701022528660102759698829435060474559496979847332757585975235484844032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (183440433481986180620746982961686004555901494872144005146713916193669170247886799769442251053822752610967336324988472416914531398555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (43342276936696578432198388740172651162061331925776102895700986433798185563516718808302730998761016351446575143082333062163756604126809566219319944151040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1430295138910987088262546828425697488348023953550611395558132552315340123596051720673990122959113539597736979721716991051403967936184715685237558156984320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-47006548334379571474750503295096382921205456911152534244455199400155281348408551121161013231640005738839233729992352954987568979832 : Int) * 43342276936696578432198388740172651162061331925776102895700986433798185563516718808302730998761016351446575143082333062163756604126809566219319944151040 + (205829879434917428071766861285898933586300204946388500408071472298940242339979374922157210957152988528553726228440653151135468626487176547299 : Int) * 183440433481986180620746982961686004555901494872144005146713916193669170247886799769442251053822752610967336324988472416914531398555) * (1430295138910987088262546828425697488348023953550611395558132552315340123596051720673990122959113539597736979721716991051403967936184715685237558156984320 : Int) = (-366512640109977455904173409236989684028186793850277598425257994837909349565219973212542205542758692070743960533974832074574964149885132490617707520800701 : Int) * 183440433481986180620746982961686004555901494872144005146713916193669170247886799769442251053822752610967336324988472416914531398555 * 43342276936696578432198388740172651162061331925776102895700986433798185563516718808302730998761016351446575143082333062163756604126809566219319944151040 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082P03LogY) * q11EdgeS003G022082P03LogP6) / ((1 : Rat) - (q11EdgeS003G022082P03LogY ^ 2))))) = N3.frac (-366512640109977455904173409236989684028186793850277598425257994837909349565219973212542205542758692070743960533974832074574964149885132490617707520800701) (1430295138910987088262546828425697488348023953550611395558132552315340123596051720673990122959113539597736979721716991051403967936184715685237558156984320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1430295138910987088262546828425697488348023953550611395558132552315340123596051720673990122959113539597736979721716991051403967936184715685237558156984320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (850965619380 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1430295138910987088262546828425697488348023953550611395558132552315340123596051720673990122959113539597736979721716991051403967936184715685237558156984320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-366512640109977455904173409236989684028186793850277598425257994837909349565219973212542205542758692070743960533974832074574964149885132490617707520800701 : Int) * 850965619380 + (1 : Int) * 1430295138910987088262546828425697488348023953550611395558132552315340123596051720673990122959113539597736979721716991051403967936184715685237558156984320) * (1430295138910987088262546828425697488348023953550611395558132552315340123596051720673990122959113539597736979721716991051403967936184715685237558156984320 : Int) = (-366512640108296665157359128595090895183576424547688790053474805070426486734457532917164861504103001812745474649719251657636173074455487712838595271931837 : Int) * 1430295138910987088262546828425697488348023953550611395558132552315340123596051720673990122959113539597736979721716991051403967936184715685237558156984320 * 850965619380 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082P03LogY) * q11EdgeS003G022082P03LogP6) / ((1 : Rat) - (q11EdgeS003G022082P03LogY ^ 2))))) + ((q11EdgeS003G022082P03LogUp - q11EdgeS003G022082P03LogDown) / q11EdgeS003G022082P03LogDown)) = N3.frac (-366512640108296665157359128595090895183576424547688790053474805070426486734457532917164861504103001812745474649719251657636173074455487712838595271931837) (1430295138910987088262546828425697488348023953550611395558132552315340123596051720673990122959113539597736979721716991051403967936184715685237558156984320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G022082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1430295138910987088262546828425697488348023953550611395558132552315340123596051720673990122959113539597736979721716991051403967936184715685237558156984320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (136403573886011799646620447962350605807115931849537982517064337951215755805592701022528660102759698829435060474559496979847332757585975235484844032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-366512640108296665157359128595090895183576424547688790053474805070426486734457532917164861504103001812745474649719251657636173074455487712838595271931837 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1430295138910987088262546828425697488348023953550611395558132552315340123596051720673990122959113539597736979721716991051403967936184715685237558156984320) * (136403573886011799646620447962350605807115931849537982517064337951215755805592701022528660102759698829435060474559496979847332757585975235484844032000000000000000000000 : Int) = (154142136163825548702905621746186307116178357627432366069797412829826842662181308875206578426521303419234024285128349235421261018191422223900753962212841531613341308627 : Int) * 1430295138910987088262546828425697488348023953550611395558132552315340123596051720673990122959113539597736979721716991051403967936184715685237558156984320 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082P03LogY) * q11EdgeS003G022082P03LogP6) / ((1 : Rat) - (q11EdgeS003G022082P03LogY ^ 2))))) + ((q11EdgeS003G022082P03LogUp - q11EdgeS003G022082P03LogDown) / q11EdgeS003G022082P03LogDown)) + ((q11EdgeS003G022082P03LogK : Rat) * L2.hi)) = N3.frac (154142136163825548702905621746186307116178357627432366069797412829826842662181308875206578426521303419234024285128349235421261018191422223900753962212841531613341308627) (136403573886011799646620447962350605807115931849537982517064337951215755805592701022528660102759698829435060474559496979847332757585975235484844032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (136403573886011799646620447962350605807115931849537982517064337951215755805592701022528660102759698829435060474559496979847332757585975235484844032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1242497291034 : Int) * 136403573886011799646620447962350605807115931849537982517064337951215755805592701022528660102759698829435060474559496979847332757585975235484844032000000000000000000000 ≤ (154142136162369711186847708807833972534230573911599081989774517140671568958262016292270609738442406932711486732003124795112561587454115658689450839037891176906531776813 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31229617484856107105390583593999757815481603742171745869955723794712770171348298294166586370230617815640944674663637975782044155279591586078684574849134130331163557888 rfl
  have hInt115 : (154142136162369711186847708807833972534230573911599081989774517140671568958262016292270609738442406932711486732003124795112561587454115658689450839037891176906531776813 : Int) * 1099511627776 < ((1242497291034 : Int)+1) * 136403573886011799646620447962350605807115931849537982517064337951215755805592701022528660102759698829435060474559496979847332757585975235484844032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105173956401155692541229864368350847991634328107366236647108614156502985634244402728362073732529081013794115799895859004065288602306383649406159457150865869668836442111 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082P03LogY) * q11EdgeS003G022082P03LogP6) / ((1 : Rat) - (q11EdgeS003G022082P03LogY ^ 2))))) + ((q11EdgeS003G022082P03LogK : Rat) * L2.lo))) = N3.frac (1242497291034) 1099511627776 := root129_rdn_cert (1242497291034 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (136403573886011799646620447962350605807115931849537982517064337951215755805592701022528660102759698829435060474559496979847332757585975235484844032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1242497291046 : Int)-1) * 136403573886011799646620447962350605807115931849537982517064337951215755805592701022528660102759698829435060474559496979847332757585975235484844032000000000000000000000 < (154142136163825548702905621746186307116178357627432366069797412829826842662181308875206578426521303419234024285128349235421261018191422223900753962212841531613341308627 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131500581796930704525632191615327231968646356463054620714416306942449515104159000455346007450076441438658879783665830220961893187245254351987693954521865686734761623551 rfl
  have hInt119 : (154142136163825548702905621746186307116178357627432366069797412829826842662181308875206578426521303419234024285128349235421261018191422223900753962212841531613341308627 : Int) * 1099511627776 ≤ (1242497291046 : Int) * 136403573886011799646620447962350605807115931849537982517064337951215755805592701022528660102759698829435060474559496979847332757585975235484844032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4902992089081095120988256347023373838469575386483361802648031008766240701433700567182652652683257390776180690893666758885439570340720883497150077478134313265238376448 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082P03LogY) * q11EdgeS003G022082P03LogP6) / ((1 : Rat) - (q11EdgeS003G022082P03LogY ^ 2))))) + ((q11EdgeS003G022082P03LogUp - q11EdgeS003G022082P03LogDown) / q11EdgeS003G022082P03LogDown)) + ((q11EdgeS003G022082P03LogK : Rat) * L2.hi))) = N3.frac (1242497291046) 1099511627776 := root129_rup_cert (1242497291046 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G022082P03LogPositive.lo = N3.frac (621248645517) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G022082P03LogPositive.hi = N3.frac (621248645523) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1242497291034 : Int) * 549755813888 = (621248645517 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G022082P03LogY) * q11EdgeS003G022082P03LogP6) / ((1 : Rat) - (q11EdgeS003G022082P03LogY ^ 2))))) + ((q11EdgeS003G022082P03LogK : Rat) * L2.lo))) = q11EdgeS003G022082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1242497291046 : Int) * 549755813888 = (621248645523 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G022082P03LogY * q11EdgeS003G022082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G022082P03LogY) * q11EdgeS003G022082P03LogP6) / ((1 : Rat) - (q11EdgeS003G022082P03LogY ^ 2))))) + ((q11EdgeS003G022082P03LogUp - q11EdgeS003G022082P03LogDown) / q11EdgeS003G022082P03LogDown)) + ((q11EdgeS003G022082P03LogK : Rat) * L2.hi))) = q11EdgeS003G022082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G022082P03LogValue : QI := ⟨((621248645517 : Rat) / 549755813888), ((621248645523 : Rat) / 549755813888)⟩
theorem q11EdgeS003G022082P03LogValue_exact : logI q11EdgeS003G022082P03LogArgument = q11EdgeS003G022082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G022082P03LogArgument q11EdgeS003G022082P03LogK q11EdgeS003G022082P03LogPositive q11EdgeS003G022082P03LogValue q11EdgeS003G022082P03LogK_exact q11EdgeS003G022082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P03LogArgument = N3.frac (5038832959609143476763805795873032228778801) (1627637857316646052425704858004339751562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1627637857316646052425704858004339751562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1627637857316646052425704858004339751562499 rfl
  have hInt7 : (0 : Int) * 1627637857316646052425704858004339751562500 < (5038832959609143476763805795873032228778801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5038832959609143476763805795873032228778800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G022082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082P03LogPositive.lo = N3.frac (621248645517) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G022082P03LogPositive.hi = N3.frac (621248645523) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G022082P03LogValue.lo = N3.frac (621248645517) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G022082P03LogValue.hi = N3.frac (621248645523) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (621248645517 : Int) * 549755813888 = (621248645517 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G022082P03LogPositive.lo = q11EdgeS003G022082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (621248645523 : Int) * 549755813888 = (621248645523 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G022082P03LogPositive.hi = q11EdgeS003G022082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G022082P03AtanMagnitude : Rat := ((2206758280675670678151 : Rat) / 411157938362500000000)
def q11EdgeS003G022082P03AtanReduced : Rat := ((411157938362500000000 : Rat) / 2206758280675670678151)
def q11EdgeS003G022082P03AtanRatio : Rat := ((-562126527225670678151 : Rat) / 9238191061065182712604)
def q11EdgeS003G022082P03AtanDown : Rat := ((-33451605887 : Rat) / 549755813888)
def q11EdgeS003G022082P03AtanUp : Rat := ((-66903211773 : Rat) / 1099511627776)
def q11EdgeS003G022082P03AtanIndex : Nat := 1
theorem q11EdgeS003G022082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G022082P03AtanArgument = q11EdgeS003G022082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G022082P03AtanArgument = N3.frac (2206758280675670678151) (411157938362500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (411157938362500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411157938362499999999 rfl
  have hInt5 : (0 : Int) * 411157938362500000000 ≤ (2206758280675670678151 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2206758280675670678151 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G022082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G022082P03AtanMagnitude = N3.frac (2206758280675670678151) (411157938362500000000) := rfl
  have hInt8 : (411157938362500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (411157938362500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2206758280675670678151 : Int) * 411157938362500000000 = (2206758280675670678151 : Int) * 411157938362500000000 := rfl
  have hBridge11 : q11EdgeS003G022082P03AtanArgument = q11EdgeS003G022082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G022082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G022082P03AtanMagnitude = q11EdgeS003G022082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G022082P03AtanMagnitude = N3.frac (2206758280675670678151) (411157938362500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (411157938362500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411157938362499999999 rfl
  have hInt5 : (1 : Int) * 411157938362500000000 < (2206758280675670678151 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1795600342313170678150 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G022082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (411157938362500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2206758280675670678151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2206758280675670678151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 411157938362500000000 * (2206758280675670678151 : Int) = (411157938362500000000 : Int) * 1 * (2206758280675670678151 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G022082P03AtanMagnitude) = N3.frac (411157938362500000000) (2206758280675670678151) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G022082P03AtanReduced = N3.frac (411157938362500000000) (2206758280675670678151) := rfl
  have hInt14 : (2206758280675670678151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2206758280675670678151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (411157938362500000000 : Int) * 2206758280675670678151 = (411157938362500000000 : Int) * 2206758280675670678151 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G022082P03AtanMagnitude) = q11EdgeS003G022082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G022082P03AtanIndex_exact : atIdx q11EdgeS003G022082P03AtanReduced = q11EdgeS003G022082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G022082P03AtanReduced = N3.frac (411157938362500000000) (2206758280675670678151) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2206758280675670678151 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2206758280675670678150 rfl
  have hInt12 : (1 : Int) * 2206758280675670678151 ≤ (411157938362500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1082505226224329321849 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G022082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2206758280675670678151 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2206758280675670678150 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (411157938362500000000 : Int) * 8 < (3 : Int) * 2206758280675670678151 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3331011335127012034452 rfl
  have hBridge25 : q11EdgeS003G022082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G022082P03AtanIndex]
theorem q11EdgeS003G022082P03AtanRatio_exact : (q11EdgeS003G022082P03AtanReduced - (q11EdgeS003G022082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G022082P03AtanReduced * ((q11EdgeS003G022082P03AtanIndex : Rat) / 4)) = q11EdgeS003G022082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G022082P03AtanReduced = N3.frac (411157938362500000000) (2206758280675670678151) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G022082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G022082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G022082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G022082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2206758280675670678151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8827033122702682712604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((411157938362500000000 : Int) * 4 - (1 : Int) * 2206758280675670678151) * (8827033122702682712604 : Int) = (-562126527225670678151 : Int) * 2206758280675670678151 * 4 := rfl
  have hBridge16 : (q11EdgeS003G022082P03AtanReduced - ((q11EdgeS003G022082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-562126527225670678151) (8827033122702682712604) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2206758280675670678151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2206758280675670678151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (411157938362500000000 : Int) * (1 : Int) * (2206758280675670678151 : Int) = (102789484590625000000 : Int) * 2206758280675670678151 * 4 := rfl
  have hBridge22 : (q11EdgeS003G022082P03AtanReduced * ((q11EdgeS003G022082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (102789484590625000000) (2206758280675670678151) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2206758280675670678151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2206758280675670678151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2206758280675670678151 + (102789484590625000000 : Int) * 1) * (2206758280675670678151 : Int) = (2309547765266295678151 : Int) * 1 * 2206758280675670678151 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G022082P03AtanReduced * ((q11EdgeS003G022082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2309547765266295678151) (2206758280675670678151) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8827033122702682712604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2206758280675670678151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9238191061065182712604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2309547765266295678151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-562126527225670678151 : Int) * 2206758280675670678151 * (9238191061065182712604 : Int) = (-562126527225670678151 : Int) * 8827033122702682712604 * (2309547765266295678151 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G022082P03AtanReduced - ((q11EdgeS003G022082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082P03AtanReduced * ((q11EdgeS003G022082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-562126527225670678151) (9238191061065182712604) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G022082P03AtanRatio = N3.frac (-562126527225670678151) (9238191061065182712604) := rfl
  have hInt35 : (9238191061065182712604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9238191061065182712604 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-562126527225670678151 : Int) * 9238191061065182712604 = (-562126527225670678151 : Int) * 9238191061065182712604 := rfl
  have hBridge38 : ((q11EdgeS003G022082P03AtanReduced - ((q11EdgeS003G022082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G022082P03AtanReduced * ((q11EdgeS003G022082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G022082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G022082P03AtanDown_exact : rdn q11EdgeS003G022082P03AtanRatio = q11EdgeS003G022082P03AtanDown := by
  have hBridge1 : q11EdgeS003G022082P03AtanRatio = N3.frac (-562126527225670678151) (9238191061065182712604) := rfl
  have hInt2 : 0 < (9238191061065182712604 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-66903211774 : Int) * 9238191061065182712604 ≤ (-562126527225670678151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1150536412229383077320 rfl
  have hInt4 : (-562126527225670678151 : Int) * 1099511627776 < ((-66903211774 : Int)+1) * 9238191061065182712604 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8087654648835799635283 rfl
  have hBridge5 : (rdn q11EdgeS003G022082P03AtanRatio) = N3.frac (-66903211774) 1099511627776 := root129_rdn_cert (-66903211774 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082P03AtanDown = N3.frac (-33451605887) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-66903211774 : Int) * 549755813888 = (-33451605887 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G022082P03AtanRatio) = q11EdgeS003G022082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G022082P03AtanUp_exact : rup q11EdgeS003G022082P03AtanRatio = q11EdgeS003G022082P03AtanUp := by
  have hBridge1 : q11EdgeS003G022082P03AtanRatio = N3.frac (-562126527225670678151) (9238191061065182712604) := rfl
  have hInt2 : 0 < (9238191061065182712604 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-66903211773 : Int)-1) * 9238191061065182712604 < (-562126527225670678151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1150536412229383077319 rfl
  have hInt4 : (-562126527225670678151 : Int) * 1099511627776 ≤ (-66903211773 : Int) * 9238191061065182712604 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8087654648835799635284 rfl
  have hBridge5 : (rup q11EdgeS003G022082P03AtanRatio) = N3.frac (-66903211773) 1099511627776 := root129_rup_cert (-66903211773 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G022082P03AtanUp = N3.frac (-66903211773) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-66903211773 : Int) * 1099511627776 = (-66903211773 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G022082P03AtanRatio) = q11EdgeS003G022082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G022082P03AtanH0 : Rat := ((1246718416997631725016350762894993243685866355008887062465414022857712806683698200419602451618047223497234022706033385171 : Rat) / (495 * 2 ^ 390))
def q11EdgeS003G022082P03AtanH1 : Rat := ((1373660102665589847321314416159352394446766348704322411087149096747025250717991713480562104841261 : Rat) / (495 * 2 ^ 312))
def q11EdgeS003G022082P03AtanH2 : Rat := ((2725884267006733693338876983035599962262856509555033954050834367290849491 : Rat) / (495 * 2 ^ 234))
def q11EdgeS003G022082P03AtanH3 : Rat := ((9017078868441501101192272320357054713382425001535 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G022082P03AtanH4 : Rat := ((3314474914512457672931063 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G022082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G022082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G022082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G022082P03AtanP1 : Rat := ((1119009936419173056769 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G022082P03AtanP2 : Rat := ((1252183237804841727031712165089067296719361 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G022082P03AtanP3 : Rat := ((1401205485321150196881444848014862515241772668479902075914404609 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G022082P03AtanP4 : Rat := ((1567962861039416807702249686638402438269171600339414141780163652798024694753192248321 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G022082P03AtanP5 : Rat := ((1754566021439342480826377848782886631936121189300896882402591678907661788154606004654222068205429277934849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G022082P03AtanP6 : Rat := ((1963376812094080059861358280483824223938607563852091440784412285158551846408019558008519453210097556365808588333463138960442881 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G022082P03AtanH6_exact : hsum (-q11EdgeS003G022082P03AtanDown ^ 2) 6 0 = q11EdgeS003G022082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G022082P03AtanDown = N3.frac (-33451605887) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33451605887 : Int) * (-33451605887 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1119009936419173056769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanDown) = N3.frac (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P03AtanDown ^ 2) = (q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanDown) := pow_two q11EdgeS003G022082P03AtanDown
  have hBridge8 : (q11EdgeS003G022082P03AtanDown ^ 2) = N3.frac (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P03AtanDown ^ 2)) = N3.frac (-1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G022082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G022082P03AtanH5_exact : hsum (-q11EdgeS003G022082P03AtanDown ^ 2) 5 1 = q11EdgeS003G022082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G022082P03AtanDown = N3.frac (-33451605887) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33451605887 : Int) * (-33451605887 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1119009936419173056769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanDown) = N3.frac (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P03AtanDown ^ 2) = (q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanDown) := pow_two q11EdgeS003G022082P03AtanDown
  have hBridge8 : (q11EdgeS003G022082P03AtanDown ^ 2) = N3.frac (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P03AtanDown ^ 2)) = N3.frac (-1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1119009936419173056769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P03AtanDown ^ 2)) * q11EdgeS003G022082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082P03AtanDown ^ 2)) * q11EdgeS003G022082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G022082P03AtanDown ^ 2)) * q11EdgeS003G022082P03AtanH6)) = q11EdgeS003G022082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P03AtanDown ^ 2) 5 0 q11EdgeS003G022082P03AtanH6 q11EdgeS003G022082P03AtanH5 q11EdgeS003G022082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_64acf6952dd40df7 : q11EdgeS003G022082P03AtanH4 = N3.frac (3314474914512457672931063) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G022082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P03AtanH4_exact : hsum (-q11EdgeS003G022082P03AtanDown ^ 2) 4 2 = q11EdgeS003G022082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G022082P03AtanDown = N3.frac (-33451605887) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33451605887 : Int) * (-33451605887 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1119009936419173056769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanDown) = N3.frac (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P03AtanDown ^ 2) = (q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanDown) := pow_two q11EdgeS003G022082P03AtanDown
  have hBridge8 : (q11EdgeS003G022082P03AtanDown ^ 2) = N3.frac (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P03AtanDown ^ 2)) = N3.frac (-1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P03AtanH4 = N3.frac (3314474914512457672931063) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_64acf6952dd40df7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1119009936419173056769 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1119009936419173056769 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P03AtanDown ^ 2)) * q11EdgeS003G022082P03AtanH5) = N3.frac (-1119009936419173056769) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1119009936419173056769 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3314474914512457672931063 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082P03AtanDown ^ 2)) * q11EdgeS003G022082P03AtanH5)) = N3.frac (3314474914512457672931063) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3314474914512457672931063 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3314474914512457672931063 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G022082P03AtanDown ^ 2)) * q11EdgeS003G022082P03AtanH5)) = q11EdgeS003G022082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P03AtanDown ^ 2) 4 1 q11EdgeS003G022082P03AtanH5 q11EdgeS003G022082P03AtanH4 q11EdgeS003G022082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_07990fbeff614994 : q11EdgeS003G022082P03AtanH3 = N3.frac (9017078868441501101192272320357054713382425001535) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G022082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P03AtanH3_exact : hsum (-q11EdgeS003G022082P03AtanDown ^ 2) 3 3 = q11EdgeS003G022082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G022082P03AtanDown = N3.frac (-33451605887) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33451605887 : Int) * (-33451605887 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1119009936419173056769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanDown) = N3.frac (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P03AtanDown ^ 2) = (q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanDown) := pow_two q11EdgeS003G022082P03AtanDown
  have hBridge8 : (q11EdgeS003G022082P03AtanDown ^ 2) = N3.frac (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P03AtanDown ^ 2)) = N3.frac (-1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P03AtanH3 = N3.frac (9017078868441501101192272320357054713382425001535) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_07990fbeff614994
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P03AtanH4 = N3.frac (3314474914512457672931063) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_64acf6952dd40df7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1119009936419173056769 : Int) * (3314474914512457672931063 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3708930363351529313289654582135210105522515447 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P03AtanDown ^ 2)) * q11EdgeS003G022082P03AtanH4) = N3.frac (-3708930363351529313289654582135210105522515447) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3708930363351529313289654582135210105522515447 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9017078868441501101192272320357054713382425001535 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082P03AtanDown ^ 2)) * q11EdgeS003G022082P03AtanH4)) = N3.frac (9017078868441501101192272320357054713382425001535) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9017078868441501101192272320357054713382425001535 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9017078868441501101192272320357054713382425001535 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G022082P03AtanDown ^ 2)) * q11EdgeS003G022082P03AtanH4)) = q11EdgeS003G022082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P03AtanDown ^ 2) 3 2 q11EdgeS003G022082P03AtanH4 q11EdgeS003G022082P03AtanH3 q11EdgeS003G022082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a67d935d1c8bf615 : q11EdgeS003G022082P03AtanH2 = N3.frac (2725884267006733693338876983035599962262856509555033954050834367290849491) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G022082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P03AtanH2_exact : hsum (-q11EdgeS003G022082P03AtanDown ^ 2) 2 4 = q11EdgeS003G022082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G022082P03AtanDown = N3.frac (-33451605887) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33451605887 : Int) * (-33451605887 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1119009936419173056769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanDown) = N3.frac (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P03AtanDown ^ 2) = (q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanDown) := pow_two q11EdgeS003G022082P03AtanDown
  have hBridge8 : (q11EdgeS003G022082P03AtanDown ^ 2) = N3.frac (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P03AtanDown ^ 2)) = N3.frac (-1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P03AtanH2 = N3.frac (2725884267006733693338876983035599962262856509555033954050834367290849491) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a67d935d1c8bf615
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P03AtanH3 = N3.frac (9017078868441501101192272320357054713382425001535) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_07990fbeff614994
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1119009936419173056769 : Int) * (9017078868441501101192272320357054713382425001535 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-1441457264465913297057267685220423381556528684887824358705045066734345 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P03AtanDown ^ 2)) * q11EdgeS003G022082P03AtanH3) = N3.frac (-1441457264465913297057267685220423381556528684887824358705045066734345) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-1441457264465913297057267685220423381556528684887824358705045066734345 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2725884267006733693338876983035599962262856509555033954050834367290849491 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082P03AtanDown ^ 2)) * q11EdgeS003G022082P03AtanH3)) = N3.frac (2725884267006733693338876983035599962262856509555033954050834367290849491) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2725884267006733693338876983035599962262856509555033954050834367290849491 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2725884267006733693338876983035599962262856509555033954050834367290849491 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G022082P03AtanDown ^ 2)) * q11EdgeS003G022082P03AtanH3)) = q11EdgeS003G022082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P03AtanDown ^ 2) 2 3 q11EdgeS003G022082P03AtanH3 q11EdgeS003G022082P03AtanH2 q11EdgeS003G022082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fc5036c0af8758db : q11EdgeS003G022082P03AtanH1 = N3.frac (1373660102665589847321314416159352394446766348704322411087149096747025250717991713480562104841261) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G022082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P03AtanH1_exact : hsum (-q11EdgeS003G022082P03AtanDown ^ 2) 1 5 = q11EdgeS003G022082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G022082P03AtanDown = N3.frac (-33451605887) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33451605887 : Int) * (-33451605887 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1119009936419173056769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanDown) = N3.frac (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P03AtanDown ^ 2) = (q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanDown) := pow_two q11EdgeS003G022082P03AtanDown
  have hBridge8 : (q11EdgeS003G022082P03AtanDown ^ 2) = N3.frac (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P03AtanDown ^ 2)) = N3.frac (-1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P03AtanH1 = N3.frac (1373660102665589847321314416159352394446766348704322411087149096747025250717991713480562104841261) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fc5036c0af8758db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P03AtanH2 = N3.frac (2725884267006733693338876983035599962262856509555033954050834367290849491) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a67d935d1c8bf615
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1119009936419173056769 : Int) * (2725884267006733693338876983035599962262856509555033954050834367290849491 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-3050291580309229222351917895241741918258050470863944542780064544639806914061766026425177754579 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P03AtanDown ^ 2)) * q11EdgeS003G022082P03AtanH2) = N3.frac (-3050291580309229222351917895241741918258050470863944542780064544639806914061766026425177754579) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-3050291580309229222351917895241741918258050470863944542780064544639806914061766026425177754579 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1373660102665589847321314416159352394446766348704322411087149096747025250717991713480562104841261 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082P03AtanDown ^ 2)) * q11EdgeS003G022082P03AtanH2)) = N3.frac (1373660102665589847321314416159352394446766348704322411087149096747025250717991713480562104841261) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1373660102665589847321314416159352394446766348704322411087149096747025250717991713480562104841261 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1373660102665589847321314416159352394446766348704322411087149096747025250717991713480562104841261 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G022082P03AtanDown ^ 2)) * q11EdgeS003G022082P03AtanH2)) = q11EdgeS003G022082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P03AtanDown ^ 2) 1 4 q11EdgeS003G022082P03AtanH2 q11EdgeS003G022082P03AtanH1 q11EdgeS003G022082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_839b9bf3cda58b5d : q11EdgeS003G022082P03AtanH0 = N3.frac (1246718416997631725016350762894993243685866355008887062465414022857712806683698200419602451618047223497234022706033385171) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G022082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P03AtanH0_exact : hsum (-q11EdgeS003G022082P03AtanDown ^ 2) 0 6 = q11EdgeS003G022082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G022082P03AtanDown = N3.frac (-33451605887) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33451605887 : Int) * (-33451605887 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1119009936419173056769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanDown) = N3.frac (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G022082P03AtanDown ^ 2) = (q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanDown) := pow_two q11EdgeS003G022082P03AtanDown
  have hBridge8 : (q11EdgeS003G022082P03AtanDown ^ 2) = N3.frac (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G022082P03AtanDown ^ 2)) = N3.frac (-1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G022082P03AtanH0 = N3.frac (1246718416997631725016350762894993243685866355008887062465414022857712806683698200419602451618047223497234022706033385171) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_839b9bf3cda58b5d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G022082P03AtanH1 = N3.frac (1373660102665589847321314416159352394446766348704322411087149096747025250717991713480562104841261) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fc5036c0af8758db
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1119009936419173056769 : Int) * (1373660102665589847321314416159352394446766348704322411087149096747025250717991713480562104841261 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-1537139304145376428649227477556441659059785079458287975187912188791659037333431750001503336706904003519952026886545709 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G022082P03AtanDown ^ 2)) * q11EdgeS003G022082P03AtanH1) = N3.frac (-1537139304145376428649227477556441659059785079458287975187912188791659037333431750001503336706904003519952026886545709) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-1537139304145376428649227477556441659059785079458287975187912188791659037333431750001503336706904003519952026886545709 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1246718416997631725016350762894993243685866355008887062465414022857712806683698200419602451618047223497234022706033385171 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082P03AtanDown ^ 2)) * q11EdgeS003G022082P03AtanH1)) = N3.frac (1246718416997631725016350762894993243685866355008887062465414022857712806683698200419602451618047223497234022706033385171) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1246718416997631725016350762894993243685866355008887062465414022857712806683698200419602451618047223497234022706033385171 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1246718416997631725016350762894993243685866355008887062465414022857712806683698200419602451618047223497234022706033385171 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G022082P03AtanDown ^ 2)) * q11EdgeS003G022082P03AtanH1)) = q11EdgeS003G022082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G022082P03AtanDown ^ 2) 0 5 q11EdgeS003G022082P03AtanH1 q11EdgeS003G022082P03AtanH0 q11EdgeS003G022082P03AtanH1_exact hBridge33
theorem q11EdgeS003G022082P03AtanP0_exact : (q11EdgeS003G022082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G022082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G022082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G022082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_987dea8b792fe592 : q11EdgeS003G022082P03AtanP1 = N3.frac (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G022082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P03AtanP1_exact : (q11EdgeS003G022082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G022082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G022082P03AtanP1 = N3.frac (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_987dea8b792fe592
  have hBridge2 : q11EdgeS003G022082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G022082P03AtanDown = N3.frac (-33451605887) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33451605887 : Int) * (-33451605887 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1119009936419173056769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanDown) = N3.frac (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P03AtanDown ^ 2) = (q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanDown) := pow_two q11EdgeS003G022082P03AtanDown
  have hBridge10 : (q11EdgeS003G022082P03AtanDown ^ 2) = N3.frac (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1119009936419173056769 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1119009936419173056769 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P03AtanP0 * (q11EdgeS003G022082P03AtanDown ^ 2)) = N3.frac (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1119009936419173056769 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1119009936419173056769 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P03AtanP0 * (q11EdgeS003G022082P03AtanDown ^ 2)) = q11EdgeS003G022082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P03AtanDown ^ 2) 0 q11EdgeS003G022082P03AtanP0 q11EdgeS003G022082P03AtanP1 q11EdgeS003G022082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_664f7850e5ea1622 : q11EdgeS003G022082P03AtanP2 = N3.frac (1252183237804841727031712165089067296719361) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G022082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P03AtanP2_exact : (q11EdgeS003G022082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G022082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G022082P03AtanP2 = N3.frac (1252183237804841727031712165089067296719361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_664f7850e5ea1622
  have hBridge2 : q11EdgeS003G022082P03AtanP1 = N3.frac (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_987dea8b792fe592
  have hBridge3 : q11EdgeS003G022082P03AtanDown = N3.frac (-33451605887) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33451605887 : Int) * (-33451605887 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1119009936419173056769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanDown) = N3.frac (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P03AtanDown ^ 2) = (q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanDown) := pow_two q11EdgeS003G022082P03AtanDown
  have hBridge10 : (q11EdgeS003G022082P03AtanDown ^ 2) = N3.frac (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1119009936419173056769 : Int) * (1119009936419173056769 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1252183237804841727031712165089067296719361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P03AtanP1 * (q11EdgeS003G022082P03AtanDown ^ 2)) = N3.frac (1252183237804841727031712165089067296719361) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1252183237804841727031712165089067296719361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1252183237804841727031712165089067296719361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P03AtanP1 * (q11EdgeS003G022082P03AtanDown ^ 2)) = q11EdgeS003G022082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P03AtanDown ^ 2) 1 q11EdgeS003G022082P03AtanP1 q11EdgeS003G022082P03AtanP2 q11EdgeS003G022082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_032721573bf84550 : q11EdgeS003G022082P03AtanP3 = N3.frac (1401205485321150196881444848014862515241772668479902075914404609) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G022082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P03AtanP3_exact : (q11EdgeS003G022082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G022082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G022082P03AtanP3 = N3.frac (1401205485321150196881444848014862515241772668479902075914404609) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_032721573bf84550
  have hBridge2 : q11EdgeS003G022082P03AtanP2 = N3.frac (1252183237804841727031712165089067296719361) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_664f7850e5ea1622
  have hBridge3 : q11EdgeS003G022082P03AtanDown = N3.frac (-33451605887) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33451605887 : Int) * (-33451605887 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1119009936419173056769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanDown) = N3.frac (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P03AtanDown ^ 2) = (q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanDown) := pow_two q11EdgeS003G022082P03AtanDown
  have hBridge10 : (q11EdgeS003G022082P03AtanDown ^ 2) = N3.frac (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1252183237804841727031712165089067296719361 : Int) * (1119009936419173056769 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1401205485321150196881444848014862515241772668479902075914404609 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P03AtanP2 * (q11EdgeS003G022082P03AtanDown ^ 2)) = N3.frac (1401205485321150196881444848014862515241772668479902075914404609) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1401205485321150196881444848014862515241772668479902075914404609 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1401205485321150196881444848014862515241772668479902075914404609 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P03AtanP2 * (q11EdgeS003G022082P03AtanDown ^ 2)) = q11EdgeS003G022082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P03AtanDown ^ 2) 2 q11EdgeS003G022082P03AtanP2 q11EdgeS003G022082P03AtanP3 q11EdgeS003G022082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_463e12d85c493a42 : q11EdgeS003G022082P03AtanP4 = N3.frac (1567962861039416807702249686638402438269171600339414141780163652798024694753192248321) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G022082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P03AtanP4_exact : (q11EdgeS003G022082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G022082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G022082P03AtanP4 = N3.frac (1567962861039416807702249686638402438269171600339414141780163652798024694753192248321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_463e12d85c493a42
  have hBridge2 : q11EdgeS003G022082P03AtanP3 = N3.frac (1401205485321150196881444848014862515241772668479902075914404609) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_032721573bf84550
  have hBridge3 : q11EdgeS003G022082P03AtanDown = N3.frac (-33451605887) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33451605887 : Int) * (-33451605887 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1119009936419173056769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanDown) = N3.frac (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P03AtanDown ^ 2) = (q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanDown) := pow_two q11EdgeS003G022082P03AtanDown
  have hBridge10 : (q11EdgeS003G022082P03AtanDown ^ 2) = N3.frac (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1401205485321150196881444848014862515241772668479902075914404609 : Int) * (1119009936419173056769 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1567962861039416807702249686638402438269171600339414141780163652798024694753192248321 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P03AtanP3 * (q11EdgeS003G022082P03AtanDown ^ 2)) = N3.frac (1567962861039416807702249686638402438269171600339414141780163652798024694753192248321) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1567962861039416807702249686638402438269171600339414141780163652798024694753192248321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1567962861039416807702249686638402438269171600339414141780163652798024694753192248321 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P03AtanP3 * (q11EdgeS003G022082P03AtanDown ^ 2)) = q11EdgeS003G022082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P03AtanDown ^ 2) 3 q11EdgeS003G022082P03AtanP3 q11EdgeS003G022082P03AtanP4 q11EdgeS003G022082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a247148e7d0fc95e : q11EdgeS003G022082P03AtanP5 = N3.frac (1754566021439342480826377848782886631936121189300896882402591678907661788154606004654222068205429277934849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G022082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P03AtanP5_exact : (q11EdgeS003G022082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G022082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G022082P03AtanP5 = N3.frac (1754566021439342480826377848782886631936121189300896882402591678907661788154606004654222068205429277934849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a247148e7d0fc95e
  have hBridge2 : q11EdgeS003G022082P03AtanP4 = N3.frac (1567962861039416807702249686638402438269171600339414141780163652798024694753192248321) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_463e12d85c493a42
  have hBridge3 : q11EdgeS003G022082P03AtanDown = N3.frac (-33451605887) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33451605887 : Int) * (-33451605887 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1119009936419173056769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanDown) = N3.frac (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P03AtanDown ^ 2) = (q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanDown) := pow_two q11EdgeS003G022082P03AtanDown
  have hBridge10 : (q11EdgeS003G022082P03AtanDown ^ 2) = N3.frac (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1567962861039416807702249686638402438269171600339414141780163652798024694753192248321 : Int) * (1119009936419173056769 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1754566021439342480826377848782886631936121189300896882402591678907661788154606004654222068205429277934849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P03AtanP4 * (q11EdgeS003G022082P03AtanDown ^ 2)) = N3.frac (1754566021439342480826377848782886631936121189300896882402591678907661788154606004654222068205429277934849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1754566021439342480826377848782886631936121189300896882402591678907661788154606004654222068205429277934849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1754566021439342480826377848782886631936121189300896882402591678907661788154606004654222068205429277934849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P03AtanP4 * (q11EdgeS003G022082P03AtanDown ^ 2)) = q11EdgeS003G022082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P03AtanDown ^ 2) 4 q11EdgeS003G022082P03AtanP4 q11EdgeS003G022082P03AtanP5 q11EdgeS003G022082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_678429c8892ade9c : q11EdgeS003G022082P03AtanP6 = N3.frac (1963376812094080059861358280483824223938607563852091440784412285158551846408019558008519453210097556365808588333463138960442881) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G022082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P03AtanP6_exact : (q11EdgeS003G022082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G022082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G022082P03AtanP6 = N3.frac (1963376812094080059861358280483824223938607563852091440784412285158551846408019558008519453210097556365808588333463138960442881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_678429c8892ade9c
  have hBridge2 : q11EdgeS003G022082P03AtanP5 = N3.frac (1754566021439342480826377848782886631936121189300896882402591678907661788154606004654222068205429277934849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a247148e7d0fc95e
  have hBridge3 : q11EdgeS003G022082P03AtanDown = N3.frac (-33451605887) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33451605887 : Int) * (-33451605887 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1119009936419173056769 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanDown) = N3.frac (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G022082P03AtanDown ^ 2) = (q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanDown) := pow_two q11EdgeS003G022082P03AtanDown
  have hBridge10 : (q11EdgeS003G022082P03AtanDown ^ 2) = N3.frac (1119009936419173056769) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1754566021439342480826377848782886631936121189300896882402591678907661788154606004654222068205429277934849 : Int) * (1119009936419173056769 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1963376812094080059861358280483824223938607563852091440784412285158551846408019558008519453210097556365808588333463138960442881 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G022082P03AtanP5 * (q11EdgeS003G022082P03AtanDown ^ 2)) = N3.frac (1963376812094080059861358280483824223938607563852091440784412285158551846408019558008519453210097556365808588333463138960442881) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1963376812094080059861358280483824223938607563852091440784412285158551846408019558008519453210097556365808588333463138960442881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1963376812094080059861358280483824223938607563852091440784412285158551846408019558008519453210097556365808588333463138960442881 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G022082P03AtanP5 * (q11EdgeS003G022082P03AtanDown ^ 2)) = q11EdgeS003G022082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G022082P03AtanDown ^ 2) 5 q11EdgeS003G022082P03AtanP5 q11EdgeS003G022082P03AtanP6 q11EdgeS003G022082P03AtanP5_exact hBridge19
def q11EdgeS003G022082P03AtanSeries : QI := ⟨((-163858268242579516841709300460852371239882961030598128523825243637456422311179620709056228250064207307514567184878338224174980987105292920014434574299557009 : Rat) / (6435 * 2 ^ 507)), ((-163858268240127248216710756612830252043836591683583582557456515342479162340701801288228945498125766510582268678529338470014975329375141831208700587205202799 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS003G022082P03AtanShifted : QI := ⟨((47365156632967585840709186882958735025185551885027953910629831439935677862226475992403194751504380578300936992943112921056492853108075106674179229996539968890110931665471 : Rat) / (613689422607421875 * 2 ^ 507)), ((47365156633201452401682449345560006412956328397744291086548824029499692600507822722537598907501050869406665364147775361021177372465234573168117497402792254952383125880257 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS003G022082P03AtanPositive : QI := ⟨((356537134425331208905044821648186478954814193608602084434652737191772230428661779199347967981796649874989903169575946290942920274363240862921164240505531966299795301368383 : Rat) / (613689422607421875 * 2 ^ 507)), ((356537134425565075467303745033749888583157167124436439221931232440411386885712961131734485234708852439085978406266277264310067917033440432988363802215542339782610041667009 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS003G022082P03AtanValue : QI := ⟨((762286381333 : Rat) / 549755813888), ((381143190667 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_3ae129b6055f1b92 : q11EdgeS003G022082P03AtanSeries.lo = N3.frac (-163858268242579516841709300460852371239882961030598128523825243637456422311179620709056228250064207307514567184878338224174980987105292920014434574299557009) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e2aff084388bbc5e : q11EdgeS003G022082P03AtanSeries.hi = N3.frac (-163858268240127248216710756612830252043836591683583582557456515342479162340701801288228945498125766510582268678529338470014975329375141831208700587205202799) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P03AtanSeries_exact : atser q11EdgeS003G022082P03AtanRatio = q11EdgeS003G022082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G022082P03AtanRatio q11EdgeS003G022082P03AtanDown q11EdgeS003G022082P03AtanUp q11EdgeS003G022082P03AtanH0 q11EdgeS003G022082P03AtanP6 q11EdgeS003G022082P03AtanSeries
    q11EdgeS003G022082P03AtanDown_exact q11EdgeS003G022082P03AtanUp_exact q11EdgeS003G022082P03AtanH0_exact q11EdgeS003G022082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P03AtanDown = N3.frac (-33451605887) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G022082P03AtanUp = N3.frac (-66903211773) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G022082P03AtanH0 = N3.frac (1246718416997631725016350762894993243685866355008887062465414022857712806683698200419602451618047223497234022706033385171) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_839b9bf3cda58b5d
  have hBridge7 : q11EdgeS003G022082P03AtanP6 = N3.frac (1963376812094080059861358280483824223938607563852091440784412285158551846408019558008519453210097556365808588333463138960442881) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_678429c8892ade9c
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-33451605887 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33451605886 rfl
  have hBridge11 : q11EdgeS003G022082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-33451605887 : Int) * (1246718416997631725016350762894993243685866355008887062465414022857712806683698200419602451618047223497234022706033385171 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (-41704733137469298277614924351315097153307352539910518396086180460919418287415691668087679240745901176984078362169838057804762101677 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanH0) = N3.frac (-41704733137469298277614924351315097153307352539910518396086180460919418287415691668087679240745901176984078362169838057804762101677) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G022082P03AtanDown) = N3.frac (33451605887) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-33451605887) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (33451605887 : Int) * (1963376812094080059861358280483824223938607563852091440784412285158551846408019558008519453210097556365808588333463138960442881 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (65678107325845621328307525059248891617777931109537350437806157896044935673697226850688927337156920464370796899010835058346650138186840447 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G022082P03AtanDown) * q11EdgeS003G022082P03AtanP6) = N3.frac (65678107325845621328307525059248891617777931109537350437806157896044935673697226850688927337156920464370796899010835058346650138186840447) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (65678107325845621328307525059248891617777931109537350437806157896044935673697226850688927337156920464370796899010835058346650138186840447 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (65678107325845621328307525059248891617777931109537350437806157896044935673697226850688927337156920464370796899010835058346650138186840447 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G022082P03AtanDown) * q11EdgeS003G022082P03AtanP6) / (13 : Rat)) = N3.frac (65678107325845621328307525059248891617777931109537350437806157896044935673697226850688927337156920464370796899010835058346650138186840447) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-41704733137469298277614924351315097153307352539910518396086180460919418287415691668087679240745901176984078362169838057804762101677 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (65678107325845621328307525059248891617777931109537350437806157896044935673697226850688927337156920464370796899010835058346650138186840447 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-163858268242579516841709300460852371239882961030598128523825243637456422311179620709056228250064207307514567184878338224174980987105292920014434574299557009 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanH0) - (((-q11EdgeS003G022082P03AtanDown) * q11EdgeS003G022082P03AtanP6) / (13 : Rat))) = N3.frac (-163858268242579516841709300460852371239882961030598128523825243637456422311179620709056228250064207307514567184878338224174980987105292920014434574299557009) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-41704733137469298277614924351315097153307352539910518396086180460919418287415691668087679240745901176984078362169838057804762101677 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (65678107325845621328307525059248891617777931109537350437806157896044935673697226850688927337156920464370796899010835058346650138186840447 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-163858268242579451820383047873687256215433152374195426923673445195479488883083303624569911289809625125476503399527078497086050966378585156830797769327514479 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanH0) + (((-q11EdgeS003G022082P03AtanDown) * q11EdgeS003G022082P03AtanP6) / (13 : Rat))) = N3.frac (-163858268242579451820383047873687256215433152374195426923673445195479488883083303624569911289809625125476503399527078497086050966378585156830797769327514479) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-66903211773 : Int) * 549755813888 - (-33451605887 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G022082P03AtanUp - q11EdgeS003G022082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-163858268242579451820383047873687256215433152374195426923673445195479488883083303624569911289809625125476503399527078497086050966378585156830797769327514479 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-163858268240127248216710756612830252043836591683583582557456515342479162340701801288228945498125766510582268678529338470014975329375141831208700587205202799 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanH0) + (((-q11EdgeS003G022082P03AtanDown) * q11EdgeS003G022082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G022082P03AtanUp - q11EdgeS003G022082P03AtanDown)) = N3.frac (-163858268240127248216710756612830252043836591683583582557456515342479162340701801288228945498125766510582268678529338470014975329375141831208700587205202799) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G022082P03AtanSeries.lo = N3.frac (-163858268242579516841709300460852371239882961030598128523825243637456422311179620709056228250064207307514567184878338224174980987105292920014434574299557009) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3ae129b6055f1b92
  have hBridge53 : q11EdgeS003G022082P03AtanSeries.hi = N3.frac (-163858268240127248216710756612830252043836591683583582557456515342479162340701801288228945498125766510582268678529338470014975329375141831208700587205202799) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e2aff084388bbc5e
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-163858268242579516841709300460852371239882961030598128523825243637456422311179620709056228250064207307514567184878338224174980987105292920014434574299557009 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-163858268242579516841709300460852371239882961030598128523825243637456422311179620709056228250064207307514567184878338224174980987105292920014434574299557009 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanH0) - (((-q11EdgeS003G022082P03AtanDown) * q11EdgeS003G022082P03AtanP6) / (13 : Rat))) = q11EdgeS003G022082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-163858268240127248216710756612830252043836591683583582557456515342479162340701801288228945498125766510582268678529338470014975329375141831208700587205202799 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-163858268240127248216710756612830252043836591683583582557456515342479162340701801288228945498125766510582268678529338470014975329375141831208700587205202799 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G022082P03AtanDown * q11EdgeS003G022082P03AtanH0) + (((-q11EdgeS003G022082P03AtanDown) * q11EdgeS003G022082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G022082P03AtanUp - q11EdgeS003G022082P03AtanDown)) = q11EdgeS003G022082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4716096f067284bc : q11EdgeS003G022082P03AtanShifted.lo = N3.frac (47365156632967585840709186882958735025185551885027953910629831439935677862226475992403194751504380578300936992943112921056492853108075106674179229996539968890110931665471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_339d0e6cc688e3e5 : q11EdgeS003G022082P03AtanShifted.hi = N3.frac (47365156633201452401682449345560006412956328397744291086548824029499692600507822722537598907501050869406665364147775361021177372465234573168117497402792254952383125880257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P03AtanShifted_exact : atanS q11EdgeS003G022082P03AtanReduced = q11EdgeS003G022082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G022082P03AtanReduced q11EdgeS003G022082P03AtanRatio q11EdgeS003G022082P03AtanIndex q11EdgeS003G022082P03AtanSeries q11EdgeS003G022082P03AtanShifted
    q11EdgeS003G022082P03AtanIndex_exact q11EdgeS003G022082P03AtanRatio_exact q11EdgeS003G022082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G022082P03AtanSeries.lo = N3.frac (-163858268242579516841709300460852371239882961030598128523825243637456422311179620709056228250064207307514567184878338224174980987105292920014434574299557009) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3ae129b6055f1b92
  have hBridge9 : q11EdgeS003G022082P03AtanSeries.hi = N3.frac (-163858268240127248216710756612830252043836591683583582557456515342479162340701801288228945498125766510582268678529338470014975329375141831208700587205202799) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e2aff084388bbc5e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-163858268242579516841709300460852371239882961030598128523825243637456422311179620709056228250064207307514567184878338224174980987105292920014434574299557009 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (47365156632967585840709186882958735025185551885027953910629831439935677862226475992403194751504380578300936992943112921056492853108075106674179229996539968890110931665471 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G022082P03AtanSeries.lo) = N3.frac (47365156632967585840709186882958735025185551885027953910629831439935677862226475992403194751504380578300936992943112921056492853108075106674179229996539968890110931665471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-163858268240127248216710756612830252043836591683583582557456515342479162340701801288228945498125766510582268678529338470014975329375141831208700587205202799 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (47365156633201452401682449345560006412956328397744291086548824029499692600507822722537598907501050869406665364147775361021177372465234573168117497402792254952383125880257 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G022082P03AtanSeries.hi) = N3.frac (47365156633201452401682449345560006412956328397744291086548824029499692600507822722537598907501050869406665364147775361021177372465234573168117497402792254952383125880257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G022082P03AtanShifted.lo = N3.frac (47365156632967585840709186882958735025185551885027953910629831439935677862226475992403194751504380578300936992943112921056492853108075106674179229996539968890110931665471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4716096f067284bc
  have hBridge21 : q11EdgeS003G022082P03AtanShifted.hi = N3.frac (47365156633201452401682449345560006412956328397744291086548824029499692600507822722537598907501050869406665364147775361021177372465234573168117497402792254952383125880257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_339d0e6cc688e3e5
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (47365156632967585840709186882958735025185551885027953910629831439935677862226475992403194751504380578300936992943112921056492853108075106674179229996539968890110931665471 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (47365156632967585840709186882958735025185551885027953910629831439935677862226475992403194751504380578300936992943112921056492853108075106674179229996539968890110931665471 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G022082P03AtanSeries.lo) = q11EdgeS003G022082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (47365156633201452401682449345560006412956328397744291086548824029499692600507822722537598907501050869406665364147775361021177372465234573168117497402792254952383125880257 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (47365156633201452401682449345560006412956328397744291086548824029499692600507822722537598907501050869406665364147775361021177372465234573168117497402792254952383125880257 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G022082P03AtanSeries.hi) = q11EdgeS003G022082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G022082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e9244149b4143492 : q11EdgeS003G022082P03AtanPositive.lo = N3.frac (356537134425331208905044821648186478954814193608602084434652737191772230428661779199347967981796649874989903169575946290942920274363240862921164240505531966299795301368383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_593dad9f4ba31fac : q11EdgeS003G022082P03AtanPositive.hi = N3.frac (356537134425565075467303745033749888583157167124436439221931232440411386885712961131734485234708852439085978406266277264310067917033440432988363802215542339782610041667009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G022082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G022082P03AtanPositive_exact : atanP q11EdgeS003G022082P03AtanMagnitude = q11EdgeS003G022082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G022082P03AtanMagnitude q11EdgeS003G022082P03AtanReduced q11EdgeS003G022082P03AtanShifted q11EdgeS003G022082P03AtanPositive
    q11EdgeS003G022082P03AtanReduced_exact q11EdgeS003G022082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P03AtanMagnitude = N3.frac (2206758280675670678151) (411157938362500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (411157938362500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411157938362499999999 rfl
  have hInt7 : (1 : Int) * 411157938362500000000 < (2206758280675670678151 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1795600342313170678150 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G022082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G022082P03AtanShifted.lo = N3.frac (47365156632967585840709186882958735025185551885027953910629831439935677862226475992403194751504380578300936992943112921056492853108075106674179229996539968890110931665471) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4716096f067284bc
  have hBridge24 : q11EdgeS003G022082P03AtanShifted.hi = N3.frac (47365156633201452401682449345560006412956328397744291086548824029499692600507822722537598907501050869406665364147775361021177372465234573168117497402792254952383125880257) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_339d0e6cc688e3e5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (47365156633201452401682449345560006412956328397744291086548824029499692600507822722537598907501050869406665364147775361021177372465234573168117497402792254952383125880257 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (356537134425331208905044821648186478954814193608602084434652737191772230428661779199347967981796649874989903169575946290942920274363240862921164240505531966299795301368383 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082P03AtanShifted.hi) = N3.frac (356537134425331208905044821648186478954814193608602084434652737191772230428661779199347967981796649874989903169575946290942920274363240862921164240505531966299795301368383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (47365156632967585840709186882958735025185551885027953910629831439935677862226475992403194751504380578300936992943112921056492853108075106674179229996539968890110931665471 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (356537134425565075467303745033749888583157167124436439221931232440411386885712961131734485234708852439085978406266277264310067917033440432988363802215542339782610041667009 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082P03AtanShifted.lo) = N3.frac (356537134425565075467303745033749888583157167124436439221931232440411386885712961131734485234708852439085978406266277264310067917033440432988363802215542339782610041667009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G022082P03AtanPositive.lo = N3.frac (356537134425331208905044821648186478954814193608602084434652737191772230428661779199347967981796649874989903169575946290942920274363240862921164240505531966299795301368383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e9244149b4143492
  have hBridge46 : q11EdgeS003G022082P03AtanPositive.hi = N3.frac (356537134425565075467303745033749888583157167124436439221931232440411386885712961131734485234708852439085978406266277264310067917033440432988363802215542339782610041667009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_593dad9f4ba31fac
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (356537134425331208905044821648186478954814193608602084434652737191772230428661779199347967981796649874989903169575946290942920274363240862921164240505531966299795301368383 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (356537134425331208905044821648186478954814193608602084434652737191772230428661779199347967981796649874989903169575946290942920274363240862921164240505531966299795301368383 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G022082P03AtanShifted.hi) = q11EdgeS003G022082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (356537134425565075467303745033749888583157167124436439221931232440411386885712961131734485234708852439085978406266277264310067917033440432988363802215542339782610041667009 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (356537134425565075467303745033749888583157167124436439221931232440411386885712961131734485234708852439085978406266277264310067917033440432988363802215542339782610041667009 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G022082P03AtanShifted.lo) = q11EdgeS003G022082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G022082P03AtanValue_exact : atanI q11EdgeS003G022082P03AtanArgument = q11EdgeS003G022082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G022082P03AtanArgument q11EdgeS003G022082P03AtanMagnitude q11EdgeS003G022082P03AtanPositive q11EdgeS003G022082P03AtanValue
    q11EdgeS003G022082P03AtanMagnitude_exact q11EdgeS003G022082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P03AtanArgument = N3.frac (2206758280675670678151) (411157938362500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (411157938362500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411157938362499999999 rfl
  have hInt7 : (0 : Int) * 411157938362500000000 ≤ (2206758280675670678151 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2206758280675670678151 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G022082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G022082P03AtanPositive.lo = N3.frac (356537134425331208905044821648186478954814193608602084434652737191772230428661779199347967981796649874989903169575946290942920274363240862921164240505531966299795301368383) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e9244149b4143492
  have hBridge10 : q11EdgeS003G022082P03AtanPositive.hi = N3.frac (356537134425565075467303745033749888583157167124436439221931232440411386885712961131734485234708852439085978406266277264310067917033440432988363802215542339782610041667009) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_593dad9f4ba31fac
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1524572762666 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (356537134425331208905044821648186478954814193608602084434652737191772230428661779199347967981796649874989903169575946290942920274363240862921164240505531966299795301368383 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 165145121567955734068733515681866554630503958531767514410834312693262957076259500883332081206154393835354176422649999934648218113829927712566593815601907423147272551006208 rfl
  have hInt13 : (356537134425331208905044821648186478954814193608602084434652737191772230428661779199347967981796649874989903169575946290942920274363240862921164240505531966299795301368383 : Int) * 1099511627776 < ((1524572762666 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 91987063024471914045705884941736967641396573283260829343132727757159662306846953714737291890979312845138448239958020780004040746921689771541915401166092576852727448993791 rfl
  have hBridge14 : (rdn q11EdgeS003G022082P03AtanPositive.lo) = N3.frac (1524572762666) 1099511627776 := root129_rdn_cert (1524572762666 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1524572762668 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (356537134425565075467303745033749888583157167124436439221931232440411386885712961131734485234708852439085978406266277264310067917033440432988363802215542339782610041667009 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 165151941527214185196391494382317028365692569660015698527988037186726417116173803430266425771737344701211839127144987494428283664440266030065352420769248891136250147241983 rfl
  have hInt17 : (356537134425565075467303745033749888583157167124436439221931232440411386885712961131734485234708852439085978406266277264310067917033440432988363802215542339782610041667009 : Int) * 1099511627776 ≤ (1524572762668 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 91980243065213462918047906241286493906207962155012645225979003263696202266932651167802947325396361979280785535463033220223975196311351454043156795998751108863749852758016 rfl
  have hBridge18 : (rup q11EdgeS003G022082P03AtanPositive.hi) = N3.frac (1524572762668) 1099511627776 := root129_rup_cert (1524572762668 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G022082P03AtanValue.lo = N3.frac (762286381333) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G022082P03AtanValue.hi = N3.frac (381143190667) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1524572762666 : Int) * 549755813888 = (762286381333 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G022082P03AtanPositive.lo) = q11EdgeS003G022082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1524572762668 : Int) * 274877906944 = (381143190667 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G022082P03AtanPositive.hi) = q11EdgeS003G022082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G022082P03 : EV := ⟨⟨((-167962948797 : Rat) / 549755813888), ((-167962948791 : Rat) / 549755813888)⟩, ⟨((621248645517 : Rat) / 1099511627776), ((621248645523 : Rat) / 1099511627776)⟩, ⟨((762286381333 : Rat) / 549755813888), ((381143190667 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G022082P03AtU_exact : edge q11EdgeS003G022082P03U q11EdgeS003G022082Y = q11EdgeS003G022082P03 := by
  refine q11Edge082_exact q11EdgeS003G022082P03U q11EdgeS003G022082Y q11EdgeS003G022082P03LogArgument q11EdgeS003G022082P03AtanArgument q11EdgeS003G022082P03LogValue q11EdgeS003G022082P03AtanValue q11EdgeS003G022082P03
    q11EdgeS003G022082P03LogArgument_exact q11EdgeS003G022082P03AtanArgument_exact q11EdgeS003G022082P03LogValue_exact q11EdgeS003G022082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G022082P03U = N3.frac (2206758280675670678151) (1275789111615491901250) := rfl
  have hBridge5 : q11EdgeS003G022082Y = N3.frac (328926350690000000) (1020631289292393521) := rfl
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
  have hInt17 : 0 < (1275789111615491901250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1275789111615491901249 rfl
  have hInt18 : (0 : Int) * 1275789111615491901250 ≤ (2206758280675670678151 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2206758280675670678151 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G022082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1020631289292393521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1020631289292393520 rfl
  have hInt22 : (0 : Int) * 1020631289292393521 ≤ (328926350690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328926350690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G022082P03LogValue.lo = N3.frac (621248645517) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G022082P03LogValue.hi = N3.frac (621248645523) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (621248645517 : Int) * (1099511627776 : Int) = (621248645517 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P03LogValue.lo) = N3.frac (621248645517) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (621248645523 : Int) * (1099511627776 : Int) = (621248645523 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P03LogValue.hi) = N3.frac (621248645523) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G022082P03AtanValue.lo = N3.frac (762286381333) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G022082P03AtanValue.hi = N3.frac (381143190667) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((621248645517 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-478262982259 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P03LogValue.lo) - (1 : Rat)) = N3.frac (-478262982259) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1275789111615491901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1402744962811246449362332549120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2206758280675670678151 : Int) * (-478262982259 : Int) * (1402744962811246449362332549120000 : Int) = (-1055410796440689628077458211923109 : Int) * 1275789111615491901250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P03LogValue.lo) - (1 : Rat))) = N3.frac (-1055410796440689628077458211923109) (1402744962811246449362332549120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4383578008785145154257289216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (328926350690000000 : Int) * (762286381333 : Int) * (4383578008785145154257289216 : Int) = (1958875606191792403670078125 : Int) * 1020631289292393521 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G022082Y * q11EdgeS003G022082P03AtanValue.lo) = N3.frac (1958875606191792403670078125) (4383578008785145154257289216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1402744962811246449362332549120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4383578008785145154257289216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1402744962811246449362332549120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1055410796440689628077458211923109 : Int) * 4383578008785145154257289216 + (1958875606191792403670078125 : Int) * 1402744962811246449362332549120000) * (1402744962811246449362332549120000 : Int) = (-428570602459316058903033211923109 : Int) * 1402744962811246449362332549120000 * 4383578008785145154257289216 := rfl
  have hBridge57 : ((q11EdgeS003G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P03AtanValue.lo)) = N3.frac (-428570602459316058903033211923109) (1402744962811246449362332549120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((621248645523 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-478262982253 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P03LogValue.hi) - (1 : Rat)) = N3.frac (-478262982253) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1275789111615491901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1402744962811246449362332549120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2206758280675670678151 : Int) * (-478262982253 : Int) * (1402744962811246449362332549120000 : Int) = (-1055410796427449078393404187854203 : Int) * 1275789111615491901250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P03LogValue.hi) - (1 : Rat))) = N3.frac (-1055410796427449078393404187854203) (1402744962811246449362332549120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1020631289292393521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2191789004392572577128644608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (328926350690000000 : Int) * (381143190667 : Int) * (2191789004392572577128644608 : Int) = (979437803097181070392421875 : Int) * 1020631289292393521 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G022082Y * q11EdgeS003G022082P03AtanValue.hi) = N3.frac (979437803097181070392421875) (2191789004392572577128644608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1402744962811246449362332549120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2191789004392572577128644608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1402744962811246449362332549120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1055410796427449078393404187854203 : Int) * 2191789004392572577128644608 + (979437803097181070392421875 : Int) * 1402744962811246449362332549120000) * (1402744962811246449362332549120000 : Int) = (-428570602445253193342254187854203 : Int) * 1402744962811246449362332549120000 * 2191789004392572577128644608 := rfl
  have hBridge77 : ((q11EdgeS003G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P03AtanValue.hi)) = N3.frac (-428570602445253193342254187854203) (1402744962811246449362332549120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1402744962811246449362332549120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-335925897594 : Int) * 1402744962811246449362332549120000 ≤ (-428570602459316058903033211923109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 846524359855886711290946876604416 rfl
  have hInt80 : (-428570602459316058903033211923109 : Int) * 1099511627776 < ((-335925897594 : Int)+1) * 1402744962811246449362332549120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556220602955359738071385672515583 rfl
  have hBridge81 : (rdn ((q11EdgeS003G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P03AtanValue.lo))) = N3.frac (-335925897594) 1099511627776 := root129_rdn_cert (-335925897594 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1402744962811246449362332549120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-335925897582 : Int)-1) * 1402744962811246449362332549120000 < (-428570602445253193342254187854203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 878613972859371584944807683817471 rfl
  have hInt84 : (-428570602445253193342254187854203 : Int) * 1099511627776 ≤ (-335925897582 : Int) * 1402744962811246449362332549120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 524130989951874864417524865302528 rfl
  have hBridge85 : (rup ((q11EdgeS003G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P03AtanValue.hi))) = N3.frac (-335925897582) 1099511627776 := root129_rup_cert (-335925897582 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G022082P03.g.lo = N3.frac (-167962948797) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-335925897594 : Int) * 549755813888 = (-167962948797 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P03AtanValue.lo))) = q11EdgeS003G022082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G022082P03.g.hi = N3.frac (-167962948791) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-335925897582 : Int) * 549755813888 = (-167962948791 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G022082Y * q11EdgeS003G022082P03AtanValue.hi))) = q11EdgeS003G022082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G022082P03.l.lo = N3.frac (621248645517) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (621248645517 : Int) * 1099511627776 = (621248645517 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P03LogValue.lo) = q11EdgeS003G022082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G022082P03.l.hi = N3.frac (621248645523) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (621248645523 : Int) * 1099511627776 = (621248645523 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G022082P03LogValue.hi) = q11EdgeS003G022082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G022082P03.a.lo = N3.frac (762286381333) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (762286381333 : Int) * 549755813888 = (762286381333 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G022082P03AtanValue.lo = q11EdgeS003G022082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G022082P03.a.hi = N3.frac (381143190667) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (381143190667 : Int) * 274877906944 = (381143190667 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G022082P03AtanValue.hi = q11EdgeS003G022082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G022082P03_exact : edge (q11EdgeS003G022082X - pinnedEdge 3) q11EdgeS003G022082Y = q11EdgeS003G022082P03 := by
  rw [q11EdgeS003G022082P03U_exact]
  exact q11EdgeS003G022082P03AtU_exact

end Li2Lean.P0.Q11Data
end
