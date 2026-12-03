/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G023.Coordinates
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
def q11EdgeS001G023082P05U : Rat := ((238900672522045641997 : Rat) / 156621222666752202500)
def q11EdgeS001G023082P05LogArgument : Rat := ((57377707704409947574642658796059890148009 : Rat) / 24530207389628373898041409538601006250000)
def q11EdgeS001G023082P05AtanArgument : Rat := ((238900672522045641997 : Rat) / 17440652881250000000)
theorem q11EdgeS001G023082P05U_exact : q11EdgeS001G023082X - pinnedEdge 5 = q11EdgeS001G023082P05U := by
  have hBridge1 : q11EdgeS001G023082X = N3.frac (751888484710907638369) (313242445333504405000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156621222666752202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751888484710907638369 : Int) * 32 - (28 : Int) * 313242445333504405000) * (156621222666752202500 : Int) = (238900672522045641997 : Int) * 313242445333504405000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G023082X - pinnedEdge 5) = N3.frac (238900672522045641997) (156621222666752202500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G023082P05U = N3.frac (238900672522045641997) (156621222666752202500) := rfl
  have hInt9 : (156621222666752202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156621222666752202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (238900672522045641997 : Int) * 156621222666752202500 = (238900672522045641997 : Int) * 156621222666752202500 := rfl
  have hBridge12 : (q11EdgeS001G023082X - pinnedEdge 5) = q11EdgeS001G023082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G023082P05LogArgument_exact : q11EdgeS001G023082P05U ^ 2 + q11EdgeS001G023082Y ^ 2 = q11EdgeS001G023082P05LogArgument := by
  have hBridge1 : q11EdgeS001G023082P05U = N3.frac (238900672522045641997) (156621222666752202500) := rfl
  have hInt2 : (156621222666752202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156621222666752202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24530207389628373898041409538601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (238900672522045641997 : Int) * (238900672522045641997 : Int) * (24530207389628373898041409538601006250000 : Int) = (57073531331485693648041096296059890148009 : Int) * 156621222666752202500 * 156621222666752202500 := rfl
  have hBridge6 : (q11EdgeS001G023082P05U * q11EdgeS001G023082P05U) = N3.frac (57073531331485693648041096296059890148009) (24530207389628373898041409538601006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P05U ^ 2) = (q11EdgeS001G023082P05U * q11EdgeS001G023082P05U) := pow_two q11EdgeS001G023082P05U
  have hBridge8 : (q11EdgeS001G023082P05U ^ 2) = N3.frac (57073531331485693648041096296059890148009) (24530207389628373898041409538601006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
  have hInt10 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3924833182340539823686625526176161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6976261152500000 : Int) * (6976261152500000 : Int) * (3924833182340539823686625526176161 : Int) = (48668219667880628256250000000000 : Int) * 62648489066700881 * 62648489066700881 := rfl
  have hBridge14 : (q11EdgeS001G023082Y * q11EdgeS001G023082Y) = N3.frac (48668219667880628256250000000000) (3924833182340539823686625526176161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G023082Y ^ 2) = (q11EdgeS001G023082Y * q11EdgeS001G023082Y) := pow_two q11EdgeS001G023082Y
  have hBridge16 : (q11EdgeS001G023082Y ^ 2) = N3.frac (48668219667880628256250000000000) (3924833182340539823686625526176161) := hBridge15.trans hBridge14
  have hInt17 : (24530207389628373898041409538601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3924833182340539823686625526176161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24530207389628373898041409538601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((57073531331485693648041096296059890148009 : Int) * 3924833182340539823686625526176161 + (48668219667880628256250000000000 : Int) * 24530207389628373898041409538601006250000) * (24530207389628373898041409538601006250000 : Int) = (57377707704409947574642658796059890148009 : Int) * 24530207389628373898041409538601006250000 * 3924833182340539823686625526176161 := rfl
  have hBridge21 : ((q11EdgeS001G023082P05U ^ 2) + (q11EdgeS001G023082Y ^ 2)) = N3.frac (57377707704409947574642658796059890148009) (24530207389628373898041409538601006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G023082P05LogArgument = N3.frac (57377707704409947574642658796059890148009) (24530207389628373898041409538601006250000) := rfl
  have hInt23 : (24530207389628373898041409538601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24530207389628373898041409538601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57377707704409947574642658796059890148009 : Int) * 24530207389628373898041409538601006250000 = (57377707704409947574642658796059890148009 : Int) * 24530207389628373898041409538601006250000 := rfl
  have hBridge26 : ((q11EdgeS001G023082P05U ^ 2) + (q11EdgeS001G023082Y ^ 2)) = q11EdgeS001G023082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G023082P05AtanArgument_exact : q11EdgeS001G023082P05U / q11EdgeS001G023082Y = q11EdgeS001G023082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G023082P05U = N3.frac (238900672522045641997) (156621222666752202500) := rfl
  have hBridge2 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
  have hInt3 : (156621222666752202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17440652881250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6976261152500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (238900672522045641997 : Int) * 62648489066700881 * (17440652881250000000 : Int) = (238900672522045641997 : Int) * 156621222666752202500 * (6976261152500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G023082P05U / q11EdgeS001G023082Y) = N3.frac (238900672522045641997) (17440652881250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G023082P05AtanArgument = N3.frac (238900672522045641997) (17440652881250000000) := rfl
  have hInt10 : (17440652881250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17440652881250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (238900672522045641997 : Int) * 17440652881250000000 = (238900672522045641997 : Int) * 17440652881250000000 := rfl
  have hBridge13 : (q11EdgeS001G023082P05U / q11EdgeS001G023082Y) = q11EdgeS001G023082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G023082P05LogK : Int := 1
def q11EdgeS001G023082P05LogDown : Rat := ((1285913645043 : Rat) / 1099511627776)
def q11EdgeS001G023082P05LogUp : Rat := ((321478411261 : Rat) / 274877906944)
def q11EdgeS001G023082P05LogY : Rat := ((186402017267 : Rat) / 2385425272819)
theorem q11EdgeS001G023082P05LogK_exact : logRed q11EdgeS001G023082P05LogArgument = q11EdgeS001G023082P05LogK := by
  have hBridge1 : q11EdgeS001G023082P05LogArgument = N3.frac (57377707704409947574642658796059890148009) (24530207389628373898041409538601006250000) := rfl
  have hInt2 : (24530207389628373898041409538601006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8088088603914036742224104490426995869111 : Int) * 57377707704409947574642658796059890148009 + (18918551173724069777304713699215288311741 : Int) * 24530207389628373898041409538601006250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G023082P05LogArgument.num = (57377707704409947574642658796059890148009 : Int) ∧ q11EdgeS001G023082P05LogArgument.den = (24530207389628373898041409538601006250000 : Nat) := N3.canonical hInt2 (-8088088603914036742224104490426995869111) (18918551173724069777304713699215288311741) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 57377707704409947574642658796059890148009 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (57377707704409947574642658796059890148009 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 57377707704409947574642658796059890148009 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24530207389628373898041409538601006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24530207389628373898041409538601006250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24530207389628373898041409538601006250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (24530207389628373898041409538601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (49060414779256747796082819077202012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57377707704409947574642658796059890148009 : Int) * 1 * (49060414779256747796082819077202012500000 : Int) = (57377707704409947574642658796059890148009 : Int) * 24530207389628373898041409538601006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G023082P05LogArgument / pow2z (1 : Int)) = N3.frac (57377707704409947574642658796059890148009) (49060414779256747796082819077202012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (49060414779256747796082819077202012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49060414779256747796082819077202012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (57377707704409947574642658796059890148009 : Int) * 3 ≤ (4 : Int) * 49060414779256747796082819077202012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24108536003797148460403299920628379555973 rfl
  have hBridge42 : (q11EdgeS001G023082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (49060414779256747796082819077202012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49060414779256747796082819077202012499999 rfl
  have hInt45 : (2 : Int) * 49060414779256747796082819077202012500000 ≤ (57377707704409947574642658796059890148009 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74012293554716347131762338233775645444027 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G023082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G023082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G023082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 57377707704409947574642658796059890148009 : Int) - (Nat.log2 24530207389628373898041409538601006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G023082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G023082P05LogDown_exact : rdn (q11EdgeS001G023082P05LogArgument / pow2z q11EdgeS001G023082P05LogK) = q11EdgeS001G023082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G023082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G023082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G023082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P05LogArgument = N3.frac (57377707704409947574642658796059890148009) (24530207389628373898041409538601006250000) := rfl
  have hInt10 : (24530207389628373898041409538601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49060414779256747796082819077202012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57377707704409947574642658796059890148009 : Int) * 1 * (49060414779256747796082819077202012500000 : Int) = (57377707704409947574642658796059890148009 : Int) * 24530207389628373898041409538601006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P05LogArgument / pow2z q11EdgeS001G023082P05LogK) = N3.frac (57377707704409947574642658796059890148009) (49060414779256747796082819077202012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49060414779256747796082819077202012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1285913645043 : Int) * 49060414779256747796082819077202012500000 ≤ (57377707704409947574642658796059890148009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15804926587558277712436716290872117997984 rfl
  have hInt18 : (57377707704409947574642658796059890148009 : Int) * 1099511627776 < ((1285913645043 : Int)+1) * 49060414779256747796082819077202012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33255488191698470083646102786329894502015 rfl
  have hBridge19 : (rdn (q11EdgeS001G023082P05LogArgument / pow2z q11EdgeS001G023082P05LogK)) = N3.frac (1285913645043) 1099511627776 := root129_rdn_cert (1285913645043 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G023082P05LogDown = N3.frac (1285913645043) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1285913645043 : Int) * 1099511627776 = (1285913645043 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G023082P05LogArgument / pow2z q11EdgeS001G023082P05LogK)) = q11EdgeS001G023082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G023082P05LogUp_exact : rup (q11EdgeS001G023082P05LogArgument / pow2z q11EdgeS001G023082P05LogK) = q11EdgeS001G023082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G023082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G023082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G023082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P05LogArgument = N3.frac (57377707704409947574642658796059890148009) (24530207389628373898041409538601006250000) := rfl
  have hInt10 : (24530207389628373898041409538601006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49060414779256747796082819077202012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57377707704409947574642658796059890148009 : Int) * 1 * (49060414779256747796082819077202012500000 : Int) = (57377707704409947574642658796059890148009 : Int) * 24530207389628373898041409538601006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P05LogArgument / pow2z q11EdgeS001G023082P05LogK) = N3.frac (57377707704409947574642658796059890148009) (49060414779256747796082819077202012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49060414779256747796082819077202012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1285913645044 : Int)-1) * 49060414779256747796082819077202012500000 < (57377707704409947574642658796059890148009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15804926587558277712436716290872117997983 rfl
  have hInt18 : (57377707704409947574642658796059890148009 : Int) * 1099511627776 ≤ (1285913645044 : Int) * 49060414779256747796082819077202012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33255488191698470083646102786329894502016 rfl
  have hBridge19 : (rup (q11EdgeS001G023082P05LogArgument / pow2z q11EdgeS001G023082P05LogK)) = N3.frac (1285913645044) 1099511627776 := root129_rup_cert (1285913645044 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G023082P05LogUp = N3.frac (321478411261) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1285913645044 : Int) * 274877906944 = (321478411261 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G023082P05LogArgument / pow2z q11EdgeS001G023082P05LogK)) = q11EdgeS001G023082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G023082P05LogY_exact : logCoordinate q11EdgeS001G023082P05LogDown = q11EdgeS001G023082P05LogY := by
  have hBridge1 : q11EdgeS001G023082P05LogDown = N3.frac (1285913645043) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1285913645043 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (186402017267 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G023082P05LogDown - (1 : Rat)) = N3.frac (186402017267) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1285913645043 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2385425272819 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G023082P05LogDown + (1 : Rat)) = N3.frac (2385425272819) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (186402017267 : Int) * 1099511627776 * (2385425272819 : Int) = (186402017267 : Int) * 1099511627776 * (2385425272819 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G023082P05LogDown - (1 : Rat)) / (q11EdgeS001G023082P05LogDown + (1 : Rat))) = N3.frac (186402017267) (2385425272819) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G023082P05LogDown = ((q11EdgeS001G023082P05LogDown - (1 : Rat)) / (q11EdgeS001G023082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G023082P05LogDown = N3.frac (186402017267) (2385425272819) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G023082P05LogY = N3.frac (186402017267) (2385425272819) := rfl
  have hInt23 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186402017267 : Int) * 2385425272819 = (186402017267 : Int) * 2385425272819 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G023082P05LogDown = q11EdgeS001G023082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G023082P05LogH0 : Rat := ((20713224309382413154017836195675107853607915536992853889731739533335033796065008077924225676380188563966007569266370644651348428 : Rat) / 20670995883055957356978253821595224759476535457318345857112860887645401187859033107835750534154841285224060267877861997318360465)
def q11EdgeS001G023082P05LogH1 : Rat := ((1215356481293998052351945085961991445238125814204353602570670160961782717586431519540594718926723430467 : Rat) / 3632701959504876632503884861305126622084425598735358240916961760900753913209082599486358172785692561065)
def q11EdgeS001G023082P05LogH2 : Rat := ((128241094049861896508448371889848962338542293562754863469823509133222242522208 : Rat) / 638407728454330452444243106263801750854910696337657270128547349349709919665665)
def q11EdgeS001G023082P05LogH3 : Rat := ((3220819641469456662190519890484053952348715730954335 : Rat) / 22438638363041904982504144602077071167326258507006853)
def q11EdgeS001G023082P05LogH4 : Rat := ((62905502462610469077617972 : Rat) / 563335119488156457440469339)
def q11EdgeS001G023082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G023082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G023082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G023082P05LogP1 : Rat := ((34745712041206966149289 : Rat) / 5690253732203600580206761)
def q11EdgeS001G023082P05LogP2 : Rat := ((1207264505250474758131903256764649516635205521 : Rat) / 32378987536857005746759227420024633719085510111121)
def q11EdgeS001G023082P05LogP3 : Rat := ((41947264857003191410415214137944251069489948026517061995812483024569 : Rat) / 184244654676574445149853710321443506740233967197015085174183939206265489081)
def q11EdgeS001G023082P05LogP4 : Rat := ((1457487585637673594844951424432960437050654688179825422776186264188606196789841725908881441 : Rat) / 1048398833911941308081929252901912445046010273805298193626828791024748604100745338957101925767876641)
def q11EdgeS001G023082P05LogP5 : Rat := ((50641443954200584680867935161473748572224700418009717050481464219805115133996149466974080448598270056529007445449 : Rat) / 5965655377505326798550722603634985500570428703410778025140796792971255754071871026792424396581483776399440192749743722169801)
def q11EdgeS001G023082P05LogP6 : Rat := ((1759573028983574972324908761758537304562077079639911466921483915992715855057724836351585519187496508784127770314422690975522790257635761 : Rat) / 33946092776890165561506529847413582166101109170881003638527533569974156107301162186997165025683423372875136654302129059131565548325592103824130224561)
theorem q11EdgeS001G023082P05LogH6_exact : hsum (q11EdgeS001G023082P05LogY ^ 2) 6 0 = q11EdgeS001G023082P05LogH6 := by
  have hBridge1 : q11EdgeS001G023082P05LogY = N3.frac (186402017267) (2385425272819) := rfl
  have hInt2 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186402017267 : Int) * (186402017267 : Int) * (5690253732203600580206761 : Int) = (34745712041206966149289 : Int) * 2385425272819 * 2385425272819 := rfl
  have hBridge6 : (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogY) = N3.frac (34745712041206966149289) (5690253732203600580206761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P05LogY ^ 2) = (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogY) := pow_two q11EdgeS001G023082P05LogY
  have hBridge8 : (q11EdgeS001G023082P05LogY ^ 2) = N3.frac (34745712041206966149289) (5690253732203600580206761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G023082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G023082P05LogH5_exact : hsum (q11EdgeS001G023082P05LogY ^ 2) 5 1 = q11EdgeS001G023082P05LogH5 := by
  have hBridge1 : q11EdgeS001G023082P05LogY = N3.frac (186402017267) (2385425272819) := rfl
  have hInt2 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186402017267 : Int) * (186402017267 : Int) * (5690253732203600580206761 : Int) = (34745712041206966149289 : Int) * 2385425272819 * 2385425272819 := rfl
  have hBridge6 : (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogY) = N3.frac (34745712041206966149289) (5690253732203600580206761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P05LogY ^ 2) = (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogY) := pow_two q11EdgeS001G023082P05LogY
  have hBridge8 : (q11EdgeS001G023082P05LogY ^ 2) = N3.frac (34745712041206966149289) (5690253732203600580206761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34745712041206966149289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5690253732203600580206761 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G023082P05LogY ^ 2) * q11EdgeS001G023082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G023082P05LogY ^ 2) * q11EdgeS001G023082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G023082P05LogY ^ 2) * q11EdgeS001G023082P05LogH6)) = q11EdgeS001G023082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P05LogY ^ 2) 5 0 q11EdgeS001G023082P05LogH6 q11EdgeS001G023082P05LogH5 q11EdgeS001G023082P05LogH6_exact hBridge32
theorem q11EdgeS001G023082P05LogH4_exact : hsum (q11EdgeS001G023082P05LogY ^ 2) 4 2 = q11EdgeS001G023082P05LogH4 := by
  have hBridge1 : q11EdgeS001G023082P05LogY = N3.frac (186402017267) (2385425272819) := rfl
  have hInt2 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186402017267 : Int) * (186402017267 : Int) * (5690253732203600580206761 : Int) = (34745712041206966149289 : Int) * 2385425272819 * 2385425272819 := rfl
  have hBridge6 : (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogY) = N3.frac (34745712041206966149289) (5690253732203600580206761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P05LogY ^ 2) = (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogY) := pow_two q11EdgeS001G023082P05LogY
  have hBridge8 : (q11EdgeS001G023082P05LogY ^ 2) = N3.frac (34745712041206966149289) (5690253732203600580206761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P05LogH4 = N3.frac (62905502462610469077617972) (563335119488156457440469339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62592791054239606382274371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34745712041206966149289 : Int) * (1 : Int) * (62592791054239606382274371 : Int) = (34745712041206966149289 : Int) * 5690253732203600580206761 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G023082P05LogY ^ 2) * q11EdgeS001G023082P05LogH5) = N3.frac (34745712041206966149289) (62592791054239606382274371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62592791054239606382274371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (563335119488156457440469339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62592791054239606382274371 + (34745712041206966149289 : Int) * 9) * (563335119488156457440469339 : Int) = (62905502462610469077617972 : Int) * 9 * 62592791054239606382274371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G023082P05LogY ^ 2) * q11EdgeS001G023082P05LogH5)) = N3.frac (62905502462610469077617972) (563335119488156457440469339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (563335119488156457440469339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (563335119488156457440469339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62905502462610469077617972 : Int) * 563335119488156457440469339 = (62905502462610469077617972 : Int) * 563335119488156457440469339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G023082P05LogY ^ 2) * q11EdgeS001G023082P05LogH5)) = q11EdgeS001G023082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P05LogY ^ 2) 4 1 q11EdgeS001G023082P05LogH5 q11EdgeS001G023082P05LogH4 q11EdgeS001G023082P05LogH5_exact hBridge32
theorem q11EdgeS001G023082P05LogH3_exact : hsum (q11EdgeS001G023082P05LogY ^ 2) 3 3 = q11EdgeS001G023082P05LogH3 := by
  have hBridge1 : q11EdgeS001G023082P05LogY = N3.frac (186402017267) (2385425272819) := rfl
  have hInt2 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186402017267 : Int) * (186402017267 : Int) * (5690253732203600580206761 : Int) = (34745712041206966149289 : Int) * 2385425272819 * 2385425272819 := rfl
  have hBridge6 : (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogY) = N3.frac (34745712041206966149289) (5690253732203600580206761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P05LogY ^ 2) = (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogY) := pow_two q11EdgeS001G023082P05LogY
  have hBridge8 : (q11EdgeS001G023082P05LogY ^ 2) = N3.frac (34745712041206966149289) (5690253732203600580206761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P05LogH3 = N3.frac (3220819641469456662190519890484053952348715730954335) (22438638363041904982504144602077071167326258507006853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P05LogH4 = N3.frac (62905502462610469077617972) (563335119488156457440469339) := rfl
  have hInt19 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (563335119488156457440469339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3205519766148843568929163514582438738189465501000979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34745712041206966149289 : Int) * (62905502462610469077617972 : Int) * (3205519766148843568929163514582438738189465501000979 : Int) = (2185696474373299037336625128802173451321461421908 : Int) * 5690253732203600580206761 * 563335119488156457440469339 := rfl
  have hBridge23 : ((q11EdgeS001G023082P05LogY ^ 2) * q11EdgeS001G023082P05LogH4) = N3.frac (2185696474373299037336625128802173451321461421908) (3205519766148843568929163514582438738189465501000979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3205519766148843568929163514582438738189465501000979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22438638363041904982504144602077071167326258507006853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3205519766148843568929163514582438738189465501000979 + (2185696474373299037336625128802173451321461421908 : Int) * 7) * (22438638363041904982504144602077071167326258507006853 : Int) = (3220819641469456662190519890484053952348715730954335 : Int) * 7 * 3205519766148843568929163514582438738189465501000979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G023082P05LogY ^ 2) * q11EdgeS001G023082P05LogH4)) = N3.frac (3220819641469456662190519890484053952348715730954335) (22438638363041904982504144602077071167326258507006853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22438638363041904982504144602077071167326258507006853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22438638363041904982504144602077071167326258507006853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3220819641469456662190519890484053952348715730954335 : Int) * 22438638363041904982504144602077071167326258507006853 = (3220819641469456662190519890484053952348715730954335 : Int) * 22438638363041904982504144602077071167326258507006853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G023082P05LogY ^ 2) * q11EdgeS001G023082P05LogH4)) = q11EdgeS001G023082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P05LogY ^ 2) 3 2 q11EdgeS001G023082P05LogH4 q11EdgeS001G023082P05LogH3 q11EdgeS001G023082P05LogH4_exact hBridge32
theorem q11EdgeS001G023082P05LogH2_exact : hsum (q11EdgeS001G023082P05LogY ^ 2) 2 4 = q11EdgeS001G023082P05LogH2 := by
  have hBridge1 : q11EdgeS001G023082P05LogY = N3.frac (186402017267) (2385425272819) := rfl
  have hInt2 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186402017267 : Int) * (186402017267 : Int) * (5690253732203600580206761 : Int) = (34745712041206966149289 : Int) * 2385425272819 * 2385425272819 := rfl
  have hBridge6 : (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogY) = N3.frac (34745712041206966149289) (5690253732203600580206761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P05LogY ^ 2) = (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogY) := pow_two q11EdgeS001G023082P05LogY
  have hBridge8 : (q11EdgeS001G023082P05LogY ^ 2) = N3.frac (34745712041206966149289) (5690253732203600580206761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P05LogH2 = N3.frac (128241094049861896508448371889848962338542293562754863469823509133222242522208) (638407728454330452444243106263801750854910696337657270128547349349709919665665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P05LogH3 = N3.frac (3220819641469456662190519890484053952348715730954335) (22438638363041904982504144602077071167326258507006853) := rfl
  have hInt19 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22438638363041904982504144602077071167326258507006853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127681545690866090488848621252760350170982139267531454025709469869941983933133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34745712041206966149289 : Int) * (3220819641469456662190519890484053952348715730954335 : Int) * (127681545690866090488848621252760350170982139267531454025709469869941983933133 : Int) = (111909671799161203919950127417722433512030859044681888822807852656051717815 : Int) * 5690253732203600580206761 * 22438638363041904982504144602077071167326258507006853 := rfl
  have hBridge23 : ((q11EdgeS001G023082P05LogY ^ 2) * q11EdgeS001G023082P05LogH3) = N3.frac (111909671799161203919950127417722433512030859044681888822807852656051717815) (127681545690866090488848621252760350170982139267531454025709469869941983933133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (127681545690866090488848621252760350170982139267531454025709469869941983933133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (638407728454330452444243106263801750854910696337657270128547349349709919665665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 127681545690866090488848621252760350170982139267531454025709469869941983933133 + (111909671799161203919950127417722433512030859044681888822807852656051717815 : Int) * 5) * (638407728454330452444243106263801750854910696337657270128547349349709919665665 : Int) = (128241094049861896508448371889848962338542293562754863469823509133222242522208 : Int) * 5 * 127681545690866090488848621252760350170982139267531454025709469869941983933133 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G023082P05LogY ^ 2) * q11EdgeS001G023082P05LogH3)) = N3.frac (128241094049861896508448371889848962338542293562754863469823509133222242522208) (638407728454330452444243106263801750854910696337657270128547349349709919665665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (638407728454330452444243106263801750854910696337657270128547349349709919665665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (638407728454330452444243106263801750854910696337657270128547349349709919665665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128241094049861896508448371889848962338542293562754863469823509133222242522208 : Int) * 638407728454330452444243106263801750854910696337657270128547349349709919665665 = (128241094049861896508448371889848962338542293562754863469823509133222242522208 : Int) * 638407728454330452444243106263801750854910696337657270128547349349709919665665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G023082P05LogY ^ 2) * q11EdgeS001G023082P05LogH3)) = q11EdgeS001G023082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P05LogY ^ 2) 2 3 q11EdgeS001G023082P05LogH3 q11EdgeS001G023082P05LogH2 q11EdgeS001G023082P05LogH3_exact hBridge32
theorem q11EdgeS001G023082P05LogH1_exact : hsum (q11EdgeS001G023082P05LogY ^ 2) 1 5 = q11EdgeS001G023082P05LogH1 := by
  have hBridge1 : q11EdgeS001G023082P05LogY = N3.frac (186402017267) (2385425272819) := rfl
  have hInt2 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186402017267 : Int) * (186402017267 : Int) * (5690253732203600580206761 : Int) = (34745712041206966149289 : Int) * 2385425272819 * 2385425272819 := rfl
  have hBridge6 : (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogY) = N3.frac (34745712041206966149289) (5690253732203600580206761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P05LogY ^ 2) = (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogY) := pow_two q11EdgeS001G023082P05LogY
  have hBridge8 : (q11EdgeS001G023082P05LogY ^ 2) = N3.frac (34745712041206966149289) (5690253732203600580206761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P05LogH1 = N3.frac (1215356481293998052351945085961991445238125814204353602570670160961782717586431519540594718926723430467) (3632701959504876632503884861305126622084425598735358240916961760900753913209082599486358172785692561065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P05LogH2 = N3.frac (128241094049861896508448371889848962338542293562754863469823509133222242522208) (638407728454330452444243106263801750854910696337657270128547349349709919665665) := rfl
  have hInt19 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (638407728454330452444243106263801750854910696337657270128547349349709919665665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3632701959504876632503884861305126622084425598735358240916961760900753913209082599486358172785692561065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34745712041206966149289 : Int) * (128241094049861896508448371889848962338542293562754863469823509133222242522208 : Int) * (3632701959504876632503884861305126622084425598735358240916961760900753913209082599486358172785692561065 : Int) = (4455828125705841517316798860282571209983947959234188931682907328198079850070653045141994664825910112 : Int) * 5690253732203600580206761 * 638407728454330452444243106263801750854910696337657270128547349349709919665665 := rfl
  have hBridge23 : ((q11EdgeS001G023082P05LogY ^ 2) * q11EdgeS001G023082P05LogH2) = N3.frac (4455828125705841517316798860282571209983947959234188931682907328198079850070653045141994664825910112) (3632701959504876632503884861305126622084425598735358240916961760900753913209082599486358172785692561065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3632701959504876632503884861305126622084425598735358240916961760900753913209082599486358172785692561065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3632701959504876632503884861305126622084425598735358240916961760900753913209082599486358172785692561065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3632701959504876632503884861305126622084425598735358240916961760900753913209082599486358172785692561065 + (4455828125705841517316798860282571209983947959234188931682907328198079850070653045141994664825910112 : Int) * 3) * (3632701959504876632503884861305126622084425598735358240916961760900753913209082599486358172785692561065 : Int) = (1215356481293998052351945085961991445238125814204353602570670160961782717586431519540594718926723430467 : Int) * 3 * 3632701959504876632503884861305126622084425598735358240916961760900753913209082599486358172785692561065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G023082P05LogY ^ 2) * q11EdgeS001G023082P05LogH2)) = N3.frac (1215356481293998052351945085961991445238125814204353602570670160961782717586431519540594718926723430467) (3632701959504876632503884861305126622084425598735358240916961760900753913209082599486358172785692561065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3632701959504876632503884861305126622084425598735358240916961760900753913209082599486358172785692561065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3632701959504876632503884861305126622084425598735358240916961760900753913209082599486358172785692561065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1215356481293998052351945085961991445238125814204353602570670160961782717586431519540594718926723430467 : Int) * 3632701959504876632503884861305126622084425598735358240916961760900753913209082599486358172785692561065 = (1215356481293998052351945085961991445238125814204353602570670160961782717586431519540594718926723430467 : Int) * 3632701959504876632503884861305126622084425598735358240916961760900753913209082599486358172785692561065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G023082P05LogY ^ 2) * q11EdgeS001G023082P05LogH2)) = q11EdgeS001G023082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P05LogY ^ 2) 1 4 q11EdgeS001G023082P05LogH2 q11EdgeS001G023082P05LogH1 q11EdgeS001G023082P05LogH2_exact hBridge32
theorem q11EdgeS001G023082P05LogH0_exact : hsum (q11EdgeS001G023082P05LogY ^ 2) 0 6 = q11EdgeS001G023082P05LogH0 := by
  have hBridge1 : q11EdgeS001G023082P05LogY = N3.frac (186402017267) (2385425272819) := rfl
  have hInt2 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186402017267 : Int) * (186402017267 : Int) * (5690253732203600580206761 : Int) = (34745712041206966149289 : Int) * 2385425272819 * 2385425272819 := rfl
  have hBridge6 : (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogY) = N3.frac (34745712041206966149289) (5690253732203600580206761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P05LogY ^ 2) = (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogY) := pow_two q11EdgeS001G023082P05LogY
  have hBridge8 : (q11EdgeS001G023082P05LogY ^ 2) = N3.frac (34745712041206966149289) (5690253732203600580206761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P05LogH0 = N3.frac (20713224309382413154017836195675107853607915536992853889731739533335033796065008077924225676380188563966007569266370644651348428) (20670995883055957356978253821595224759476535457318345857112860887645401187859033107835750534154841285224060267877861997318360465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P05LogH1 = N3.frac (1215356481293998052351945085961991445238125814204353602570670160961782717586431519540594718926723430467) (3632701959504876632503884861305126622084425598735358240916961760900753913209082599486358172785692561065) := rfl
  have hInt19 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3632701959504876632503884861305126622084425598735358240916961760900753913209082599486358172785692561065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20670995883055957356978253821595224759476535457318345857112860887645401187859033107835750534154841285224060267877861997318360465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34745712041206966149289 : Int) * (1215356481293998052351945085961991445238125814204353602570670160961782717586431519540594718926723430467 : Int) * (20670995883055957356978253821595224759476535457318345857112860887645401187859033107835750534154841285224060267877861997318360465 : Int) = (42228426326455797039582374079883094131380079674508032618878645689632608205974970088475142225347278741947301388508647332987963 : Int) * 5690253732203600580206761 * 3632701959504876632503884861305126622084425598735358240916961760900753913209082599486358172785692561065 := rfl
  have hBridge23 : ((q11EdgeS001G023082P05LogY ^ 2) * q11EdgeS001G023082P05LogH1) = N3.frac (42228426326455797039582374079883094131380079674508032618878645689632608205974970088475142225347278741947301388508647332987963) (20670995883055957356978253821595224759476535457318345857112860887645401187859033107835750534154841285224060267877861997318360465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20670995883055957356978253821595224759476535457318345857112860887645401187859033107835750534154841285224060267877861997318360465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20670995883055957356978253821595224759476535457318345857112860887645401187859033107835750534154841285224060267877861997318360465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20670995883055957356978253821595224759476535457318345857112860887645401187859033107835750534154841285224060267877861997318360465 + (42228426326455797039582374079883094131380079674508032618878645689632608205974970088475142225347278741947301388508647332987963 : Int) * 1) * (20670995883055957356978253821595224759476535457318345857112860887645401187859033107835750534154841285224060267877861997318360465 : Int) = (20713224309382413154017836195675107853607915536992853889731739533335033796065008077924225676380188563966007569266370644651348428 : Int) * 1 * 20670995883055957356978253821595224759476535457318345857112860887645401187859033107835750534154841285224060267877861997318360465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G023082P05LogY ^ 2) * q11EdgeS001G023082P05LogH1)) = N3.frac (20713224309382413154017836195675107853607915536992853889731739533335033796065008077924225676380188563966007569266370644651348428) (20670995883055957356978253821595224759476535457318345857112860887645401187859033107835750534154841285224060267877861997318360465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20670995883055957356978253821595224759476535457318345857112860887645401187859033107835750534154841285224060267877861997318360465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20670995883055957356978253821595224759476535457318345857112860887645401187859033107835750534154841285224060267877861997318360465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20713224309382413154017836195675107853607915536992853889731739533335033796065008077924225676380188563966007569266370644651348428 : Int) * 20670995883055957356978253821595224759476535457318345857112860887645401187859033107835750534154841285224060267877861997318360465 = (20713224309382413154017836195675107853607915536992853889731739533335033796065008077924225676380188563966007569266370644651348428 : Int) * 20670995883055957356978253821595224759476535457318345857112860887645401187859033107835750534154841285224060267877861997318360465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G023082P05LogY ^ 2) * q11EdgeS001G023082P05LogH1)) = q11EdgeS001G023082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P05LogY ^ 2) 0 5 q11EdgeS001G023082P05LogH1 q11EdgeS001G023082P05LogH0 q11EdgeS001G023082P05LogH1_exact hBridge32
theorem q11EdgeS001G023082P05LogP0_exact : (q11EdgeS001G023082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G023082P05LogP0 := by
  have hBridge1 : q11EdgeS001G023082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G023082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G023082P05LogP1_exact : (q11EdgeS001G023082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G023082P05LogP1 := by
  have hBridge1 : q11EdgeS001G023082P05LogP1 = N3.frac (34745712041206966149289) (5690253732203600580206761) := rfl
  have hBridge2 : q11EdgeS001G023082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G023082P05LogY = N3.frac (186402017267) (2385425272819) := rfl
  have hInt4 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186402017267 : Int) * (186402017267 : Int) * (5690253732203600580206761 : Int) = (34745712041206966149289 : Int) * 2385425272819 * 2385425272819 := rfl
  have hBridge8 : (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogY) = N3.frac (34745712041206966149289) (5690253732203600580206761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P05LogY ^ 2) = (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogY) := pow_two q11EdgeS001G023082P05LogY
  have hBridge10 : (q11EdgeS001G023082P05LogY ^ 2) = N3.frac (34745712041206966149289) (5690253732203600580206761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (34745712041206966149289 : Int) * (5690253732203600580206761 : Int) = (34745712041206966149289 : Int) * 1 * 5690253732203600580206761 := rfl
  have hBridge15 : (q11EdgeS001G023082P05LogP0 * (q11EdgeS001G023082P05LogY ^ 2)) = N3.frac (34745712041206966149289) (5690253732203600580206761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34745712041206966149289 : Int) * 5690253732203600580206761 = (34745712041206966149289 : Int) * 5690253732203600580206761 := rfl
  have hBridge19 : (q11EdgeS001G023082P05LogP0 * (q11EdgeS001G023082P05LogY ^ 2)) = q11EdgeS001G023082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P05LogY ^ 2) 0 q11EdgeS001G023082P05LogP0 q11EdgeS001G023082P05LogP1 q11EdgeS001G023082P05LogP0_exact hBridge19
theorem q11EdgeS001G023082P05LogP2_exact : (q11EdgeS001G023082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G023082P05LogP2 := by
  have hBridge1 : q11EdgeS001G023082P05LogP2 = N3.frac (1207264505250474758131903256764649516635205521) (32378987536857005746759227420024633719085510111121) := rfl
  have hBridge2 : q11EdgeS001G023082P05LogP1 = N3.frac (34745712041206966149289) (5690253732203600580206761) := rfl
  have hBridge3 : q11EdgeS001G023082P05LogY = N3.frac (186402017267) (2385425272819) := rfl
  have hInt4 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186402017267 : Int) * (186402017267 : Int) * (5690253732203600580206761 : Int) = (34745712041206966149289 : Int) * 2385425272819 * 2385425272819 := rfl
  have hBridge8 : (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogY) = N3.frac (34745712041206966149289) (5690253732203600580206761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P05LogY ^ 2) = (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogY) := pow_two q11EdgeS001G023082P05LogY
  have hBridge10 : (q11EdgeS001G023082P05LogY ^ 2) = N3.frac (34745712041206966149289) (5690253732203600580206761) := hBridge9.trans hBridge8
  have hInt11 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32378987536857005746759227420024633719085510111121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34745712041206966149289 : Int) * (34745712041206966149289 : Int) * (32378987536857005746759227420024633719085510111121 : Int) = (1207264505250474758131903256764649516635205521 : Int) * 5690253732203600580206761 * 5690253732203600580206761 := rfl
  have hBridge15 : (q11EdgeS001G023082P05LogP1 * (q11EdgeS001G023082P05LogY ^ 2)) = N3.frac (1207264505250474758131903256764649516635205521) (32378987536857005746759227420024633719085510111121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32378987536857005746759227420024633719085510111121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32378987536857005746759227420024633719085510111121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1207264505250474758131903256764649516635205521 : Int) * 32378987536857005746759227420024633719085510111121 = (1207264505250474758131903256764649516635205521 : Int) * 32378987536857005746759227420024633719085510111121 := rfl
  have hBridge19 : (q11EdgeS001G023082P05LogP1 * (q11EdgeS001G023082P05LogY ^ 2)) = q11EdgeS001G023082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P05LogY ^ 2) 1 q11EdgeS001G023082P05LogP1 q11EdgeS001G023082P05LogP2 q11EdgeS001G023082P05LogP1_exact hBridge19
theorem q11EdgeS001G023082P05LogP3_exact : (q11EdgeS001G023082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G023082P05LogP3 := by
  have hBridge1 : q11EdgeS001G023082P05LogP3 = N3.frac (41947264857003191410415214137944251069489948026517061995812483024569) (184244654676574445149853710321443506740233967197015085174183939206265489081) := rfl
  have hBridge2 : q11EdgeS001G023082P05LogP2 = N3.frac (1207264505250474758131903256764649516635205521) (32378987536857005746759227420024633719085510111121) := rfl
  have hBridge3 : q11EdgeS001G023082P05LogY = N3.frac (186402017267) (2385425272819) := rfl
  have hInt4 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186402017267 : Int) * (186402017267 : Int) * (5690253732203600580206761 : Int) = (34745712041206966149289 : Int) * 2385425272819 * 2385425272819 := rfl
  have hBridge8 : (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogY) = N3.frac (34745712041206966149289) (5690253732203600580206761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P05LogY ^ 2) = (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogY) := pow_two q11EdgeS001G023082P05LogY
  have hBridge10 : (q11EdgeS001G023082P05LogY ^ 2) = N3.frac (34745712041206966149289) (5690253732203600580206761) := hBridge9.trans hBridge8
  have hInt11 : (32378987536857005746759227420024633719085510111121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (184244654676574445149853710321443506740233967197015085174183939206265489081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1207264505250474758131903256764649516635205521 : Int) * (34745712041206966149289 : Int) * (184244654676574445149853710321443506740233967197015085174183939206265489081 : Int) = (41947264857003191410415214137944251069489948026517061995812483024569 : Int) * 32378987536857005746759227420024633719085510111121 * 5690253732203600580206761 := rfl
  have hBridge15 : (q11EdgeS001G023082P05LogP2 * (q11EdgeS001G023082P05LogY ^ 2)) = N3.frac (41947264857003191410415214137944251069489948026517061995812483024569) (184244654676574445149853710321443506740233967197015085174183939206265489081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (184244654676574445149853710321443506740233967197015085174183939206265489081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (184244654676574445149853710321443506740233967197015085174183939206265489081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41947264857003191410415214137944251069489948026517061995812483024569 : Int) * 184244654676574445149853710321443506740233967197015085174183939206265489081 = (41947264857003191410415214137944251069489948026517061995812483024569 : Int) * 184244654676574445149853710321443506740233967197015085174183939206265489081 := rfl
  have hBridge19 : (q11EdgeS001G023082P05LogP2 * (q11EdgeS001G023082P05LogY ^ 2)) = q11EdgeS001G023082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P05LogY ^ 2) 2 q11EdgeS001G023082P05LogP2 q11EdgeS001G023082P05LogP3 q11EdgeS001G023082P05LogP2_exact hBridge19
theorem q11EdgeS001G023082P05LogP4_exact : (q11EdgeS001G023082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G023082P05LogP4 := by
  have hBridge1 : q11EdgeS001G023082P05LogP4 = N3.frac (1457487585637673594844951424432960437050654688179825422776186264188606196789841725908881441) (1048398833911941308081929252901912445046010273805298193626828791024748604100745338957101925767876641) := rfl
  have hBridge2 : q11EdgeS001G023082P05LogP3 = N3.frac (41947264857003191410415214137944251069489948026517061995812483024569) (184244654676574445149853710321443506740233967197015085174183939206265489081) := rfl
  have hBridge3 : q11EdgeS001G023082P05LogY = N3.frac (186402017267) (2385425272819) := rfl
  have hInt4 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186402017267 : Int) * (186402017267 : Int) * (5690253732203600580206761 : Int) = (34745712041206966149289 : Int) * 2385425272819 * 2385425272819 := rfl
  have hBridge8 : (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogY) = N3.frac (34745712041206966149289) (5690253732203600580206761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P05LogY ^ 2) = (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogY) := pow_two q11EdgeS001G023082P05LogY
  have hBridge10 : (q11EdgeS001G023082P05LogY ^ 2) = N3.frac (34745712041206966149289) (5690253732203600580206761) := hBridge9.trans hBridge8
  have hInt11 : (184244654676574445149853710321443506740233967197015085174183939206265489081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1048398833911941308081929252901912445046010273805298193626828791024748604100745338957101925767876641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41947264857003191410415214137944251069489948026517061995812483024569 : Int) * (34745712041206966149289 : Int) * (1048398833911941308081929252901912445046010273805298193626828791024748604100745338957101925767876641 : Int) = (1457487585637673594844951424432960437050654688179825422776186264188606196789841725908881441 : Int) * 184244654676574445149853710321443506740233967197015085174183939206265489081 * 5690253732203600580206761 := rfl
  have hBridge15 : (q11EdgeS001G023082P05LogP3 * (q11EdgeS001G023082P05LogY ^ 2)) = N3.frac (1457487585637673594844951424432960437050654688179825422776186264188606196789841725908881441) (1048398833911941308081929252901912445046010273805298193626828791024748604100745338957101925767876641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1048398833911941308081929252901912445046010273805298193626828791024748604100745338957101925767876641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1048398833911941308081929252901912445046010273805298193626828791024748604100745338957101925767876641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1457487585637673594844951424432960437050654688179825422776186264188606196789841725908881441 : Int) * 1048398833911941308081929252901912445046010273805298193626828791024748604100745338957101925767876641 = (1457487585637673594844951424432960437050654688179825422776186264188606196789841725908881441 : Int) * 1048398833911941308081929252901912445046010273805298193626828791024748604100745338957101925767876641 := rfl
  have hBridge19 : (q11EdgeS001G023082P05LogP3 * (q11EdgeS001G023082P05LogY ^ 2)) = q11EdgeS001G023082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P05LogY ^ 2) 3 q11EdgeS001G023082P05LogP3 q11EdgeS001G023082P05LogP4 q11EdgeS001G023082P05LogP3_exact hBridge19
theorem q11EdgeS001G023082P05LogP5_exact : (q11EdgeS001G023082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G023082P05LogP5 := by
  have hBridge1 : q11EdgeS001G023082P05LogP5 = N3.frac (50641443954200584680867935161473748572224700418009717050481464219805115133996149466974080448598270056529007445449) (5965655377505326798550722603634985500570428703410778025140796792971255754071871026792424396581483776399440192749743722169801) := rfl
  have hBridge2 : q11EdgeS001G023082P05LogP4 = N3.frac (1457487585637673594844951424432960437050654688179825422776186264188606196789841725908881441) (1048398833911941308081929252901912445046010273805298193626828791024748604100745338957101925767876641) := rfl
  have hBridge3 : q11EdgeS001G023082P05LogY = N3.frac (186402017267) (2385425272819) := rfl
  have hInt4 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186402017267 : Int) * (186402017267 : Int) * (5690253732203600580206761 : Int) = (34745712041206966149289 : Int) * 2385425272819 * 2385425272819 := rfl
  have hBridge8 : (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogY) = N3.frac (34745712041206966149289) (5690253732203600580206761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P05LogY ^ 2) = (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogY) := pow_two q11EdgeS001G023082P05LogY
  have hBridge10 : (q11EdgeS001G023082P05LogY ^ 2) = N3.frac (34745712041206966149289) (5690253732203600580206761) := hBridge9.trans hBridge8
  have hInt11 : (1048398833911941308081929252901912445046010273805298193626828791024748604100745338957101925767876641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5965655377505326798550722603634985500570428703410778025140796792971255754071871026792424396581483776399440192749743722169801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1457487585637673594844951424432960437050654688179825422776186264188606196789841725908881441 : Int) * (34745712041206966149289 : Int) * (5965655377505326798550722603634985500570428703410778025140796792971255754071871026792424396581483776399440192749743722169801 : Int) = (50641443954200584680867935161473748572224700418009717050481464219805115133996149466974080448598270056529007445449 : Int) * 1048398833911941308081929252901912445046010273805298193626828791024748604100745338957101925767876641 * 5690253732203600580206761 := rfl
  have hBridge15 : (q11EdgeS001G023082P05LogP4 * (q11EdgeS001G023082P05LogY ^ 2)) = N3.frac (50641443954200584680867935161473748572224700418009717050481464219805115133996149466974080448598270056529007445449) (5965655377505326798550722603634985500570428703410778025140796792971255754071871026792424396581483776399440192749743722169801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5965655377505326798550722603634985500570428703410778025140796792971255754071871026792424396581483776399440192749743722169801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5965655377505326798550722603634985500570428703410778025140796792971255754071871026792424396581483776399440192749743722169801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50641443954200584680867935161473748572224700418009717050481464219805115133996149466974080448598270056529007445449 : Int) * 5965655377505326798550722603634985500570428703410778025140796792971255754071871026792424396581483776399440192749743722169801 = (50641443954200584680867935161473748572224700418009717050481464219805115133996149466974080448598270056529007445449 : Int) * 5965655377505326798550722603634985500570428703410778025140796792971255754071871026792424396581483776399440192749743722169801 := rfl
  have hBridge19 : (q11EdgeS001G023082P05LogP4 * (q11EdgeS001G023082P05LogY ^ 2)) = q11EdgeS001G023082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P05LogY ^ 2) 4 q11EdgeS001G023082P05LogP4 q11EdgeS001G023082P05LogP5 q11EdgeS001G023082P05LogP4_exact hBridge19
theorem q11EdgeS001G023082P05LogP6_exact : (q11EdgeS001G023082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G023082P05LogP6 := by
  have hBridge1 : q11EdgeS001G023082P05LogP6 = N3.frac (1759573028983574972324908761758537304562077079639911466921483915992715855057724836351585519187496508784127770314422690975522790257635761) (33946092776890165561506529847413582166101109170881003638527533569974156107301162186997165025683423372875136654302129059131565548325592103824130224561) := rfl
  have hBridge2 : q11EdgeS001G023082P05LogP5 = N3.frac (50641443954200584680867935161473748572224700418009717050481464219805115133996149466974080448598270056529007445449) (5965655377505326798550722603634985500570428703410778025140796792971255754071871026792424396581483776399440192749743722169801) := rfl
  have hBridge3 : q11EdgeS001G023082P05LogY = N3.frac (186402017267) (2385425272819) := rfl
  have hInt4 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186402017267 : Int) * (186402017267 : Int) * (5690253732203600580206761 : Int) = (34745712041206966149289 : Int) * 2385425272819 * 2385425272819 := rfl
  have hBridge8 : (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogY) = N3.frac (34745712041206966149289) (5690253732203600580206761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P05LogY ^ 2) = (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogY) := pow_two q11EdgeS001G023082P05LogY
  have hBridge10 : (q11EdgeS001G023082P05LogY ^ 2) = N3.frac (34745712041206966149289) (5690253732203600580206761) := hBridge9.trans hBridge8
  have hInt11 : (5965655377505326798550722603634985500570428703410778025140796792971255754071871026792424396581483776399440192749743722169801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (33946092776890165561506529847413582166101109170881003638527533569974156107301162186997165025683423372875136654302129059131565548325592103824130224561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50641443954200584680867935161473748572224700418009717050481464219805115133996149466974080448598270056529007445449 : Int) * (34745712041206966149289 : Int) * (33946092776890165561506529847413582166101109170881003638527533569974156107301162186997165025683423372875136654302129059131565548325592103824130224561 : Int) = (1759573028983574972324908761758537304562077079639911466921483915992715855057724836351585519187496508784127770314422690975522790257635761 : Int) * 5965655377505326798550722603634985500570428703410778025140796792971255754071871026792424396581483776399440192749743722169801 * 5690253732203600580206761 := rfl
  have hBridge15 : (q11EdgeS001G023082P05LogP5 * (q11EdgeS001G023082P05LogY ^ 2)) = N3.frac (1759573028983574972324908761758537304562077079639911466921483915992715855057724836351585519187496508784127770314422690975522790257635761) (33946092776890165561506529847413582166101109170881003638527533569974156107301162186997165025683423372875136654302129059131565548325592103824130224561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33946092776890165561506529847413582166101109170881003638527533569974156107301162186997165025683423372875136654302129059131565548325592103824130224561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33946092776890165561506529847413582166101109170881003638527533569974156107301162186997165025683423372875136654302129059131565548325592103824130224561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1759573028983574972324908761758537304562077079639911466921483915992715855057724836351585519187496508784127770314422690975522790257635761 : Int) * 33946092776890165561506529847413582166101109170881003638527533569974156107301162186997165025683423372875136654302129059131565548325592103824130224561 = (1759573028983574972324908761758537304562077079639911466921483915992715855057724836351585519187496508784127770314422690975522790257635761 : Int) * 33946092776890165561506529847413582166101109170881003638527533569974156107301162186997165025683423372875136654302129059131565548325592103824130224561 := rfl
  have hBridge19 : (q11EdgeS001G023082P05LogP5 * (q11EdgeS001G023082P05LogY ^ 2)) = q11EdgeS001G023082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P05LogY ^ 2) 5 q11EdgeS001G023082P05LogP5 q11EdgeS001G023082P05LogP6 q11EdgeS001G023082P05LogP5_exact hBridge19
def q11EdgeS001G023082P05LogPositive : QI := ⟨((934310607803 : Rat) / 1099511627776), ((233577651951 : Rat) / 274877906944)⟩
theorem q11EdgeS001G023082P05LogPositive_exact : logPos q11EdgeS001G023082P05LogArgument q11EdgeS001G023082P05LogK = q11EdgeS001G023082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G023082P05LogArgument q11EdgeS001G023082P05LogK q11EdgeS001G023082P05LogDown q11EdgeS001G023082P05LogUp q11EdgeS001G023082P05LogY q11EdgeS001G023082P05LogH0 q11EdgeS001G023082P05LogP6 q11EdgeS001G023082P05LogPositive
    q11EdgeS001G023082P05LogDown_exact q11EdgeS001G023082P05LogUp_exact q11EdgeS001G023082P05LogY_exact q11EdgeS001G023082P05LogH0_exact q11EdgeS001G023082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P05LogDown = N3.frac (1285913645043) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G023082P05LogUp = N3.frac (321478411261) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G023082P05LogY = N3.frac (186402017267) (2385425272819) := rfl
  have hBridge7 : q11EdgeS001G023082P05LogH0 = N3.frac (20713224309382413154017836195675107853607915536992853889731739533335033796065008077924225676380188563966007569266370644651348428) (20670995883055957356978253821595224759476535457318345857112860887645401187859033107835750534154841285224060267877861997318360465) := rfl
  have hBridge8 : q11EdgeS001G023082P05LogP6 = N3.frac (1759573028983574972324908761758537304562077079639911466921483915992715855057724836351585519187496508784127770314422690975522790257635761) (33946092776890165561506529847413582166101109170881003638527533569974156107301162186997165025683423372875136654302129059131565548325592103824130224561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1285913645043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1285913645042 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G023082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2385425272819 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2385425272818 rfl
  have hInt15 : (0 : Int) * 2385425272819 ≤ (186402017267 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186402017267 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G023082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20670995883055957356978253821595224759476535457318345857112860887645401187859033107835750534154841285224060267877861997318360465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (49309115993779182897713081295829018375661938248902542096337244574585125635079340721772648664577937250395248558045447177123582258620408700835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (186402017267 : Int) * (20713224309382413154017836195675107853607915536992853889731739533335033796065008077924225676380188563966007569266370644651348428 : Int) * (49309115993779182897713081295829018375661938248902542096337244574585125635079340721772648664577937250395248558045447177123582258620408700835 : Int) = (3860986795372744726841360632972209044850309980174419528009383826490663491750138192395725996046224662757107676927442719426722570870889306276 : Int) * 2385425272819 * 20670995883055957356978253821595224759476535457318345857112860887645401187859033107835750534154841285224060267877861997318360465 := rfl
  have hBridge21 : (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogH0) = N3.frac (3860986795372744726841360632972209044850309980174419528009383826490663491750138192395725996046224662757107676927442719426722570870889306276) (49309115993779182897713081295829018375661938248902542096337244574585125635079340721772648664577937250395248558045447177123582258620408700835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (49309115993779182897713081295829018375661938248902542096337244574585125635079340721772648664577937250395248558045447177123582258620408700835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (49309115993779182897713081295829018375661938248902542096337244574585125635079340721772648664577937250395248558045447177123582258620408700835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3860986795372744726841360632972209044850309980174419528009383826490663491750138192395725996046224662757107676927442719426722570870889306276 : Int) * (49309115993779182897713081295829018375661938248902542096337244574585125635079340721772648664577937250395248558045447177123582258620408700835 : Int) = (7721973590745489453682721265944418089700619960348839056018767652981326983500276384791451992092449325514215353854885438853445141741778612552 : Int) * 1 * 49309115993779182897713081295829018375661938248902542096337244574585125635079340721772648664577937250395248558045447177123582258620408700835 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogH0)) = N3.frac (7721973590745489453682721265944418089700619960348839056018767652981326983500276384791451992092449325514215353854885438853445141741778612552) (49309115993779182897713081295829018375661938248902542096337244574585125635079340721772648664577937250395248558045447177123582258620408700835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (33946092776890165561506529847413582166101109170881003638527533569974156107301162186997165025683423372875136654302129059131565548325592103824130224561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (80975867623452308482954792285916510680097811317487320995019073425598782359038169847713479075770445341166554018010563100931462531329156872904388014118807159507459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (186402017267 : Int) * (1759573028983574972324908761758537304562077079639911466921483915992715855057724836351585519187496508784127770314422690975522790257635761 : Int) * (80975867623452308482954792285916510680097811317487320995019073425598782359038169847713479075770445341166554018010563100931462531329156872904388014118807159507459 : Int) = (327987962131143833450696690143514459929643929672423711399449744242136998260694694227342993230414884040881201817683228462356004223955840500518685187 : Int) * 2385425272819 * 33946092776890165561506529847413582166101109170881003638527533569974156107301162186997165025683423372875136654302129059131565548325592103824130224561 := rfl
  have hBridge31 : (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogP6) = N3.frac (327987962131143833450696690143514459929643929672423711399449744242136998260694694227342993230414884040881201817683228462356004223955840500518685187) (80975867623452308482954792285916510680097811317487320995019073425598782359038169847713479075770445341166554018010563100931462531329156872904388014118807159507459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2385425272819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (186402017267 : Int) * (186402017267 : Int) * (5690253732203600580206761 : Int) = (34745712041206966149289 : Int) * 2385425272819 * 2385425272819 := rfl
  have hBridge36 : (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogY) = N3.frac (34745712041206966149289) (5690253732203600580206761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G023082P05LogY ^ 2) = (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogY) := pow_two q11EdgeS001G023082P05LogY
  have hBridge38 : (q11EdgeS001G023082P05LogY ^ 2) = N3.frac (34745712041206966149289) (5690253732203600580206761) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5690253732203600580206761 - (34745712041206966149289 : Int) * 1) * (5690253732203600580206761 : Int) = (5655508020162393614057472 : Int) * 1 * 5690253732203600580206761 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G023082P05LogY ^ 2)) = N3.frac (5655508020162393614057472) (5690253732203600580206761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (80975867623452308482954792285916510680097811317487320995019073425598782359038169847713479075770445341166554018010563100931462531329156872904388014118807159507459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5690253732203600580206761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (80481414421337929159963078635092093153964302511902776381758458174926387997266455991634325770911435153714828014062624122982044635851261221072848640505937257299968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5655508020162393614057472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (327987962131143833450696690143514459929643929672423711399449744242136998260694694227342993230414884040881201817683228462356004223955840500518685187 : Int) * 5690253732203600580206761 * (80481414421337929159963078635092093153964302511902776381758458174926387997266455991634325770911435153714828014062624122982044635851261221072848640505937257299968 : Int) = (327987962131143833450696690143514459929643929672423711399449744242136998260694694227342993230414884040881201817683228462356004223955840500518685187 : Int) * 80975867623452308482954792285916510680097811317487320995019073425598782359038169847713479075770445341166554018010563100931462531329156872904388014118807159507459 * (5655508020162393614057472 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogP6) / ((1 : Rat) - (q11EdgeS001G023082P05LogY ^ 2))) = N3.frac (327987962131143833450696690143514459929643929672423711399449744242136998260694694227342993230414884040881201817683228462356004223955840500518685187) (80481414421337929159963078635092093153964302511902776381758458174926387997266455991634325770911435153714828014062624122982044635851261221072848640505937257299968) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (80481414421337929159963078635092093153964302511902776381758458174926387997266455991634325770911435153714828014062624122982044635851261221072848640505937257299968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40240707210668964579981539317546046576982151255951388190879229087463193998633227995817162885455717576857414007031312061491022317925630610536424320252968628649984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (327987962131143833450696690143514459929643929672423711399449744242136998260694694227342993230414884040881201817683228462356004223955840500518685187 : Int) * (40240707210668964579981539317546046576982151255951388190879229087463193998633227995817162885455717576857414007031312061491022317925630610536424320252968628649984 : Int) = (327987962131143833450696690143514459929643929672423711399449744242136998260694694227342993230414884040881201817683228462356004223955840500518685187 : Int) * 1 * 80481414421337929159963078635092093153964302511902776381758458174926387997266455991634325770911435153714828014062624122982044635851261221072848640505937257299968 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogP6) / ((1 : Rat) - (q11EdgeS001G023082P05LogY ^ 2)))) = N3.frac (327987962131143833450696690143514459929643929672423711399449744242136998260694694227342993230414884040881201817683228462356004223955840500518685187) (40240707210668964579981539317546046576982151255951388190879229087463193998633227995817162885455717576857414007031312061491022317925630610536424320252968628649984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G023082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G023082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G023082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G023082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((321478411261 : Int) * 1099511627776 - (1285913645043 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G023082P05LogUp - q11EdgeS001G023082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1285913645043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1285913645043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1285913645043 : Int) = (1 : Int) * 1099511627776 * (1285913645043 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G023082P05LogUp - q11EdgeS001G023082P05LogDown) / q11EdgeS001G023082P05LogDown) = N3.frac (1) (1285913645043) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (49309115993779182897713081295829018375661938248902542096337244574585125635079340721772648664577937250395248558045447177123582258620408700835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40240707210668964579981539317546046576982151255951388190879229087463193998633227995817162885455717576857414007031312061491022317925630610536424320252968628649984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (46478016828322654089878677911765683796414384700623853360465509596019989068421378335168823132701353801270313178121165431022130777204103355169570089892178766090731520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((7721973590745489453682721265944418089700619960348839056018767652981326983500276384791451992092449325514215353854885438853445141741778612552 : Int) * 40240707210668964579981539317546046576982151255951388190879229087463193998633227995817162885455717576857414007031312061491022317925630610536424320252968628649984 - (327987962131143833450696690143514459929643929672423711399449744242136998260694694227342993230414884040881201817683228462356004223955840500518685187 : Int) * 49309115993779182897713081295829018375661938248902542096337244574585125635079340721772648664577937250395248558045447177123582258620408700835) * (46478016828322654089878677911765683796414384700623853360465509596019989068421378335168823132701353801270313178121165431022130777204103355169570089892178766090731520 : Int) = (7278613928990173271101332346832857256347610593804574382737266423500813014653678155820864538502282444106045896593115382701836453627592755683835255988623324810040439 : Int) * 49309115993779182897713081295829018375661938248902542096337244574585125635079340721772648664577937250395248558045447177123582258620408700835 * 40240707210668964579981539317546046576982151255951388190879229087463193998633227995817162885455717576857414007031312061491022317925630610536424320252968628649984 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogP6) / ((1 : Rat) - (q11EdgeS001G023082P05LogY ^ 2))))) = N3.frac (7278613928990173271101332346832857256347610593804574382737266423500813014653678155820864538502282444106045896593115382701836453627592755683835255988623324810040439) (46478016828322654089878677911765683796414384700623853360465509596019989068421378335168823132701353801270313178121165431022130777204103355169570089892178766090731520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G023082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (46478016828322654089878677911765683796414384700623853360465509596019989068421378335168823132701353801270313178121165431022130777204103355169570089892178766090731520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4432489092666879090297572890450065974847258062422166191145468673326491267053735574261553109426627521636039083301655333616459920616541228787381180752961994752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((7278613928990173271101332346832857256347610593804574382737266423500813014653678155820864538502282444106045896593115382701836453627592755683835255988623324810040439 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 46478016828322654089878677911765683796414384700623853360465509596019989068421378335168823132701353801270313178121165431022130777204103355169570089892178766090731520) * (4432489092666879090297572890450065974847258062422166191145468673326491267053735574261553109426627521636039083301655333616459920616541228787381180752961994752000000000000000000000 : Int) = (3766510033756228694690691566178255713643880338541314931546969639787836329170301346892394580123588429986100263503239969225679352896514555870471146486492758852887645680624535413959 : Int) * 46478016828322654089878677911765683796414384700623853360465509596019989068421378335168823132701353801270313178121165431022130777204103355169570089892178766090731520 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogP6) / ((1 : Rat) - (q11EdgeS001G023082P05LogY ^ 2))))) + ((q11EdgeS001G023082P05LogK : Rat) * L2.lo)) = N3.frac (3766510033756228694690691566178255713643880338541314931546969639787836329170301346892394580123588429986100263503239969225679352896514555870471146486492758852887645680624535413959) (4432489092666879090297572890450065974847258062422166191145468673326491267053735574261553109426627521636039083301655333616459920616541228787381180752961994752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (49309115993779182897713081295829018375661938248902542096337244574585125635079340721772648664577937250395248558045447177123582258620408700835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40240707210668964579981539317546046576982151255951388190879229087463193998633227995817162885455717576857414007031312061491022317925630610536424320252968628649984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (46478016828322654089878677911765683796414384700623853360465509596019989068421378335168823132701353801270313178121165431022130777204103355169570089892178766090731520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((7721973590745489453682721265944418089700619960348839056018767652981326983500276384791451992092449325514215353854885438853445141741778612552 : Int) * 40240707210668964579981539317546046576982151255951388190879229087463193998633227995817162885455717576857414007031312061491022317925630610536424320252968628649984 + (327987962131143833450696690143514459929643929672423711399449744242136998260694694227342993230414884040881201817683228462356004223955840500518685187 : Int) * 49309115993779182897713081295829018375661938248902542096337244574585125635079340721772648664577937250395248558045447177123582258620408700835) * (46478016828322654089878677911765683796414384700623853360465509596019989068421378335168823132701353801270313178121165431022130777204103355169570089892178766090731520 : Int) = (7278613928990930923293855289088128365701842112207011860214809722274145743562877492286846743245947606420408154975249818278035301885340798053592593980179522972822409 : Int) * 49309115993779182897713081295829018375661938248902542096337244574585125635079340721772648664577937250395248558045447177123582258620408700835 * 40240707210668964579981539317546046576982151255951388190879229087463193998633227995817162885455717576857414007031312061491022317925630610536424320252968628649984 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogP6) / ((1 : Rat) - (q11EdgeS001G023082P05LogY ^ 2))))) = N3.frac (7278613928990930923293855289088128365701842112207011860214809722274145743562877492286846743245947606420408154975249818278035301885340798053592593980179522972822409) (46478016828322654089878677911765683796414384700623853360465509596019989068421378335168823132701353801270313178121165431022130777204103355169570089892178766090731520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (46478016828322654089878677911765683796414384700623853360465509596019989068421378335168823132701353801270313178121165431022130777204103355169570089892178766090731520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1285913645043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (46478016828322654089878677911765683796414384700623853360465509596019989068421378335168823132701353801270313178121165431022130777204103355169570089892178766090731520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((7278613928990930923293855289088128365701842112207011860214809722274145743562877492286846743245947606420408154975249818278035301885340798053592593980179522972822409 : Int) * 1285913645043 + (1 : Int) * 46478016828322654089878677911765683796414384700623853360465509596019989068421378335168823132701353801270313178121165431022130777204103355169570089892178766090731520) * (46478016828322654089878677911765683796414384700623853360465509596019989068421378335168823132701353801270313178121165431022130777204103355169570089892178766090731520 : Int) = (7278613929027074887554199119273306852717432501136078709005168408344764495022648636371449111035217718191998181920715461905657079516477447466053900766012512479751049 : Int) * 46478016828322654089878677911765683796414384700623853360465509596019989068421378335168823132701353801270313178121165431022130777204103355169570089892178766090731520 * 1285913645043 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogP6) / ((1 : Rat) - (q11EdgeS001G023082P05LogY ^ 2))))) + ((q11EdgeS001G023082P05LogUp - q11EdgeS001G023082P05LogDown) / q11EdgeS001G023082P05LogDown)) = N3.frac (7278613929027074887554199119273306852717432501136078709005168408344764495022648636371449111035217718191998181920715461905657079516477447466053900766012512479751049) (46478016828322654089878677911765683796414384700623853360465509596019989068421378335168823132701353801270313178121165431022130777204103355169570089892178766090731520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G023082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (46478016828322654089878677911765683796414384700623853360465509596019989068421378335168823132701353801270313178121165431022130777204103355169570089892178766090731520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4432489092666879090297572890450065974847258062422166191145468673326491267053735574261553109426627521636039083301655333616459920616541228787381180752961994752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((7278613929027074887554199119273306852717432501136078709005168408344764495022648636371449111035217718191998181920715461905657079516477447466053900766012512479751049 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 46478016828322654089878677911765683796414384700623853360465509596019989068421378335168823132701353801270313178121165431022130777204103355169570089892178766090731520) * (4432489092666879090297572890450065974847258062422166191145468673326491267053735574261553109426627521636039083301655333616459920616541228787381180752961994752000000000000000000000 : Int) = (3766510033759747907079621389983947647319617775335907789867617486920001792973538879522037501724059607318131619214251992484374091195598824174651365712814293107427152601428766939961 : Int) * 46478016828322654089878677911765683796414384700623853360465509596019989068421378335168823132701353801270313178121165431022130777204103355169570089892178766090731520 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogP6) / ((1 : Rat) - (q11EdgeS001G023082P05LogY ^ 2))))) + ((q11EdgeS001G023082P05LogUp - q11EdgeS001G023082P05LogDown) / q11EdgeS001G023082P05LogDown)) + ((q11EdgeS001G023082P05LogK : Rat) * L2.hi)) = N3.frac (3766510033759747907079621389983947647319617775335907789867617486920001792973538879522037501724059607318131619214251992484374091195598824174651365712814293107427152601428766939961) (4432489092666879090297572890450065974847258062422166191145468673326491267053735574261553109426627521636039083301655333616459920616541228787381180752961994752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4432489092666879090297572890450065974847258062422166191145468673326491267053735574261553109426627521636039083301655333616459920616541228787381180752961994752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (934310607803 : Int) * 4432489092666879090297572890450065974847258062422166191145468673326491267053735574261553109426627521636039083301655333616459920616541228787381180752961994752000000000000000000000 ≤ (3766510033756228694690691566178255713643880338541314931546969639787836329170301346892394580123588429986100263503239969225679352896514555870471146486492758852887645680624535413959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187926615244965351712091903964013020876921383662289478206187988759311988147075343009841336042100909757360066059445086251293838072835239460869974275113570487818357285818082525184 rfl
  have hInt114 : (3766510033756228694690691566178255713643880338541314931546969639787836329170301346892394580123588429986100263503239969225679352896514555870471146486492758852887645680624535413959 : Int) * 1099511627776 < ((934310607803 : Int)+1) * 4432489092666879090297572890450065974847258062422166191145468673326491267053735574261553109426627521636039083301655333616459920616541228787381180752961994752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4244562477421913738585480986486052953970336678759876712939280684567179278906660231251711773384526611878679017242210247365166082543705989326511206477848424264181642714181917474815 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogP6) / ((1 : Rat) - (q11EdgeS001G023082P05LogY ^ 2))))) + ((q11EdgeS001G023082P05LogK : Rat) * L2.lo))) = N3.frac (934310607803) 1099511627776 := root129_rdn_cert (934310607803 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4432489092666879090297572890450065974847258062422166191145468673326491267053735574261553109426627521636039083301655333616459920616541228787381180752961994752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((934310607804 : Int)-1) * 4432489092666879090297572890450065974847258062422166191145468673326491267053735574261553109426627521636039083301655333616459920616541228787381180752961994752000000000000000000000 < (3766510033759747907079621389983947647319617775335907789867617486920001792973538879522037501724059607318131619214251992484374091195598824174651365712814293107427152601428766939961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4057341557486661526941305033767113108081630790982349629363450502827019268543677821580256652955049652244263607534068738563767211395951186254191447245589542281696481469053571956735 rfl
  have hInt118 : (3766510033759747907079621389983947647319617775335907789867617486920001792973538879522037501724059607318131619214251992484374091195598824174651365712814293107427152601428766939961 : Int) * 1099511627776 ≤ (934310607804 : Int) * 4432489092666879090297572890450065974847258062422166191145468673326491267053735574261553109426627521636039083301655333616459920616541228787381180752961994752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 375147535180217563356267856682952866765627271439816561782018170499471998510057752681296456471577869391775475767586595052692709220590042533189733507372452470303518530946428043264 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogP6) / ((1 : Rat) - (q11EdgeS001G023082P05LogY ^ 2))))) + ((q11EdgeS001G023082P05LogUp - q11EdgeS001G023082P05LogDown) / q11EdgeS001G023082P05LogDown)) + ((q11EdgeS001G023082P05LogK : Rat) * L2.hi))) = N3.frac (934310607804) 1099511627776 := root129_rup_cert (934310607804 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G023082P05LogPositive.lo = N3.frac (934310607803) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G023082P05LogPositive.hi = N3.frac (233577651951) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (934310607803 : Int) * 1099511627776 = (934310607803 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogP6) / ((1 : Rat) - (q11EdgeS001G023082P05LogY ^ 2))))) + ((q11EdgeS001G023082P05LogK : Rat) * L2.lo))) = q11EdgeS001G023082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (934310607804 : Int) * 274877906944 = (233577651951 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G023082P05LogY * q11EdgeS001G023082P05LogP6) / ((1 : Rat) - (q11EdgeS001G023082P05LogY ^ 2))))) + ((q11EdgeS001G023082P05LogUp - q11EdgeS001G023082P05LogDown) / q11EdgeS001G023082P05LogDown)) + ((q11EdgeS001G023082P05LogK : Rat) * L2.hi))) = q11EdgeS001G023082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G023082P05LogValue : QI := ⟨((934310607803 : Rat) / 1099511627776), ((233577651951 : Rat) / 274877906944)⟩
theorem q11EdgeS001G023082P05LogValue_exact : logI q11EdgeS001G023082P05LogArgument = q11EdgeS001G023082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G023082P05LogArgument q11EdgeS001G023082P05LogK q11EdgeS001G023082P05LogPositive q11EdgeS001G023082P05LogValue q11EdgeS001G023082P05LogK_exact q11EdgeS001G023082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P05LogArgument = N3.frac (57377707704409947574642658796059890148009) (24530207389628373898041409538601006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24530207389628373898041409538601006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24530207389628373898041409538601006249999 rfl
  have hInt7 : (0 : Int) * 24530207389628373898041409538601006250000 < (57377707704409947574642658796059890148009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57377707704409947574642658796059890148008 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G023082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G023082P05LogPositive.lo = N3.frac (934310607803) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G023082P05LogPositive.hi = N3.frac (233577651951) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G023082P05LogValue.lo = N3.frac (934310607803) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G023082P05LogValue.hi = N3.frac (233577651951) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (934310607803 : Int) * 1099511627776 = (934310607803 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G023082P05LogPositive.lo = q11EdgeS001G023082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (233577651951 : Int) * 274877906944 = (233577651951 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G023082P05LogPositive.hi = q11EdgeS001G023082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G023082P05AtanMagnitude : Rat := ((238900672522045641997 : Rat) / 17440652881250000000)
def q11EdgeS001G023082P05AtanReduced : Rat := ((17440652881250000000 : Rat) / 238900672522045641997)
def q11EdgeS001G023082P05AtanRatio : Rat := ((17440652881250000000 : Rat) / 238900672522045641997)
def q11EdgeS001G023082P05AtanDown : Rat := ((80268508399 : Rat) / 1099511627776)
def q11EdgeS001G023082P05AtanUp : Rat := ((5016781775 : Rat) / 68719476736)
def q11EdgeS001G023082P05AtanIndex : Nat := 0
theorem q11EdgeS001G023082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G023082P05AtanArgument = q11EdgeS001G023082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G023082P05AtanArgument = N3.frac (238900672522045641997) (17440652881250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (17440652881250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17440652881249999999 rfl
  have hInt5 : (0 : Int) * 17440652881250000000 ≤ (238900672522045641997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 238900672522045641997 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G023082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G023082P05AtanMagnitude = N3.frac (238900672522045641997) (17440652881250000000) := rfl
  have hInt8 : (17440652881250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17440652881250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (238900672522045641997 : Int) * 17440652881250000000 = (238900672522045641997 : Int) * 17440652881250000000 := rfl
  have hBridge11 : q11EdgeS001G023082P05AtanArgument = q11EdgeS001G023082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G023082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G023082P05AtanMagnitude = q11EdgeS001G023082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G023082P05AtanMagnitude = N3.frac (238900672522045641997) (17440652881250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (17440652881250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17440652881249999999 rfl
  have hInt5 : (1 : Int) * 17440652881250000000 < (238900672522045641997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221460019640795641996 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G023082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17440652881250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (238900672522045641997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (238900672522045641997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 17440652881250000000 * (238900672522045641997 : Int) = (17440652881250000000 : Int) * 1 * (238900672522045641997 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G023082P05AtanMagnitude) = N3.frac (17440652881250000000) (238900672522045641997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G023082P05AtanReduced = N3.frac (17440652881250000000) (238900672522045641997) := rfl
  have hInt14 : (238900672522045641997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (238900672522045641997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (17440652881250000000 : Int) * 238900672522045641997 = (17440652881250000000 : Int) * 238900672522045641997 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G023082P05AtanMagnitude) = q11EdgeS001G023082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G023082P05AtanIndex_exact : atIdx q11EdgeS001G023082P05AtanReduced = q11EdgeS001G023082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G023082P05AtanReduced = N3.frac (17440652881250000000) (238900672522045641997) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (238900672522045641997 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 238900672522045641996 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (17440652881250000000 : Int) * 8 < (1 : Int) * 238900672522045641997 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99375449472045641996 rfl
  have hBridge13 : q11EdgeS001G023082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G023082P05AtanIndex]
theorem q11EdgeS001G023082P05AtanRatio_exact : (q11EdgeS001G023082P05AtanReduced - (q11EdgeS001G023082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G023082P05AtanReduced * ((q11EdgeS001G023082P05AtanIndex : Rat) / 4)) = q11EdgeS001G023082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G023082P05AtanReduced = N3.frac (17440652881250000000) (238900672522045641997) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G023082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G023082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G023082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G023082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (238900672522045641997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (238900672522045641997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((17440652881250000000 : Int) * 1 - (0 : Int) * 238900672522045641997) * (238900672522045641997 : Int) = (17440652881250000000 : Int) * 238900672522045641997 * 1 := rfl
  have hBridge16 : (q11EdgeS001G023082P05AtanReduced - ((q11EdgeS001G023082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (17440652881250000000) (238900672522045641997) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (238900672522045641997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17440652881250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 238900672522045641997 * 1 := rfl
  have hBridge22 : (q11EdgeS001G023082P05AtanReduced * ((q11EdgeS001G023082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G023082P05AtanReduced * ((q11EdgeS001G023082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (238900672522045641997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (238900672522045641997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17440652881250000000 : Int) * 1 * (238900672522045641997 : Int) = (17440652881250000000 : Int) * 238900672522045641997 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G023082P05AtanReduced - ((q11EdgeS001G023082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G023082P05AtanReduced * ((q11EdgeS001G023082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (17440652881250000000) (238900672522045641997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G023082P05AtanRatio = N3.frac (17440652881250000000) (238900672522045641997) := rfl
  have hInt35 : (238900672522045641997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (238900672522045641997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (17440652881250000000 : Int) * 238900672522045641997 = (17440652881250000000 : Int) * 238900672522045641997 := rfl
  have hBridge38 : ((q11EdgeS001G023082P05AtanReduced - ((q11EdgeS001G023082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G023082P05AtanReduced * ((q11EdgeS001G023082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G023082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G023082P05AtanDown_exact : rdn q11EdgeS001G023082P05AtanRatio = q11EdgeS001G023082P05AtanDown := by
  have hBridge1 : q11EdgeS001G023082P05AtanRatio = N3.frac (17440652881250000000) (238900672522045641997) := rfl
  have hInt2 : 0 < (238900672522045641997 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (80268508399 : Int) * 238900672522045641997 ≤ (17440652881250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76802802302458367197 rfl
  have hInt4 : (17440652881250000000 : Int) * 1099511627776 < ((80268508399 : Int)+1) * 238900672522045641997 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162097870219587274799 rfl
  have hBridge5 : (rdn q11EdgeS001G023082P05AtanRatio) = N3.frac (80268508399) 1099511627776 := root129_rdn_cert (80268508399 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G023082P05AtanDown = N3.frac (80268508399) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80268508399 : Int) * 1099511627776 = (80268508399 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G023082P05AtanRatio) = q11EdgeS001G023082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G023082P05AtanUp_exact : rup q11EdgeS001G023082P05AtanRatio = q11EdgeS001G023082P05AtanUp := by
  have hBridge1 : q11EdgeS001G023082P05AtanRatio = N3.frac (17440652881250000000) (238900672522045641997) := rfl
  have hInt2 : 0 < (238900672522045641997 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((80268508400 : Int)-1) * 238900672522045641997 < (17440652881250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76802802302458367196 rfl
  have hInt4 : (17440652881250000000 : Int) * 1099511627776 ≤ (80268508400 : Int) * 238900672522045641997 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162097870219587274800 rfl
  have hBridge5 : (rup q11EdgeS001G023082P05AtanRatio) = N3.frac (80268508400) 1099511627776 := root129_rup_cert (80268508400 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G023082P05AtanUp = N3.frac (5016781775) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80268508400 : Int) * 68719476736 = (5016781775 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G023082P05AtanRatio) = q11EdgeS001G023082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G023082P05AtanH0 : Rat := ((8931651081570058242184627774000496384643586438834401459360686672498520249502686330390671331128628493820164341889822777626853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G023082P05AtanH1 : Rat := ((2459205923290020541588648397746601426731742143525522977759033022155033262204287853271596272298662587 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G023082P05AtanH2 : Rat := ((1219783083711315780012561394993868229222998348848027285712663633563185565093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G023082P05AtanH3 : Rat := ((144091512884404509509680195213447726307118453095935 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G023082P05AtanH4 : Rat := ((13240196714795517919879127 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G023082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G023082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G023082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G023082P05AtanP1 : Rat := ((6443033440600333543201 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G023082P05AtanP2 : Rat := ((41512679916694171788355855645972266933326401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G023082P05AtanP3 : Rat := ((267467584912198417307639386207221962658230863750515448741367349601 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G023082P05AtanP4 : Rat := ((1723302593865903629569949737142845430476375156042335900518837355836407214287502803612801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G023082P05AtanP5 : Rat := ((11103296240551312313319550789733897286884923251910942669505207209094229535185934717638124283852534088010116001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G023082P05AtanP6 : Rat := ((71538908978764070443902135282739374712671462238065974285311565609211231583593861290140748069116701779233872912359819550411354859201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G023082P05AtanH6_exact : hsum (-q11EdgeS001G023082P05AtanDown ^ 2) 6 0 = q11EdgeS001G023082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G023082P05AtanDown = N3.frac (80268508399) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80268508399 : Int) * (80268508399 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6443033440600333543201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanDown) = N3.frac (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P05AtanDown ^ 2) = (q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanDown) := pow_two q11EdgeS001G023082P05AtanDown
  have hBridge8 : (q11EdgeS001G023082P05AtanDown ^ 2) = N3.frac (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P05AtanDown ^ 2)) = N3.frac (-6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G023082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G023082P05AtanH5_exact : hsum (-q11EdgeS001G023082P05AtanDown ^ 2) 5 1 = q11EdgeS001G023082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G023082P05AtanDown = N3.frac (80268508399) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80268508399 : Int) * (80268508399 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6443033440600333543201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanDown) = N3.frac (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P05AtanDown ^ 2) = (q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanDown) := pow_two q11EdgeS001G023082P05AtanDown
  have hBridge8 : (q11EdgeS001G023082P05AtanDown ^ 2) = N3.frac (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P05AtanDown ^ 2)) = N3.frac (-6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6443033440600333543201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P05AtanDown ^ 2)) * q11EdgeS001G023082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G023082P05AtanDown ^ 2)) * q11EdgeS001G023082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G023082P05AtanDown ^ 2)) * q11EdgeS001G023082P05AtanH6)) = q11EdgeS001G023082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P05AtanDown ^ 2) 5 0 q11EdgeS001G023082P05AtanH6 q11EdgeS001G023082P05AtanH5 q11EdgeS001G023082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c4485832dc961133 : q11EdgeS001G023082P05AtanH4 = N3.frac (13240196714795517919879127) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G023082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P05AtanH4_exact : hsum (-q11EdgeS001G023082P05AtanDown ^ 2) 4 2 = q11EdgeS001G023082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G023082P05AtanDown = N3.frac (80268508399) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80268508399 : Int) * (80268508399 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6443033440600333543201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanDown) = N3.frac (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P05AtanDown ^ 2) = (q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanDown) := pow_two q11EdgeS001G023082P05AtanDown
  have hBridge8 : (q11EdgeS001G023082P05AtanDown ^ 2) = N3.frac (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P05AtanDown ^ 2)) = N3.frac (-6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P05AtanH4 = N3.frac (13240196714795517919879127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c4485832dc961133
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6443033440600333543201 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6443033440600333543201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P05AtanDown ^ 2)) * q11EdgeS001G023082P05AtanH5) = N3.frac (-6443033440600333543201) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6443033440600333543201 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13240196714795517919879127 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G023082P05AtanDown ^ 2)) * q11EdgeS001G023082P05AtanH5)) = N3.frac (13240196714795517919879127) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13240196714795517919879127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13240196714795517919879127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G023082P05AtanDown ^ 2)) * q11EdgeS001G023082P05AtanH5)) = q11EdgeS001G023082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P05AtanDown ^ 2) 4 1 q11EdgeS001G023082P05AtanH5 q11EdgeS001G023082P05AtanH4 q11EdgeS001G023082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3d3e80a28190dbdb : q11EdgeS001G023082P05AtanH3 = N3.frac (144091512884404509509680195213447726307118453095935) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G023082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P05AtanH3_exact : hsum (-q11EdgeS001G023082P05AtanDown ^ 2) 3 3 = q11EdgeS001G023082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G023082P05AtanDown = N3.frac (80268508399) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80268508399 : Int) * (80268508399 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6443033440600333543201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanDown) = N3.frac (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P05AtanDown ^ 2) = (q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanDown) := pow_two q11EdgeS001G023082P05AtanDown
  have hBridge8 : (q11EdgeS001G023082P05AtanDown ^ 2) = N3.frac (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P05AtanDown ^ 2)) = N3.frac (-6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P05AtanH3 = N3.frac (144091512884404509509680195213447726307118453095935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3d3e80a28190dbdb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P05AtanH4 = N3.frac (13240196714795517919879127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c4485832dc961133
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6443033440600333543201 : Int) * (13240196714795517919879127 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-85307030193554198926371889352041805545552665527 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P05AtanDown ^ 2)) * q11EdgeS001G023082P05AtanH4) = N3.frac (-85307030193554198926371889352041805545552665527) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-85307030193554198926371889352041805545552665527 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144091512884404509509680195213447726307118453095935 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G023082P05AtanDown ^ 2)) * q11EdgeS001G023082P05AtanH4)) = N3.frac (144091512884404509509680195213447726307118453095935) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144091512884404509509680195213447726307118453095935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144091512884404509509680195213447726307118453095935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G023082P05AtanDown ^ 2)) * q11EdgeS001G023082P05AtanH4)) = q11EdgeS001G023082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P05AtanDown ^ 2) 3 2 q11EdgeS001G023082P05AtanH4 q11EdgeS001G023082P05AtanH3 q11EdgeS001G023082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3118d7f45e0ce08c : q11EdgeS001G023082P05AtanH2 = N3.frac (1219783083711315780012561394993868229222998348848027285712663633563185565093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G023082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P05AtanH2_exact : hsum (-q11EdgeS001G023082P05AtanDown ^ 2) 2 4 = q11EdgeS001G023082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G023082P05AtanDown = N3.frac (80268508399) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80268508399 : Int) * (80268508399 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6443033440600333543201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanDown) = N3.frac (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P05AtanDown ^ 2) = (q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanDown) := pow_two q11EdgeS001G023082P05AtanDown
  have hBridge8 : (q11EdgeS001G023082P05AtanDown ^ 2) = N3.frac (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P05AtanDown ^ 2)) = N3.frac (-6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P05AtanH2 = N3.frac (1219783083711315780012561394993868229222998348848027285712663633563185565093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3118d7f45e0ce08c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P05AtanH3 = N3.frac (144091512884404509509680195213447726307118453095935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3d3e80a28190dbdb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6443033440600333543201 : Int) * (144091512884404509509680195213447726307118453095935 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-928386436020912077732754604194860449089598337355330453121892786519987935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P05AtanDown ^ 2)) * q11EdgeS001G023082P05AtanH3) = N3.frac (-928386436020912077732754604194860449089598337355330453121892786519987935) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-928386436020912077732754604194860449089598337355330453121892786519987935 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219783083711315780012561394993868229222998348848027285712663633563185565093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G023082P05AtanDown ^ 2)) * q11EdgeS001G023082P05AtanH3)) = N3.frac (1219783083711315780012561394993868229222998348848027285712663633563185565093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219783083711315780012561394993868229222998348848027285712663633563185565093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219783083711315780012561394993868229222998348848027285712663633563185565093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G023082P05AtanDown ^ 2)) * q11EdgeS001G023082P05AtanH3)) = q11EdgeS001G023082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P05AtanDown ^ 2) 2 3 q11EdgeS001G023082P05AtanH3 q11EdgeS001G023082P05AtanH2 q11EdgeS001G023082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c753d042a082a8dc : q11EdgeS001G023082P05AtanH1 = N3.frac (2459205923290020541588648397746601426731742143525522977759033022155033262204287853271596272298662587) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G023082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P05AtanH1_exact : hsum (-q11EdgeS001G023082P05AtanDown ^ 2) 1 5 = q11EdgeS001G023082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G023082P05AtanDown = N3.frac (80268508399) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80268508399 : Int) * (80268508399 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6443033440600333543201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanDown) = N3.frac (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P05AtanDown ^ 2) = (q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanDown) := pow_two q11EdgeS001G023082P05AtanDown
  have hBridge8 : (q11EdgeS001G023082P05AtanDown ^ 2) = N3.frac (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P05AtanDown ^ 2)) = N3.frac (-6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P05AtanH1 = N3.frac (2459205923290020541588648397746601426731742143525522977759033022155033262204287853271596272298662587) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c753d042a082a8dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P05AtanH2 = N3.frac (1219783083711315780012561394993868229222998348848027285712663633563185565093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3118d7f45e0ce08c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6443033440600333543201 : Int) * (1219783083711315780012561394993868229222998348848027285712663633563185565093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-7859103198630603577601672879231265634381579796410971529800034879630521072351982004924938113082693 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P05AtanDown ^ 2)) * q11EdgeS001G023082P05AtanH2) = N3.frac (-7859103198630603577601672879231265634381579796410971529800034879630521072351982004924938113082693) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-7859103198630603577601672879231265634381579796410971529800034879630521072351982004924938113082693 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2459205923290020541588648397746601426731742143525522977759033022155033262204287853271596272298662587 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G023082P05AtanDown ^ 2)) * q11EdgeS001G023082P05AtanH2)) = N3.frac (2459205923290020541588648397746601426731742143525522977759033022155033262204287853271596272298662587) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2459205923290020541588648397746601426731742143525522977759033022155033262204287853271596272298662587 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2459205923290020541588648397746601426731742143525522977759033022155033262204287853271596272298662587 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G023082P05AtanDown ^ 2)) * q11EdgeS001G023082P05AtanH2)) = q11EdgeS001G023082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P05AtanDown ^ 2) 1 4 q11EdgeS001G023082P05AtanH2 q11EdgeS001G023082P05AtanH1 q11EdgeS001G023082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ff4aa325931d4d40 : q11EdgeS001G023082P05AtanH0 = N3.frac (8931651081570058242184627774000496384643586438834401459360686672498520249502686330390671331128628493820164341889822777626853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G023082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P05AtanH0_exact : hsum (-q11EdgeS001G023082P05AtanDown ^ 2) 0 6 = q11EdgeS001G023082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G023082P05AtanDown = N3.frac (80268508399) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80268508399 : Int) * (80268508399 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6443033440600333543201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanDown) = N3.frac (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P05AtanDown ^ 2) = (q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanDown) := pow_two q11EdgeS001G023082P05AtanDown
  have hBridge8 : (q11EdgeS001G023082P05AtanDown ^ 2) = N3.frac (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P05AtanDown ^ 2)) = N3.frac (-6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P05AtanH0 = N3.frac (8931651081570058242184627774000496384643586438834401459360686672498520249502686330390671331128628493820164341889822777626853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ff4aa325931d4d40
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P05AtanH1 = N3.frac (2459205923290020541588648397746601426731742143525522977759033022155033262204287853271596272298662587) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c753d042a082a8dc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6443033440600333543201 : Int) * (2459205923290020541588648397746601426731742143525522977759033022155033262204287853271596272298662587 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-15844746001080020973132156989939759908844133318858012597547997914823760785668409001049817987049092105240148995747286920987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P05AtanDown ^ 2)) * q11EdgeS001G023082P05AtanH1) = N3.frac (-15844746001080020973132156989939759908844133318858012597547997914823760785668409001049817987049092105240148995747286920987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-15844746001080020973132156989939759908844133318858012597547997914823760785668409001049817987049092105240148995747286920987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8931651081570058242184627774000496384643586438834401459360686672498520249502686330390671331128628493820164341889822777626853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G023082P05AtanDown ^ 2)) * q11EdgeS001G023082P05AtanH1)) = N3.frac (8931651081570058242184627774000496384643586438834401459360686672498520249502686330390671331128628493820164341889822777626853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8931651081570058242184627774000496384643586438834401459360686672498520249502686330390671331128628493820164341889822777626853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8931651081570058242184627774000496384643586438834401459360686672498520249502686330390671331128628493820164341889822777626853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G023082P05AtanDown ^ 2)) * q11EdgeS001G023082P05AtanH1)) = q11EdgeS001G023082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P05AtanDown ^ 2) 0 5 q11EdgeS001G023082P05AtanH1 q11EdgeS001G023082P05AtanH0 q11EdgeS001G023082P05AtanH1_exact hBridge33
theorem q11EdgeS001G023082P05AtanP0_exact : (q11EdgeS001G023082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G023082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G023082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G023082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4518892f2ba82217 : q11EdgeS001G023082P05AtanP1 = N3.frac (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G023082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P05AtanP1_exact : (q11EdgeS001G023082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G023082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G023082P05AtanP1 = N3.frac (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4518892f2ba82217
  have hBridge2 : q11EdgeS001G023082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G023082P05AtanDown = N3.frac (80268508399) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80268508399 : Int) * (80268508399 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6443033440600333543201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanDown) = N3.frac (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P05AtanDown ^ 2) = (q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanDown) := pow_two q11EdgeS001G023082P05AtanDown
  have hBridge10 : (q11EdgeS001G023082P05AtanDown ^ 2) = N3.frac (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6443033440600333543201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6443033440600333543201 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P05AtanP0 * (q11EdgeS001G023082P05AtanDown ^ 2)) = N3.frac (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6443033440600333543201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6443033440600333543201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P05AtanP0 * (q11EdgeS001G023082P05AtanDown ^ 2)) = q11EdgeS001G023082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P05AtanDown ^ 2) 0 q11EdgeS001G023082P05AtanP0 q11EdgeS001G023082P05AtanP1 q11EdgeS001G023082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_eb32cd162e1f59a9 : q11EdgeS001G023082P05AtanP2 = N3.frac (41512679916694171788355855645972266933326401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G023082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P05AtanP2_exact : (q11EdgeS001G023082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G023082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G023082P05AtanP2 = N3.frac (41512679916694171788355855645972266933326401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eb32cd162e1f59a9
  have hBridge2 : q11EdgeS001G023082P05AtanP1 = N3.frac (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4518892f2ba82217
  have hBridge3 : q11EdgeS001G023082P05AtanDown = N3.frac (80268508399) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80268508399 : Int) * (80268508399 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6443033440600333543201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanDown) = N3.frac (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P05AtanDown ^ 2) = (q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanDown) := pow_two q11EdgeS001G023082P05AtanDown
  have hBridge10 : (q11EdgeS001G023082P05AtanDown ^ 2) = N3.frac (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6443033440600333543201 : Int) * (6443033440600333543201 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (41512679916694171788355855645972266933326401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P05AtanP1 * (q11EdgeS001G023082P05AtanDown ^ 2)) = N3.frac (41512679916694171788355855645972266933326401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41512679916694171788355855645972266933326401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (41512679916694171788355855645972266933326401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P05AtanP1 * (q11EdgeS001G023082P05AtanDown ^ 2)) = q11EdgeS001G023082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P05AtanDown ^ 2) 1 q11EdgeS001G023082P05AtanP1 q11EdgeS001G023082P05AtanP2 q11EdgeS001G023082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ef6f17af11ac6882 : q11EdgeS001G023082P05AtanP3 = N3.frac (267467584912198417307639386207221962658230863750515448741367349601) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G023082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P05AtanP3_exact : (q11EdgeS001G023082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G023082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G023082P05AtanP3 = N3.frac (267467584912198417307639386207221962658230863750515448741367349601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ef6f17af11ac6882
  have hBridge2 : q11EdgeS001G023082P05AtanP2 = N3.frac (41512679916694171788355855645972266933326401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eb32cd162e1f59a9
  have hBridge3 : q11EdgeS001G023082P05AtanDown = N3.frac (80268508399) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80268508399 : Int) * (80268508399 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6443033440600333543201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanDown) = N3.frac (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P05AtanDown ^ 2) = (q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanDown) := pow_two q11EdgeS001G023082P05AtanDown
  have hBridge10 : (q11EdgeS001G023082P05AtanDown ^ 2) = N3.frac (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41512679916694171788355855645972266933326401 : Int) * (6443033440600333543201 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (267467584912198417307639386207221962658230863750515448741367349601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P05AtanP2 * (q11EdgeS001G023082P05AtanDown ^ 2)) = N3.frac (267467584912198417307639386207221962658230863750515448741367349601) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (267467584912198417307639386207221962658230863750515448741367349601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (267467584912198417307639386207221962658230863750515448741367349601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P05AtanP2 * (q11EdgeS001G023082P05AtanDown ^ 2)) = q11EdgeS001G023082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P05AtanDown ^ 2) 2 q11EdgeS001G023082P05AtanP2 q11EdgeS001G023082P05AtanP3 q11EdgeS001G023082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a3efd4e77f2fcfdd : q11EdgeS001G023082P05AtanP4 = N3.frac (1723302593865903629569949737142845430476375156042335900518837355836407214287502803612801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G023082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P05AtanP4_exact : (q11EdgeS001G023082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G023082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G023082P05AtanP4 = N3.frac (1723302593865903629569949737142845430476375156042335900518837355836407214287502803612801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a3efd4e77f2fcfdd
  have hBridge2 : q11EdgeS001G023082P05AtanP3 = N3.frac (267467584912198417307639386207221962658230863750515448741367349601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ef6f17af11ac6882
  have hBridge3 : q11EdgeS001G023082P05AtanDown = N3.frac (80268508399) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80268508399 : Int) * (80268508399 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6443033440600333543201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanDown) = N3.frac (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P05AtanDown ^ 2) = (q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanDown) := pow_two q11EdgeS001G023082P05AtanDown
  have hBridge10 : (q11EdgeS001G023082P05AtanDown ^ 2) = N3.frac (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (267467584912198417307639386207221962658230863750515448741367349601 : Int) * (6443033440600333543201 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1723302593865903629569949737142845430476375156042335900518837355836407214287502803612801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P05AtanP3 * (q11EdgeS001G023082P05AtanDown ^ 2)) = N3.frac (1723302593865903629569949737142845430476375156042335900518837355836407214287502803612801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1723302593865903629569949737142845430476375156042335900518837355836407214287502803612801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1723302593865903629569949737142845430476375156042335900518837355836407214287502803612801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P05AtanP3 * (q11EdgeS001G023082P05AtanDown ^ 2)) = q11EdgeS001G023082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P05AtanDown ^ 2) 3 q11EdgeS001G023082P05AtanP3 q11EdgeS001G023082P05AtanP4 q11EdgeS001G023082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_519f47757f1dc058 : q11EdgeS001G023082P05AtanP5 = N3.frac (11103296240551312313319550789733897286884923251910942669505207209094229535185934717638124283852534088010116001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G023082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P05AtanP5_exact : (q11EdgeS001G023082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G023082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G023082P05AtanP5 = N3.frac (11103296240551312313319550789733897286884923251910942669505207209094229535185934717638124283852534088010116001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_519f47757f1dc058
  have hBridge2 : q11EdgeS001G023082P05AtanP4 = N3.frac (1723302593865903629569949737142845430476375156042335900518837355836407214287502803612801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a3efd4e77f2fcfdd
  have hBridge3 : q11EdgeS001G023082P05AtanDown = N3.frac (80268508399) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80268508399 : Int) * (80268508399 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6443033440600333543201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanDown) = N3.frac (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P05AtanDown ^ 2) = (q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanDown) := pow_two q11EdgeS001G023082P05AtanDown
  have hBridge10 : (q11EdgeS001G023082P05AtanDown ^ 2) = N3.frac (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1723302593865903629569949737142845430476375156042335900518837355836407214287502803612801 : Int) * (6443033440600333543201 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (11103296240551312313319550789733897286884923251910942669505207209094229535185934717638124283852534088010116001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P05AtanP4 * (q11EdgeS001G023082P05AtanDown ^ 2)) = N3.frac (11103296240551312313319550789733897286884923251910942669505207209094229535185934717638124283852534088010116001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11103296240551312313319550789733897286884923251910942669505207209094229535185934717638124283852534088010116001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (11103296240551312313319550789733897286884923251910942669505207209094229535185934717638124283852534088010116001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P05AtanP4 * (q11EdgeS001G023082P05AtanDown ^ 2)) = q11EdgeS001G023082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P05AtanDown ^ 2) 4 q11EdgeS001G023082P05AtanP4 q11EdgeS001G023082P05AtanP5 q11EdgeS001G023082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c07f6de179f8046a : q11EdgeS001G023082P05AtanP6 = N3.frac (71538908978764070443902135282739374712671462238065974285311565609211231583593861290140748069116701779233872912359819550411354859201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G023082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P05AtanP6_exact : (q11EdgeS001G023082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G023082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G023082P05AtanP6 = N3.frac (71538908978764070443902135282739374712671462238065974285311565609211231583593861290140748069116701779233872912359819550411354859201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c07f6de179f8046a
  have hBridge2 : q11EdgeS001G023082P05AtanP5 = N3.frac (11103296240551312313319550789733897286884923251910942669505207209094229535185934717638124283852534088010116001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_519f47757f1dc058
  have hBridge3 : q11EdgeS001G023082P05AtanDown = N3.frac (80268508399) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80268508399 : Int) * (80268508399 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6443033440600333543201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanDown) = N3.frac (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P05AtanDown ^ 2) = (q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanDown) := pow_two q11EdgeS001G023082P05AtanDown
  have hBridge10 : (q11EdgeS001G023082P05AtanDown ^ 2) = N3.frac (6443033440600333543201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11103296240551312313319550789733897286884923251910942669505207209094229535185934717638124283852534088010116001 : Int) * (6443033440600333543201 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (71538908978764070443902135282739374712671462238065974285311565609211231583593861290140748069116701779233872912359819550411354859201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P05AtanP5 * (q11EdgeS001G023082P05AtanDown ^ 2)) = N3.frac (71538908978764070443902135282739374712671462238065974285311565609211231583593861290140748069116701779233872912359819550411354859201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71538908978764070443902135282739374712671462238065974285311565609211231583593861290140748069116701779233872912359819550411354859201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (71538908978764070443902135282739374712671462238065974285311565609211231583593861290140748069116701779233872912359819550411354859201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P05AtanP5 * (q11EdgeS001G023082P05AtanDown ^ 2)) = q11EdgeS001G023082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P05AtanDown ^ 2) 5 q11EdgeS001G023082P05AtanP5 q11EdgeS001G023082P05AtanP6 q11EdgeS001G023082P05AtanP5_exact hBridge19
def q11EdgeS001G023082P05AtanSeries : QI := ⟨((11267302311870579777826643178114200325001630748123414417258089388656877823118186742248052280496721995114810564902936671560857994693857432594065881104121980029401 : Rat) / (45045 * 2 ^ 520)), ((11267302312011238735563734433513470758116059561202050265491358213950589994345036805465456963421865400977338647540305369526957297817854678423952467678115160356391 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G023082P05AtanShifted : QI := ⟨((11267302311870579777826643178114200325001630748123414417258089388656877823118186742248052280496721995114810564902936671560857994693857432594065881104121980029401 : Rat) / (45045 * 2 ^ 520)), ((11267302312011238735563734433513470758116059561202050265491358213950589994345036805465456963421865400977338647540305369526957297817854678423952467678115160356391 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G023082P05AtanPositive : QI := ⟨((4417367859089101821000473424640892215072942921863799819147988017955399933935522849948725870871194942355110125492762426256485897073386873975983428580939603354370068205462405557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4417367859091784677722545134882223863320524940083083671570950647426818317565174569605001365726417872272105742981077183585253293694911119885780944191588927216032618039922343499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G023082P05AtanValue : QI := ⟨((1646982461921 : Rat) / 1099511627776), ((1646982461923 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c971f3bd700d2cdd : q11EdgeS001G023082P05AtanSeries.lo = N3.frac (11267302311870579777826643178114200325001630748123414417258089388656877823118186742248052280496721995114810564902936671560857994693857432594065881104121980029401) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a4390bba02c38e1a : q11EdgeS001G023082P05AtanSeries.hi = N3.frac (11267302312011238735563734433513470758116059561202050265491358213950589994345036805465456963421865400977338647540305369526957297817854678423952467678115160356391) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P05AtanSeries_exact : atser q11EdgeS001G023082P05AtanRatio = q11EdgeS001G023082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G023082P05AtanRatio q11EdgeS001G023082P05AtanDown q11EdgeS001G023082P05AtanUp q11EdgeS001G023082P05AtanH0 q11EdgeS001G023082P05AtanP6 q11EdgeS001G023082P05AtanSeries
    q11EdgeS001G023082P05AtanDown_exact q11EdgeS001G023082P05AtanUp_exact q11EdgeS001G023082P05AtanH0_exact q11EdgeS001G023082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P05AtanDown = N3.frac (80268508399) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G023082P05AtanUp = N3.frac (5016781775) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G023082P05AtanH0 = N3.frac (8931651081570058242184627774000496384643586438834401459360686672498520249502686330390671331128628493820164341889822777626853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ff4aa325931d4d40
  have hBridge7 : q11EdgeS001G023082P05AtanP6 = N3.frac (71538908978764070443902135282739374712671462238065974285311565609211231583593861290140748069116701779233872912359819550411354859201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c07f6de179f8046a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (80268508399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80268508399 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G023082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (80268508399 : Int) * (8931651081570058242184627774000496384643586438834401459360686672498520249502686330390671331128628493820164341889822777626853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (716930309857943654119715970586047517880932852687061653310831135341854834962277953284026090693946826405554581072543547158562559318438347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanH0) = N3.frac (716930309857943654119715970586047517880932852687061653310831135341854834962277953284026090693946826405554581072543547158562559318438347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (80268508399 : Int) * (71538908978764070443902135282739374712671462238065974285311565609211231583593861290140748069116701779233872912359819550411354859201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5742321516217220301065786204276599738852077478383809994436649426434811294132837925572503612278037009277612371651052766492318241420744930929199 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanP6) = N3.frac (5742321516217220301065786204276599738852077478383809994436649426434811294132837925572503612278037009277612371651052766492318241420744930929199) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5742321516217220301065786204276599738852077478383809994436649426434811294132837925572503612278037009277612371651052766492318241420744930929199 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5742321516217220301065786204276599738852077478383809994436649426434811294132837925572503612278037009277612371651052766492318241420744930929199 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanP6) / (13 : Rat)) = N3.frac (5742321516217220301065786204276599738852077478383809994436649426434811294132837925572503612278037009277612371651052766492318241420744930929199) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((716930309857943654119715970586047517880932852687061653310831135341854834962277953284026090693946826405554581072543547158562559318438347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5742321516217220301065786204276599738852077478383809994436649426434811294132837925572503612278037009277612371651052766492318241420744930929199 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11267302311870579777826643178114200325001630748123414417258089388656877823118186742248052280496721995114810564902936671560857994693857432594065881104121980029401 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanH0) - ((q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanP6) / (13 : Rat))) = N3.frac (11267302311870579777826643178114200325001630748123414417258089388656877823118186742248052280496721995114810564902936671560857994693857432594065881104121980029401) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((716930309857943654119715970586047517880932852687061653310831135341854834962277953284026090693946826405554581072543547158562559318438347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5742321516217220301065786204276599738852077478383809994436649426434811294132837925572503612278037009277612371651052766492318241420744930929199 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11267302311870619572114750563450886710900026384959604662155014588460139269098711935490320621063546212564843651699410965414593536489529224359478926866493319378471 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanH0) + ((q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanP6) / (13 : Rat))) = N3.frac (11267302311870619572114750563450886710900026384959604662155014588460139269098711935490320621063546212564843651699410965414593536489529224359478926866493319378471) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5016781775 : Int) * 1099511627776 - (80268508399 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G023082P05AtanUp - q11EdgeS001G023082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((11267302311870619572114750563450886710900026384959604662155014588460139269098711935490320621063546212564843651699410965414593536489529224359478926866493319378471 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11267302312011238735563734433513470758116059561202050265491358213950589994345036805465456963421865400977338647540305369526957297817854678423952467678115160356391 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanH0) + ((q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G023082P05AtanUp - q11EdgeS001G023082P05AtanDown)) = N3.frac (11267302312011238735563734433513470758116059561202050265491358213950589994345036805465456963421865400977338647540305369526957297817854678423952467678115160356391) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G023082P05AtanSeries.lo = N3.frac (11267302311870579777826643178114200325001630748123414417258089388656877823118186742248052280496721995114810564902936671560857994693857432594065881104121980029401) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c971f3bd700d2cdd
  have hBridge52 : q11EdgeS001G023082P05AtanSeries.hi = N3.frac (11267302312011238735563734433513470758116059561202050265491358213950589994345036805465456963421865400977338647540305369526957297817854678423952467678115160356391) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4390bba02c38e1a
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (11267302311870579777826643178114200325001630748123414417258089388656877823118186742248052280496721995114810564902936671560857994693857432594065881104121980029401 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11267302311870579777826643178114200325001630748123414417258089388656877823118186742248052280496721995114810564902936671560857994693857432594065881104121980029401 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanH0) - ((q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanP6) / (13 : Rat))) = q11EdgeS001G023082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (11267302312011238735563734433513470758116059561202050265491358213950589994345036805465456963421865400977338647540305369526957297817854678423952467678115160356391 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11267302312011238735563734433513470758116059561202050265491358213950589994345036805465456963421865400977338647540305369526957297817854678423952467678115160356391 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanH0) + ((q11EdgeS001G023082P05AtanDown * q11EdgeS001G023082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G023082P05AtanUp - q11EdgeS001G023082P05AtanDown)) = q11EdgeS001G023082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0fda6140549dfd0b : q11EdgeS001G023082P05AtanShifted.lo = N3.frac (11267302311870579777826643178114200325001630748123414417258089388656877823118186742248052280496721995114810564902936671560857994693857432594065881104121980029401) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f068ba393016b519 : q11EdgeS001G023082P05AtanShifted.hi = N3.frac (11267302312011238735563734433513470758116059561202050265491358213950589994345036805465456963421865400977338647540305369526957297817854678423952467678115160356391) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P05AtanShifted_exact : atanS q11EdgeS001G023082P05AtanReduced = q11EdgeS001G023082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G023082P05AtanReduced q11EdgeS001G023082P05AtanRatio q11EdgeS001G023082P05AtanIndex q11EdgeS001G023082P05AtanSeries q11EdgeS001G023082P05AtanShifted
    q11EdgeS001G023082P05AtanIndex_exact q11EdgeS001G023082P05AtanRatio_exact q11EdgeS001G023082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P05AtanSeries.lo = N3.frac (11267302311870579777826643178114200325001630748123414417258089388656877823118186742248052280496721995114810564902936671560857994693857432594065881104121980029401) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c971f3bd700d2cdd
  have hBridge5 : q11EdgeS001G023082P05AtanSeries.hi = N3.frac (11267302312011238735563734433513470758116059561202050265491358213950589994345036805465456963421865400977338647540305369526957297817854678423952467678115160356391) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4390bba02c38e1a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11267302311870579777826643178114200325001630748123414417258089388656877823118186742248052280496721995114810564902936671560857994693857432594065881104121980029401 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11267302311870579777826643178114200325001630748123414417258089388656877823118186742248052280496721995114810564902936671560857994693857432594065881104121980029401 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G023082P05AtanSeries.lo) = N3.frac (11267302311870579777826643178114200325001630748123414417258089388656877823118186742248052280496721995114810564902936671560857994693857432594065881104121980029401) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11267302312011238735563734433513470758116059561202050265491358213950589994345036805465456963421865400977338647540305369526957297817854678423952467678115160356391 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11267302312011238735563734433513470758116059561202050265491358213950589994345036805465456963421865400977338647540305369526957297817854678423952467678115160356391 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G023082P05AtanSeries.hi) = N3.frac (11267302312011238735563734433513470758116059561202050265491358213950589994345036805465456963421865400977338647540305369526957297817854678423952467678115160356391) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G023082P05AtanShifted.lo = N3.frac (11267302311870579777826643178114200325001630748123414417258089388656877823118186742248052280496721995114810564902936671560857994693857432594065881104121980029401) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fda6140549dfd0b
  have hBridge17 : q11EdgeS001G023082P05AtanShifted.hi = N3.frac (11267302312011238735563734433513470758116059561202050265491358213950589994345036805465456963421865400977338647540305369526957297817854678423952467678115160356391) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f068ba393016b519
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (11267302311870579777826643178114200325001630748123414417258089388656877823118186742248052280496721995114810564902936671560857994693857432594065881104121980029401 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11267302311870579777826643178114200325001630748123414417258089388656877823118186742248052280496721995114810564902936671560857994693857432594065881104121980029401 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G023082P05AtanSeries.lo) = q11EdgeS001G023082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (11267302312011238735563734433513470758116059561202050265491358213950589994345036805465456963421865400977338647540305369526957297817854678423952467678115160356391 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11267302312011238735563734433513470758116059561202050265491358213950589994345036805465456963421865400977338647540305369526957297817854678423952467678115160356391 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G023082P05AtanSeries.hi) = q11EdgeS001G023082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G023082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_252b8513bfc691cd : q11EdgeS001G023082P05AtanPositive.lo = N3.frac (4417367859089101821000473424640892215072942921863799819147988017955399933935522849948725870871194942355110125492762426256485897073386873975983428580939603354370068205462405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_780804c9a2dfce92 : q11EdgeS001G023082P05AtanPositive.hi = N3.frac (4417367859091784677722545134882223863320524940083083671570950647426818317565174569605001365726417872272105742981077183585253293694911119885780944191588927216032618039922343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P05AtanPositive_exact : atanP q11EdgeS001G023082P05AtanMagnitude = q11EdgeS001G023082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G023082P05AtanMagnitude q11EdgeS001G023082P05AtanReduced q11EdgeS001G023082P05AtanShifted q11EdgeS001G023082P05AtanPositive
    q11EdgeS001G023082P05AtanReduced_exact q11EdgeS001G023082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P05AtanMagnitude = N3.frac (238900672522045641997) (17440652881250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (17440652881250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17440652881249999999 rfl
  have hInt7 : (1 : Int) * 17440652881250000000 < (238900672522045641997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221460019640795641996 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G023082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G023082P05AtanShifted.lo = N3.frac (11267302311870579777826643178114200325001630748123414417258089388656877823118186742248052280496721995114810564902936671560857994693857432594065881104121980029401) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fda6140549dfd0b
  have hBridge24 : q11EdgeS001G023082P05AtanShifted.hi = N3.frac (11267302312011238735563734433513470758116059561202050265491358213950589994345036805465456963421865400977338647540305369526957297817854678423952467678115160356391) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f068ba393016b519
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (11267302312011238735563734433513470758116059561202050265491358213950589994345036805465456963421865400977338647540305369526957297817854678423952467678115160356391 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4417367859089101821000473424640892215072942921863799819147988017955399933935522849948725870871194942355110125492762426256485897073386873975983428580939603354370068205462405557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G023082P05AtanShifted.hi) = N3.frac (4417367859089101821000473424640892215072942921863799819147988017955399933935522849948725870871194942355110125492762426256485897073386873975983428580939603354370068205462405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (11267302311870579777826643178114200325001630748123414417258089388656877823118186742248052280496721995114810564902936671560857994693857432594065881104121980029401 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4417367859091784677722545134882223863320524940083083671570950647426818317565174569605001365726417872272105742981077183585253293694911119885780944191588927216032618039922343499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G023082P05AtanShifted.lo) = N3.frac (4417367859091784677722545134882223863320524940083083671570950647426818317565174569605001365726417872272105742981077183585253293694911119885780944191588927216032618039922343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G023082P05AtanPositive.lo = N3.frac (4417367859089101821000473424640892215072942921863799819147988017955399933935522849948725870871194942355110125492762426256485897073386873975983428580939603354370068205462405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_252b8513bfc691cd
  have hBridge46 : q11EdgeS001G023082P05AtanPositive.hi = N3.frac (4417367859091784677722545134882223863320524940083083671570950647426818317565174569605001365726417872272105742981077183585253293694911119885780944191588927216032618039922343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_780804c9a2dfce92
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4417367859089101821000473424640892215072942921863799819147988017955399933935522849948725870871194942355110125492762426256485897073386873975983428580939603354370068205462405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4417367859089101821000473424640892215072942921863799819147988017955399933935522849948725870871194942355110125492762426256485897073386873975983428580939603354370068205462405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G023082P05AtanShifted.hi) = q11EdgeS001G023082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4417367859091784677722545134882223863320524940083083671570950647426818317565174569605001365726417872272105742981077183585253293694911119885780944191588927216032618039922343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4417367859091784677722545134882223863320524940083083671570950647426818317565174569605001365726417872272105742981077183585253293694911119885780944191588927216032618039922343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G023082P05AtanShifted.lo) = q11EdgeS001G023082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G023082P05AtanValue_exact : atanI q11EdgeS001G023082P05AtanArgument = q11EdgeS001G023082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G023082P05AtanArgument q11EdgeS001G023082P05AtanMagnitude q11EdgeS001G023082P05AtanPositive q11EdgeS001G023082P05AtanValue
    q11EdgeS001G023082P05AtanMagnitude_exact q11EdgeS001G023082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P05AtanArgument = N3.frac (238900672522045641997) (17440652881250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (17440652881250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17440652881249999999 rfl
  have hInt7 : (0 : Int) * 17440652881250000000 ≤ (238900672522045641997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 238900672522045641997 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G023082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G023082P05AtanPositive.lo = N3.frac (4417367859089101821000473424640892215072942921863799819147988017955399933935522849948725870871194942355110125492762426256485897073386873975983428580939603354370068205462405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_252b8513bfc691cd
  have hBridge10 : q11EdgeS001G023082P05AtanPositive.hi = N3.frac (4417367859091784677722545134882223863320524940083083671570950647426818317565174569605001365726417872272105742981077183585253293694911119885780944191588927216032618039922343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_780804c9a2dfce92
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1646982461921 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4417367859089101821000473424640892215072942921863799819147988017955399933935522849948725870871194942355110125492762426256485897073386873975983428580939603354370068205462405557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2762992545988946794276098182374219600349935350813822102231864779440876692661482219604100317051385583748950974517755731915206916792004645283639581711320889280112748749737951232 rfl
  have hInt13 : (4417367859089101821000473424640892215072942921863799819147988017955399933935522849948725870871194942355110125492762426256485897073386873975983428580939603354370068205462405557 : Int) * 1099511627776 < ((1646982461921 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 186005052664687416418784415497764475882037468466374966613632414076930244519489086890237709125021471428282839212763136056996909630183505318104088793947949119887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G023082P05AtanPositive.lo) = N3.frac (1646982461921) 1099511627776 := root129_rdn_cert (1646982461921 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1646982461923 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4417367859091784677722545134882223863320524940083083671570950647426818317565174569605001365726417872272105742981077183585253293694911119885780944191588927216032618039922343499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2763827108910162338027985943066198232470040022097427403922745038092263174709595474875839419270798480606928650382702714952929708902192950307704630656440460985878453218101428223 rfl
  have hInt17 : (4417367859091784677722545134882223863320524940083083671570950647426818317565174569605001365726417872272105742981077183585253293694911119885780944191588927216032618039922343499 : Int) * 1099511627776 ≤ (1646982461923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 185170489743471872666896654805785843761932797182769664922752155425543762471375831618498606905608574570305163347816153019274117519995200294039039848828377414121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G023082P05AtanPositive.hi) = N3.frac (1646982461923) 1099511627776 := root129_rup_cert (1646982461923 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G023082P05AtanValue.lo = N3.frac (1646982461921) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G023082P05AtanValue.hi = N3.frac (1646982461923) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1646982461921 : Int) * 1099511627776 = (1646982461921 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G023082P05AtanPositive.lo) = q11EdgeS001G023082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1646982461923 : Int) * 1099511627776 = (1646982461923 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G023082P05AtanPositive.hi) = q11EdgeS001G023082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G023082P05 : EV := ⟨⟨((-48822367247 : Rat) / 68719476736), ((-390578937975 : Rat) / 549755813888)⟩, ⟨((934310607803 : Rat) / 2199023255552), ((233577651951 : Rat) / 549755813888)⟩, ⟨((1646982461921 : Rat) / 1099511627776), ((1646982461923 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G023082P05AtU_exact : edge q11EdgeS001G023082P05U q11EdgeS001G023082Y = q11EdgeS001G023082P05 := by
  refine q11Edge082_exact q11EdgeS001G023082P05U q11EdgeS001G023082Y q11EdgeS001G023082P05LogArgument q11EdgeS001G023082P05AtanArgument q11EdgeS001G023082P05LogValue q11EdgeS001G023082P05AtanValue q11EdgeS001G023082P05
    q11EdgeS001G023082P05LogArgument_exact q11EdgeS001G023082P05AtanArgument_exact q11EdgeS001G023082P05LogValue_exact q11EdgeS001G023082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P05U = N3.frac (238900672522045641997) (156621222666752202500) := rfl
  have hBridge5 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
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
  have hInt17 : 0 < (156621222666752202500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156621222666752202499 rfl
  have hInt18 : (0 : Int) * 156621222666752202500 ≤ (238900672522045641997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 238900672522045641997 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G023082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62648489066700881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62648489066700880 rfl
  have hInt22 : (0 : Int) * 62648489066700881 ≤ (6976261152500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6976261152500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G023082P05LogValue.lo = N3.frac (934310607803) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G023082P05LogValue.hi = N3.frac (233577651951) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (934310607803 : Int) * (2199023255552 : Int) = (934310607803 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P05LogValue.lo) = N3.frac (934310607803) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (233577651951 : Int) * (549755813888 : Int) = (233577651951 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P05LogValue.hi) = N3.frac (233577651951) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G023082P05AtanValue.lo = N3.frac (1646982461921) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G023082P05AtanValue.hi = N3.frac (1646982461923) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((934310607803 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1264712647749 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1264712647749) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156621222666752202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344413710957176123532016353280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (238900672522045641997 : Int) * (-1264712647749 : Int) * (344413710957176123532016353280000 : Int) = (-302140702094373113463852421914753 : Int) * 156621222666752202500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P05LogValue.lo) - (1 : Rat))) = N3.frac (-302140702094373113463852421914753) (344413710957176123532016353280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6976261152500000 : Int) * (1646982461921 : Int) * (2152585693482350772075102208 : Int) = (359055617748383838248515625 : Int) * 62648489066700881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G023082Y * q11EdgeS001G023082P05AtanValue.lo) = N3.frac (359055617748383838248515625) (2152585693482350772075102208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344413710957176123532016353280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344413710957176123532016353280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-302140702094373113463852421914753 : Int) * 2152585693482350772075102208 + (359055617748383838248515625 : Int) * 344413710957176123532016353280000) * (344413710957176123532016353280000 : Int) = (-244691803254631699344089921914753 : Int) * 344413710957176123532016353280000 * 2152585693482350772075102208 := rfl
  have hBridge57 : ((q11EdgeS001G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P05AtanValue.lo)) = N3.frac (-244691803254631699344089921914753) (344413710957176123532016353280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((233577651951 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-316178161937 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P05LogValue.hi) - (1 : Rat)) = N3.frac (-316178161937) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156621222666752202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86103427739294030883004088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (238900672522045641997 : Int) * (-316178161937 : Int) * (86103427739294030883004088320000 : Int) = (-75535175523533553197832594068189 : Int) * 156621222666752202500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P05LogValue.hi) - (1 : Rat))) = N3.frac (-75535175523533553197832594068189) (86103427739294030883004088320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6976261152500000 : Int) * (1646982461923 : Int) * (2152585693482350772075102208 : Int) = (359055617748819854570546875 : Int) * 62648489066700881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G023082Y * q11EdgeS001G023082P05AtanValue.hi) = N3.frac (359055617748819854570546875) (2152585693482350772075102208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86103427739294030883004088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86103427739294030883004088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-75535175523533553197832594068189 : Int) * 2152585693482350772075102208 + (359055617748819854570546875 : Int) * 86103427739294030883004088320000) * (86103427739294030883004088320000 : Int) = (-61172950813580759015010719068189 : Int) * 86103427739294030883004088320000 * 2152585693482350772075102208 := rfl
  have hBridge77 : ((q11EdgeS001G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P05AtanValue.hi)) = N3.frac (-61172950813580759015010719068189) (86103427739294030883004088320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344413710957176123532016353280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-781157875952 : Int) * 344413710957176123532016353280000 ≤ (-244691803254631699344089921914753 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108935133049717026126842583580672 rfl
  have hInt80 : (-244691803254631699344089921914753 : Int) * 1099511627776 < ((-781157875952 : Int)+1) * 344413710957176123532016353280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 235478577907459097405173769699327 rfl
  have hBridge81 : (rdn ((q11EdgeS001G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P05AtanValue.lo))) = N3.frac (-781157875952) 1099511627776 := root129_rdn_cert (-781157875952 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86103427739294030883004088320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-781157875950 : Int)-1) * 86103427739294030883004088320000 < (-61172950813580759015010719068189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25975072992448477347678661902335 rfl
  have hInt84 : (-61172950813580759015010719068189 : Int) * 1099511627776 ≤ (-781157875950 : Int) * 86103427739294030883004088320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60128354746845553535325426417664 rfl
  have hBridge85 : (rup ((q11EdgeS001G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P05AtanValue.hi))) = N3.frac (-781157875950) 1099511627776 := root129_rup_cert (-781157875950 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G023082P05.g.lo = N3.frac (-48822367247) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-781157875952 : Int) * 68719476736 = (-48822367247 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P05AtanValue.lo))) = q11EdgeS001G023082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G023082P05.g.hi = N3.frac (-390578937975) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-781157875950 : Int) * 549755813888 = (-390578937975 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G023082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P05AtanValue.hi))) = q11EdgeS001G023082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G023082P05.l.lo = N3.frac (934310607803) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (934310607803 : Int) * 2199023255552 = (934310607803 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P05LogValue.lo) = q11EdgeS001G023082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G023082P05.l.hi = N3.frac (233577651951) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (233577651951 : Int) * 549755813888 = (233577651951 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P05LogValue.hi) = q11EdgeS001G023082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G023082P05.a.lo = N3.frac (1646982461921) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1646982461921 : Int) * 1099511627776 = (1646982461921 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G023082P05AtanValue.lo = q11EdgeS001G023082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G023082P05.a.hi = N3.frac (1646982461923) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1646982461923 : Int) * 1099511627776 = (1646982461923 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G023082P05AtanValue.hi = q11EdgeS001G023082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G023082P05_exact : edge (q11EdgeS001G023082X - pinnedEdge 5) q11EdgeS001G023082Y = q11EdgeS001G023082P05 := by
  rw [q11EdgeS001G023082P05U_exact]
  exact q11EdgeS001G023082P05AtU_exact

end Li2Lean.P0.Q11Data
end
