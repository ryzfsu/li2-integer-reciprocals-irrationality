/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G017.Coordinates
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
def q11EdgeS003G017082P08U : Rat := ((5667272546713219850359 : Rat) / 5081936475708313205000)
def q11EdgeS003G017082P08LogArgument : Rat := ((34266393480039171062614760442974114352428881 : Rat) / 25826078343134631049929012346377372025000000)
def q11EdgeS003G017082P08AtanArgument : Rat := ((809610363816174264337 : Rat) / 209392481850000000000)
theorem q11EdgeS003G017082P08U_exact : q11EdgeS003G017082X - pinnedEdge 8 = q11EdgeS003G017082P08U := by
  have hBridge1 : q11EdgeS003G017082X = N3.frac (12019693141348611356609) (5081936475708313205000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12019693141348611356609 : Int) * 32 - (40 : Int) * 5081936475708313205000) * (5081936475708313205000 : Int) = (5667272546713219850359 : Int) * 5081936475708313205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G017082X - pinnedEdge 8) = N3.frac (5667272546713219850359) (5081936475708313205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G017082P08U = N3.frac (5667272546713219850359) (5081936475708313205000) := rfl
  have hInt9 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5667272546713219850359 : Int) * 5081936475708313205000 = (5667272546713219850359 : Int) * 5081936475708313205000 := rfl
  have hBridge12 : (q11EdgeS003G017082X - pinnedEdge 8) = q11EdgeS003G017082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G017082P08LogArgument_exact : q11EdgeS003G017082P08U ^ 2 + q11EdgeS003G017082Y ^ 2 = q11EdgeS003G017082P08LogArgument := by
  have hBridge1 : q11EdgeS003G017082P08U = N3.frac (5667272546713219850359) (5081936475708313205000) := rfl
  have hInt2 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5667272546713219850359 : Int) * (5667272546713219850359 : Int) * (25826078343134631049929012346377372025000000 : Int) = (32117978118729344670912260442974114352428881 : Int) * 5081936475708313205000 * 5081936475708313205000 := rfl
  have hBridge6 : (q11EdgeS003G017082P08U * q11EdgeS003G017082P08U) = N3.frac (32117978118729344670912260442974114352428881) (25826078343134631049929012346377372025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P08U ^ 2) = (q11EdgeS003G017082P08U * q11EdgeS003G017082P08U) := pow_two q11EdgeS003G017082P08U
  have hBridge8 : (q11EdgeS003G017082P08U ^ 2) = N3.frac (32117978118729344670912260442974114352428881) (25826078343134631049929012346377372025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
  have hInt10 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1033043133725385241997160493855094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (293149474590000000 : Int) * (293149474590000000 : Int) * (1033043133725385241997160493855094881 : Int) = (85936614452393055668100000000000000 : Int) * 1016387295141662641 * 1016387295141662641 := rfl
  have hBridge14 : (q11EdgeS003G017082Y * q11EdgeS003G017082Y) = N3.frac (85936614452393055668100000000000000) (1033043133725385241997160493855094881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G017082Y ^ 2) = (q11EdgeS003G017082Y * q11EdgeS003G017082Y) := pow_two q11EdgeS003G017082Y
  have hBridge16 : (q11EdgeS003G017082Y ^ 2) = N3.frac (85936614452393055668100000000000000) (1033043133725385241997160493855094881) := hBridge15.trans hBridge14
  have hInt17 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1033043133725385241997160493855094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((32117978118729344670912260442974114352428881 : Int) * 1033043133725385241997160493855094881 + (85936614452393055668100000000000000 : Int) * 25826078343134631049929012346377372025000000) * (25826078343134631049929012346377372025000000 : Int) = (34266393480039171062614760442974114352428881 : Int) * 25826078343134631049929012346377372025000000 * 1033043133725385241997160493855094881 := rfl
  have hBridge21 : ((q11EdgeS003G017082P08U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = N3.frac (34266393480039171062614760442974114352428881) (25826078343134631049929012346377372025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G017082P08LogArgument = N3.frac (34266393480039171062614760442974114352428881) (25826078343134631049929012346377372025000000) := rfl
  have hInt23 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34266393480039171062614760442974114352428881 : Int) * 25826078343134631049929012346377372025000000 = (34266393480039171062614760442974114352428881 : Int) * 25826078343134631049929012346377372025000000 := rfl
  have hBridge26 : ((q11EdgeS003G017082P08U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = q11EdgeS003G017082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G017082P08AtanArgument_exact : q11EdgeS003G017082P08U / q11EdgeS003G017082Y = q11EdgeS003G017082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G017082P08U = N3.frac (5667272546713219850359) (5081936475708313205000) := rfl
  have hBridge2 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (209392481850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (293149474590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5667272546713219850359 : Int) * 1016387295141662641 * (209392481850000000000 : Int) = (809610363816174264337 : Int) * 5081936475708313205000 * (293149474590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G017082P08U / q11EdgeS003G017082Y) = N3.frac (809610363816174264337) (209392481850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G017082P08AtanArgument = N3.frac (809610363816174264337) (209392481850000000000) := rfl
  have hInt10 : (209392481850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (209392481850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (809610363816174264337 : Int) * 209392481850000000000 = (809610363816174264337 : Int) * 209392481850000000000 := rfl
  have hBridge13 : (q11EdgeS003G017082P08U / q11EdgeS003G017082Y) = q11EdgeS003G017082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G017082P08LogK : Int := 0
def q11EdgeS003G017082P08LogDown : Rat := ((1458847044939 : Rat) / 1099511627776)
def q11EdgeS003G017082P08LogUp : Rat := ((364711761235 : Rat) / 274877906944)
def q11EdgeS003G017082P08LogY : Rat := ((359335417163 : Rat) / 2558358672715)
theorem q11EdgeS003G017082P08LogK_exact : logRed q11EdgeS003G017082P08LogArgument = q11EdgeS003G017082P08LogK := by
  have hBridge1 : q11EdgeS003G017082P08LogArgument = N3.frac (34266393480039171062614760442974114352428881) (25826078343134631049929012346377372025000000) := rfl
  have hInt2 : (25826078343134631049929012346377372025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9207685952036982577343067156635414033886479 : Int) * 34266393480039171062614760442974114352428881 + (12216883480375631241082810540487557353850155 : Int) * 25826078343134631049929012346377372025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G017082P08LogArgument.num = (34266393480039171062614760442974114352428881 : Int) ∧ q11EdgeS003G017082P08LogArgument.den = (25826078343134631049929012346377372025000000 : Nat) := N3.canonical hInt2 (-9207685952036982577343067156635414033886479) (12216883480375631241082810540487557353850155) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 34266393480039171062614760442974114352428881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (34266393480039171062614760442974114352428881 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 34266393480039171062614760442974114352428881 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25826078343134631049929012346377372025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25826078343134631049929012346377372025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25826078343134631049929012346377372025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34266393480039171062614760442974114352428881 : Int) * 1 * (25826078343134631049929012346377372025000000 : Int) = (34266393480039171062614760442974114352428881 : Int) * 25826078343134631049929012346377372025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G017082P08LogArgument / pow2z (0 : Int)) = N3.frac (34266393480039171062614760442974114352428881) (25826078343134631049929012346377372025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25826078343134631049929012346377372025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25826078343134631049929012346377372024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (34266393480039171062614760442974114352428881 : Int) * 3 ≤ (4 : Int) * 25826078343134631049929012346377372025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 505132932421011011871768056587145042713357 rfl
  have hBridge42 : (q11EdgeS003G017082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25826078343134631049929012346377372025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25826078343134631049929012346377372024999999 rfl
  have hInt45 : (2 : Int) * 25826078343134631049929012346377372025000000 ≤ (34266393480039171062614760442974114352428881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51147023753848251087986256636167599007286643 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G017082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G017082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G017082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 34266393480039171062614760442974114352428881 : Int) - (Nat.log2 25826078343134631049929012346377372025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G017082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G017082P08LogDown_exact : rdn (q11EdgeS003G017082P08LogArgument / pow2z q11EdgeS003G017082P08LogK) = q11EdgeS003G017082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G017082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G017082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G017082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P08LogArgument = N3.frac (34266393480039171062614760442974114352428881) (25826078343134631049929012346377372025000000) := rfl
  have hInt10 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34266393480039171062614760442974114352428881 : Int) * 1 * (25826078343134631049929012346377372025000000 : Int) = (34266393480039171062614760442974114352428881 : Int) * 25826078343134631049929012346377372025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P08LogArgument / pow2z q11EdgeS003G017082P08LogK) = N3.frac (34266393480039171062614760442974114352428881) (25826078343134631049929012346377372025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25826078343134631049929012346377372025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1458847044939 : Int) * 25826078343134631049929012346377372025000000 ≤ (34266393480039171062614760442974114352428881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5720573874296246223287413863146656109198656 rfl
  have hInt18 : (34266393480039171062614760442974114352428881 : Int) * 1099511627776 < ((1458847044939 : Int)+1) * 25826078343134631049929012346377372025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20105504468838384826641598483230715915801343 rfl
  have hBridge19 : (rdn (q11EdgeS003G017082P08LogArgument / pow2z q11EdgeS003G017082P08LogK)) = N3.frac (1458847044939) 1099511627776 := root129_rdn_cert (1458847044939 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G017082P08LogDown = N3.frac (1458847044939) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1458847044939 : Int) * 1099511627776 = (1458847044939 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G017082P08LogArgument / pow2z q11EdgeS003G017082P08LogK)) = q11EdgeS003G017082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G017082P08LogUp_exact : rup (q11EdgeS003G017082P08LogArgument / pow2z q11EdgeS003G017082P08LogK) = q11EdgeS003G017082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G017082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G017082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G017082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P08LogArgument = N3.frac (34266393480039171062614760442974114352428881) (25826078343134631049929012346377372025000000) := rfl
  have hInt10 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34266393480039171062614760442974114352428881 : Int) * 1 * (25826078343134631049929012346377372025000000 : Int) = (34266393480039171062614760442974114352428881 : Int) * 25826078343134631049929012346377372025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P08LogArgument / pow2z q11EdgeS003G017082P08LogK) = N3.frac (34266393480039171062614760442974114352428881) (25826078343134631049929012346377372025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25826078343134631049929012346377372025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1458847044940 : Int)-1) * 25826078343134631049929012346377372025000000 < (34266393480039171062614760442974114352428881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5720573874296246223287413863146656109198655 rfl
  have hInt18 : (34266393480039171062614760442974114352428881 : Int) * 1099511627776 ≤ (1458847044940 : Int) * 25826078343134631049929012346377372025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20105504468838384826641598483230715915801344 rfl
  have hBridge19 : (rup (q11EdgeS003G017082P08LogArgument / pow2z q11EdgeS003G017082P08LogK)) = N3.frac (1458847044940) 1099511627776 := root129_rup_cert (1458847044940 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G017082P08LogUp = N3.frac (364711761235) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1458847044940 : Int) * 274877906944 = (364711761235 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G017082P08LogArgument / pow2z q11EdgeS003G017082P08LogK)) = q11EdgeS003G017082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G017082P08LogY_exact : logCoordinate q11EdgeS003G017082P08LogDown = q11EdgeS003G017082P08LogY := by
  have hBridge1 : q11EdgeS003G017082P08LogDown = N3.frac (1458847044939) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1458847044939 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (359335417163 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G017082P08LogDown - (1 : Rat)) = N3.frac (359335417163) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1458847044939 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2558358672715 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G017082P08LogDown + (1 : Rat)) = N3.frac (2558358672715) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (359335417163 : Int) * 1099511627776 * (2558358672715 : Int) = (359335417163 : Int) * 1099511627776 * (2558358672715 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G017082P08LogDown - (1 : Rat)) / (q11EdgeS003G017082P08LogDown + (1 : Rat))) = N3.frac (359335417163) (2558358672715) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G017082P08LogDown = ((q11EdgeS003G017082P08LogDown - (1 : Rat)) / (q11EdgeS003G017082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G017082P08LogDown = N3.frac (359335417163) (2558358672715) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G017082P08LogY = N3.frac (359335417163) (2558358672715) := rfl
  have hInt23 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (359335417163 : Int) * 2558358672715 = (359335417163 : Int) * 2558358672715 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G017082P08LogDown = q11EdgeS003G017082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G017082P08LogH0 : Rat := ((8379693604282016800633685904807124402782045062967110615451854462994847296329143912649075138340614824508253445821052793665590812 : Rat) / 8324296561918902842826840295710373166811096601534536532867033598156224973165542888180298609553653547123589230872498921455078125)
def q11EdgeS003G017082P08LogH1 : Rat := ((429028881483417851470063924973962874770177189604984715283305105551572107035482584766969523806013432423 : Rat) / 1271817165063302679288298429933227122767006659531698845004313164850349972669017692279254436974020703125)
def q11EdgeS003G017082P08LogH2 : Rat := ((39418757047696615423232892129858517503071855897862230719275406189429636551392 : Rat) / 194312983603840797880839527523497807662699835206620571036351218854373999328125)
def q11EdgeS003G017082P08LogH3 : Rat := ((4307248777354308171129808957799483827154756552631743 : Rat) / 29687864446417643206969666889447749132040639979433125)
def q11EdgeS003G017082P08LogH4 : Rat := ((73159287559065986454900596 : Rat) / 647974710727349592061651275)
def q11EdgeS003G017082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082P08LogP1 : Rat := ((129121942027707234968569 : Rat) / 6545199098256056485471225)
def q11EdgeS003G017082P08LogP2 : Rat := ((16672475913006587973951567351599492794417907761 : Rat) / 42839631235811894959552188873661975659510303000625)
def q11EdgeS003G017082P08LogP3 : Rat := ((2152782468297581905619952289503063204450070068984811862521001576164009 : Rat) / 280393915734258005600057038273445609902885765088918572924027732834594515625)
def q11EdgeS003G017082P08LogP4 : Rat := ((277971453069784859243045999597680277805844774357573233782106980666753214040726995364704033121 : Rat) / 1835234004420350186563201197594844332997123606827848261189485086364141374702767232726196878750390625)
def q11EdgeS003G017082P08LogP5 : Rat := ((35892213848634302912417829216436285881184830314278795078097406710725522429149120212410585172715516141823317969973849 : Rat) / 12011971950820927623126753673463741943450355846370182587109716591856024492302370690014860908446830515329854590003605947265625)
def q11EdgeS003G017082P08LogP6 : Rat := ((4634472355809429242513882910229711989695227796455509620325304848790303077541261289535298887155356860236241528490691683714897670983266952081 : Rat) / 78620747980790179159718653157365903178271904130206064330568966359820995282350994042117114961999070180278894497691720354254154521762630511328369140625)
theorem q11EdgeS003G017082P08LogH6_exact : hsum (q11EdgeS003G017082P08LogY ^ 2) 6 0 = q11EdgeS003G017082P08LogH6 := by
  have hBridge1 : q11EdgeS003G017082P08LogY = N3.frac (359335417163) (2558358672715) := rfl
  have hInt2 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (359335417163 : Int) * (359335417163 : Int) * (6545199098256056485471225 : Int) = (129121942027707234968569 : Int) * 2558358672715 * 2558358672715 := rfl
  have hBridge6 : (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogY) = N3.frac (129121942027707234968569) (6545199098256056485471225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P08LogY ^ 2) = (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogY) := pow_two q11EdgeS003G017082P08LogY
  have hBridge8 : (q11EdgeS003G017082P08LogY ^ 2) = N3.frac (129121942027707234968569) (6545199098256056485471225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G017082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G017082P08LogH5_exact : hsum (q11EdgeS003G017082P08LogY ^ 2) 5 1 = q11EdgeS003G017082P08LogH5 := by
  have hBridge1 : q11EdgeS003G017082P08LogY = N3.frac (359335417163) (2558358672715) := rfl
  have hInt2 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (359335417163 : Int) * (359335417163 : Int) * (6545199098256056485471225 : Int) = (129121942027707234968569 : Int) * 2558358672715 * 2558358672715 := rfl
  have hBridge6 : (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogY) = N3.frac (129121942027707234968569) (6545199098256056485471225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P08LogY ^ 2) = (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogY) := pow_two q11EdgeS003G017082P08LogY
  have hBridge8 : (q11EdgeS003G017082P08LogY ^ 2) = N3.frac (129121942027707234968569) (6545199098256056485471225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129121942027707234968569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6545199098256056485471225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G017082P08LogY ^ 2) * q11EdgeS003G017082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082P08LogY ^ 2) * q11EdgeS003G017082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082P08LogY ^ 2) * q11EdgeS003G017082P08LogH6)) = q11EdgeS003G017082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P08LogY ^ 2) 5 0 q11EdgeS003G017082P08LogH6 q11EdgeS003G017082P08LogH5 q11EdgeS003G017082P08LogH6_exact hBridge32
theorem q11EdgeS003G017082P08LogH4_exact : hsum (q11EdgeS003G017082P08LogY ^ 2) 4 2 = q11EdgeS003G017082P08LogH4 := by
  have hBridge1 : q11EdgeS003G017082P08LogY = N3.frac (359335417163) (2558358672715) := rfl
  have hInt2 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (359335417163 : Int) * (359335417163 : Int) * (6545199098256056485471225 : Int) = (129121942027707234968569 : Int) * 2558358672715 * 2558358672715 := rfl
  have hBridge6 : (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogY) = N3.frac (129121942027707234968569) (6545199098256056485471225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P08LogY ^ 2) = (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogY) := pow_two q11EdgeS003G017082P08LogY
  have hBridge8 : (q11EdgeS003G017082P08LogY ^ 2) = N3.frac (129121942027707234968569) (6545199098256056485471225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P08LogH4 = N3.frac (73159287559065986454900596) (647974710727349592061651275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71997190080816621340183475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129121942027707234968569 : Int) * (1 : Int) * (71997190080816621340183475 : Int) = (129121942027707234968569 : Int) * 6545199098256056485471225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G017082P08LogY ^ 2) * q11EdgeS003G017082P08LogH5) = N3.frac (129121942027707234968569) (71997190080816621340183475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71997190080816621340183475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (647974710727349592061651275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71997190080816621340183475 + (129121942027707234968569 : Int) * 9) * (647974710727349592061651275 : Int) = (73159287559065986454900596 : Int) * 9 * 71997190080816621340183475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082P08LogY ^ 2) * q11EdgeS003G017082P08LogH5)) = N3.frac (73159287559065986454900596) (647974710727349592061651275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (647974710727349592061651275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (647974710727349592061651275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73159287559065986454900596 : Int) * 647974710727349592061651275 = (73159287559065986454900596 : Int) * 647974710727349592061651275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082P08LogY ^ 2) * q11EdgeS003G017082P08LogH5)) = q11EdgeS003G017082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P08LogY ^ 2) 4 1 q11EdgeS003G017082P08LogH5 q11EdgeS003G017082P08LogH4 q11EdgeS003G017082P08LogH5_exact hBridge32
theorem q11EdgeS003G017082P08LogH3_exact : hsum (q11EdgeS003G017082P08LogY ^ 2) 3 3 = q11EdgeS003G017082P08LogH3 := by
  have hBridge1 : q11EdgeS003G017082P08LogY = N3.frac (359335417163) (2558358672715) := rfl
  have hInt2 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (359335417163 : Int) * (359335417163 : Int) * (6545199098256056485471225 : Int) = (129121942027707234968569 : Int) * 2558358672715 * 2558358672715 := rfl
  have hBridge6 : (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogY) = N3.frac (129121942027707234968569) (6545199098256056485471225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P08LogY ^ 2) = (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogY) := pow_two q11EdgeS003G017082P08LogY
  have hBridge8 : (q11EdgeS003G017082P08LogY ^ 2) = N3.frac (129121942027707234968569) (6545199098256056485471225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P08LogH3 = N3.frac (4307248777354308171129808957799483827154756552631743) (29687864446417643206969666889447749132040639979433125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P08LogH4 = N3.frac (73159287559065986454900596) (647974710727349592061651275) := rfl
  have hInt19 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (647974710727349592061651275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4241123492345377600995666698492535590291519997061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129121942027707234968569 : Int) * (73159287559065986454900596 : Int) * (4241123492345377600995666698492535590291519997061875 : Int) = (9446469286990081447734608472421176694748079367124 : Int) * 6545199098256056485471225 * 647974710727349592061651275 := rfl
  have hBridge23 : ((q11EdgeS003G017082P08LogY ^ 2) * q11EdgeS003G017082P08LogH4) = N3.frac (9446469286990081447734608472421176694748079367124) (4241123492345377600995666698492535590291519997061875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4241123492345377600995666698492535590291519997061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29687864446417643206969666889447749132040639979433125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4241123492345377600995666698492535590291519997061875 + (9446469286990081447734608472421176694748079367124 : Int) * 7) * (29687864446417643206969666889447749132040639979433125 : Int) = (4307248777354308171129808957799483827154756552631743 : Int) * 7 * 4241123492345377600995666698492535590291519997061875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082P08LogY ^ 2) * q11EdgeS003G017082P08LogH4)) = N3.frac (4307248777354308171129808957799483827154756552631743) (29687864446417643206969666889447749132040639979433125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29687864446417643206969666889447749132040639979433125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29687864446417643206969666889447749132040639979433125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4307248777354308171129808957799483827154756552631743 : Int) * 29687864446417643206969666889447749132040639979433125 = (4307248777354308171129808957799483827154756552631743 : Int) * 29687864446417643206969666889447749132040639979433125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082P08LogY ^ 2) * q11EdgeS003G017082P08LogH4)) = q11EdgeS003G017082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P08LogY ^ 2) 3 2 q11EdgeS003G017082P08LogH4 q11EdgeS003G017082P08LogH3 q11EdgeS003G017082P08LogH4_exact hBridge32
theorem q11EdgeS003G017082P08LogH2_exact : hsum (q11EdgeS003G017082P08LogY ^ 2) 2 4 = q11EdgeS003G017082P08LogH2 := by
  have hBridge1 : q11EdgeS003G017082P08LogY = N3.frac (359335417163) (2558358672715) := rfl
  have hInt2 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (359335417163 : Int) * (359335417163 : Int) * (6545199098256056485471225 : Int) = (129121942027707234968569 : Int) * 2558358672715 * 2558358672715 := rfl
  have hBridge6 : (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogY) = N3.frac (129121942027707234968569) (6545199098256056485471225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P08LogY ^ 2) = (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogY) := pow_two q11EdgeS003G017082P08LogY
  have hBridge8 : (q11EdgeS003G017082P08LogY ^ 2) = N3.frac (129121942027707234968569) (6545199098256056485471225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P08LogH2 = N3.frac (39418757047696615423232892129858517503071855897862230719275406189429636551392) (194312983603840797880839527523497807662699835206620571036351218854373999328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P08LogH3 = N3.frac (4307248777354308171129808957799483827154756552631743) (29687864446417643206969666889447749132040639979433125) := rfl
  have hInt19 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29687864446417643206969666889447749132040639979433125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (194312983603840797880839527523497807662699835206620571036351218854373999328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129121942027707234968569 : Int) * (4307248777354308171129808957799483827154756552631743 : Int) * (194312983603840797880839527523497807662699835206620571036351218854373999328125 : Int) = (556160326928455847064986625158955970531888856538116512005162418554836685767 : Int) * 6545199098256056485471225 * 29687864446417643206969666889447749132040639979433125 := rfl
  have hBridge23 : ((q11EdgeS003G017082P08LogY ^ 2) * q11EdgeS003G017082P08LogH3) = N3.frac (556160326928455847064986625158955970531888856538116512005162418554836685767) (194312983603840797880839527523497807662699835206620571036351218854373999328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (194312983603840797880839527523497807662699835206620571036351218854373999328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (194312983603840797880839527523497807662699835206620571036351218854373999328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 194312983603840797880839527523497807662699835206620571036351218854373999328125 + (556160326928455847064986625158955970531888856538116512005162418554836685767 : Int) * 5) * (194312983603840797880839527523497807662699835206620571036351218854373999328125 : Int) = (39418757047696615423232892129858517503071855897862230719275406189429636551392 : Int) * 5 * 194312983603840797880839527523497807662699835206620571036351218854373999328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082P08LogY ^ 2) * q11EdgeS003G017082P08LogH3)) = N3.frac (39418757047696615423232892129858517503071855897862230719275406189429636551392) (194312983603840797880839527523497807662699835206620571036351218854373999328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (194312983603840797880839527523497807662699835206620571036351218854373999328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (194312983603840797880839527523497807662699835206620571036351218854373999328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39418757047696615423232892129858517503071855897862230719275406189429636551392 : Int) * 194312983603840797880839527523497807662699835206620571036351218854373999328125 = (39418757047696615423232892129858517503071855897862230719275406189429636551392 : Int) * 194312983603840797880839527523497807662699835206620571036351218854373999328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082P08LogY ^ 2) * q11EdgeS003G017082P08LogH3)) = q11EdgeS003G017082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P08LogY ^ 2) 2 3 q11EdgeS003G017082P08LogH3 q11EdgeS003G017082P08LogH2 q11EdgeS003G017082P08LogH3_exact hBridge32
theorem q11EdgeS003G017082P08LogH1_exact : hsum (q11EdgeS003G017082P08LogY ^ 2) 1 5 = q11EdgeS003G017082P08LogH1 := by
  have hBridge1 : q11EdgeS003G017082P08LogY = N3.frac (359335417163) (2558358672715) := rfl
  have hInt2 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (359335417163 : Int) * (359335417163 : Int) * (6545199098256056485471225 : Int) = (129121942027707234968569 : Int) * 2558358672715 * 2558358672715 := rfl
  have hBridge6 : (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogY) = N3.frac (129121942027707234968569) (6545199098256056485471225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P08LogY ^ 2) = (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogY) := pow_two q11EdgeS003G017082P08LogY
  have hBridge8 : (q11EdgeS003G017082P08LogY ^ 2) = N3.frac (129121942027707234968569) (6545199098256056485471225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P08LogH1 = N3.frac (429028881483417851470063924973962874770177189604984715283305105551572107035482584766969523806013432423) (1271817165063302679288298429933227122767006659531698845004313164850349972669017692279254436974020703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P08LogH2 = N3.frac (39418757047696615423232892129858517503071855897862230719275406189429636551392) (194312983603840797880839527523497807662699835206620571036351218854373999328125) := rfl
  have hInt19 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (194312983603840797880839527523497807662699835206620571036351218854373999328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1271817165063302679288298429933227122767006659531698845004313164850349972669017692279254436974020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129121942027707234968569 : Int) * (39418757047696615423232892129858517503071855897862230719275406189429636551392 : Int) * (1271817165063302679288298429933227122767006659531698845004313164850349972669017692279254436974020703125 : Int) = (5089826462316958373964448329553833847841636427751766948534050601455449479143354007218044814673198048 : Int) * 6545199098256056485471225 * 194312983603840797880839527523497807662699835206620571036351218854373999328125 := rfl
  have hBridge23 : ((q11EdgeS003G017082P08LogY ^ 2) * q11EdgeS003G017082P08LogH2) = N3.frac (5089826462316958373964448329553833847841636427751766948534050601455449479143354007218044814673198048) (1271817165063302679288298429933227122767006659531698845004313164850349972669017692279254436974020703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1271817165063302679288298429933227122767006659531698845004313164850349972669017692279254436974020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1271817165063302679288298429933227122767006659531698845004313164850349972669017692279254436974020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1271817165063302679288298429933227122767006659531698845004313164850349972669017692279254436974020703125 + (5089826462316958373964448329553833847841636427751766948534050601455449479143354007218044814673198048 : Int) * 3) * (1271817165063302679288298429933227122767006659531698845004313164850349972669017692279254436974020703125 : Int) = (429028881483417851470063924973962874770177189604984715283305105551572107035482584766969523806013432423 : Int) * 3 * 1271817165063302679288298429933227122767006659531698845004313164850349972669017692279254436974020703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082P08LogY ^ 2) * q11EdgeS003G017082P08LogH2)) = N3.frac (429028881483417851470063924973962874770177189604984715283305105551572107035482584766969523806013432423) (1271817165063302679288298429933227122767006659531698845004313164850349972669017692279254436974020703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1271817165063302679288298429933227122767006659531698845004313164850349972669017692279254436974020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1271817165063302679288298429933227122767006659531698845004313164850349972669017692279254436974020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (429028881483417851470063924973962874770177189604984715283305105551572107035482584766969523806013432423 : Int) * 1271817165063302679288298429933227122767006659531698845004313164850349972669017692279254436974020703125 = (429028881483417851470063924973962874770177189604984715283305105551572107035482584766969523806013432423 : Int) * 1271817165063302679288298429933227122767006659531698845004313164850349972669017692279254436974020703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082P08LogY ^ 2) * q11EdgeS003G017082P08LogH2)) = q11EdgeS003G017082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P08LogY ^ 2) 1 4 q11EdgeS003G017082P08LogH2 q11EdgeS003G017082P08LogH1 q11EdgeS003G017082P08LogH2_exact hBridge32
theorem q11EdgeS003G017082P08LogH0_exact : hsum (q11EdgeS003G017082P08LogY ^ 2) 0 6 = q11EdgeS003G017082P08LogH0 := by
  have hBridge1 : q11EdgeS003G017082P08LogY = N3.frac (359335417163) (2558358672715) := rfl
  have hInt2 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (359335417163 : Int) * (359335417163 : Int) * (6545199098256056485471225 : Int) = (129121942027707234968569 : Int) * 2558358672715 * 2558358672715 := rfl
  have hBridge6 : (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogY) = N3.frac (129121942027707234968569) (6545199098256056485471225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P08LogY ^ 2) = (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogY) := pow_two q11EdgeS003G017082P08LogY
  have hBridge8 : (q11EdgeS003G017082P08LogY ^ 2) = N3.frac (129121942027707234968569) (6545199098256056485471225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P08LogH0 = N3.frac (8379693604282016800633685904807124402782045062967110615451854462994847296329143912649075138340614824508253445821052793665590812) (8324296561918902842826840295710373166811096601534536532867033598156224973165542888180298609553653547123589230872498921455078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P08LogH1 = N3.frac (429028881483417851470063924973962874770177189604984715283305105551572107035482584766969523806013432423) (1271817165063302679288298429933227122767006659531698845004313164850349972669017692279254436974020703125) := rfl
  have hInt19 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1271817165063302679288298429933227122767006659531698845004313164850349972669017692279254436974020703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8324296561918902842826840295710373166811096601534536532867033598156224973165542888180298609553653547123589230872498921455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129121942027707234968569 : Int) * (429028881483417851470063924973962874770177189604984715283305105551572107035482584766969523806013432423 : Int) * (8324296561918902842826840295710373166811096601534536532867033598156224973165542888180298609553653547123589230872498921455078125 : Int) = (55397042363113957806845609096751235970948461432574082584820864838622323163601024468776528786961277384664214948553872210512687 : Int) * 6545199098256056485471225 * 1271817165063302679288298429933227122767006659531698845004313164850349972669017692279254436974020703125 := rfl
  have hBridge23 : ((q11EdgeS003G017082P08LogY ^ 2) * q11EdgeS003G017082P08LogH1) = N3.frac (55397042363113957806845609096751235970948461432574082584820864838622323163601024468776528786961277384664214948553872210512687) (8324296561918902842826840295710373166811096601534536532867033598156224973165542888180298609553653547123589230872498921455078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8324296561918902842826840295710373166811096601534536532867033598156224973165542888180298609553653547123589230872498921455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8324296561918902842826840295710373166811096601534536532867033598156224973165542888180298609553653547123589230872498921455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8324296561918902842826840295710373166811096601534536532867033598156224973165542888180298609553653547123589230872498921455078125 + (55397042363113957806845609096751235970948461432574082584820864838622323163601024468776528786961277384664214948553872210512687 : Int) * 1) * (8324296561918902842826840295710373166811096601534536532867033598156224973165542888180298609553653547123589230872498921455078125 : Int) = (8379693604282016800633685904807124402782045062967110615451854462994847296329143912649075138340614824508253445821052793665590812 : Int) * 1 * 8324296561918902842826840295710373166811096601534536532867033598156224973165542888180298609553653547123589230872498921455078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082P08LogY ^ 2) * q11EdgeS003G017082P08LogH1)) = N3.frac (8379693604282016800633685904807124402782045062967110615451854462994847296329143912649075138340614824508253445821052793665590812) (8324296561918902842826840295710373166811096601534536532867033598156224973165542888180298609553653547123589230872498921455078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8324296561918902842826840295710373166811096601534536532867033598156224973165542888180298609553653547123589230872498921455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8324296561918902842826840295710373166811096601534536532867033598156224973165542888180298609553653547123589230872498921455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8379693604282016800633685904807124402782045062967110615451854462994847296329143912649075138340614824508253445821052793665590812 : Int) * 8324296561918902842826840295710373166811096601534536532867033598156224973165542888180298609553653547123589230872498921455078125 = (8379693604282016800633685904807124402782045062967110615451854462994847296329143912649075138340614824508253445821052793665590812 : Int) * 8324296561918902842826840295710373166811096601534536532867033598156224973165542888180298609553653547123589230872498921455078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082P08LogY ^ 2) * q11EdgeS003G017082P08LogH1)) = q11EdgeS003G017082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P08LogY ^ 2) 0 5 q11EdgeS003G017082P08LogH1 q11EdgeS003G017082P08LogH0 q11EdgeS003G017082P08LogH1_exact hBridge32
theorem q11EdgeS003G017082P08LogP0_exact : (q11EdgeS003G017082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G017082P08LogP0 := by
  have hBridge1 : q11EdgeS003G017082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G017082P08LogP1_exact : (q11EdgeS003G017082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G017082P08LogP1 := by
  have hBridge1 : q11EdgeS003G017082P08LogP1 = N3.frac (129121942027707234968569) (6545199098256056485471225) := rfl
  have hBridge2 : q11EdgeS003G017082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082P08LogY = N3.frac (359335417163) (2558358672715) := rfl
  have hInt4 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (359335417163 : Int) * (359335417163 : Int) * (6545199098256056485471225 : Int) = (129121942027707234968569 : Int) * 2558358672715 * 2558358672715 := rfl
  have hBridge8 : (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogY) = N3.frac (129121942027707234968569) (6545199098256056485471225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P08LogY ^ 2) = (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogY) := pow_two q11EdgeS003G017082P08LogY
  have hBridge10 : (q11EdgeS003G017082P08LogY ^ 2) = N3.frac (129121942027707234968569) (6545199098256056485471225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (129121942027707234968569 : Int) * (6545199098256056485471225 : Int) = (129121942027707234968569 : Int) * 1 * 6545199098256056485471225 := rfl
  have hBridge15 : (q11EdgeS003G017082P08LogP0 * (q11EdgeS003G017082P08LogY ^ 2)) = N3.frac (129121942027707234968569) (6545199098256056485471225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (129121942027707234968569 : Int) * 6545199098256056485471225 = (129121942027707234968569 : Int) * 6545199098256056485471225 := rfl
  have hBridge19 : (q11EdgeS003G017082P08LogP0 * (q11EdgeS003G017082P08LogY ^ 2)) = q11EdgeS003G017082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P08LogY ^ 2) 0 q11EdgeS003G017082P08LogP0 q11EdgeS003G017082P08LogP1 q11EdgeS003G017082P08LogP0_exact hBridge19
theorem q11EdgeS003G017082P08LogP2_exact : (q11EdgeS003G017082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G017082P08LogP2 := by
  have hBridge1 : q11EdgeS003G017082P08LogP2 = N3.frac (16672475913006587973951567351599492794417907761) (42839631235811894959552188873661975659510303000625) := rfl
  have hBridge2 : q11EdgeS003G017082P08LogP1 = N3.frac (129121942027707234968569) (6545199098256056485471225) := rfl
  have hBridge3 : q11EdgeS003G017082P08LogY = N3.frac (359335417163) (2558358672715) := rfl
  have hInt4 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (359335417163 : Int) * (359335417163 : Int) * (6545199098256056485471225 : Int) = (129121942027707234968569 : Int) * 2558358672715 * 2558358672715 := rfl
  have hBridge8 : (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogY) = N3.frac (129121942027707234968569) (6545199098256056485471225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P08LogY ^ 2) = (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogY) := pow_two q11EdgeS003G017082P08LogY
  have hBridge10 : (q11EdgeS003G017082P08LogY ^ 2) = N3.frac (129121942027707234968569) (6545199098256056485471225) := hBridge9.trans hBridge8
  have hInt11 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42839631235811894959552188873661975659510303000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129121942027707234968569 : Int) * (129121942027707234968569 : Int) * (42839631235811894959552188873661975659510303000625 : Int) = (16672475913006587973951567351599492794417907761 : Int) * 6545199098256056485471225 * 6545199098256056485471225 := rfl
  have hBridge15 : (q11EdgeS003G017082P08LogP1 * (q11EdgeS003G017082P08LogY ^ 2)) = N3.frac (16672475913006587973951567351599492794417907761) (42839631235811894959552188873661975659510303000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42839631235811894959552188873661975659510303000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42839631235811894959552188873661975659510303000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16672475913006587973951567351599492794417907761 : Int) * 42839631235811894959552188873661975659510303000625 = (16672475913006587973951567351599492794417907761 : Int) * 42839631235811894959552188873661975659510303000625 := rfl
  have hBridge19 : (q11EdgeS003G017082P08LogP1 * (q11EdgeS003G017082P08LogY ^ 2)) = q11EdgeS003G017082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P08LogY ^ 2) 1 q11EdgeS003G017082P08LogP1 q11EdgeS003G017082P08LogP2 q11EdgeS003G017082P08LogP1_exact hBridge19
theorem q11EdgeS003G017082P08LogP3_exact : (q11EdgeS003G017082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G017082P08LogP3 := by
  have hBridge1 : q11EdgeS003G017082P08LogP3 = N3.frac (2152782468297581905619952289503063204450070068984811862521001576164009) (280393915734258005600057038273445609902885765088918572924027732834594515625) := rfl
  have hBridge2 : q11EdgeS003G017082P08LogP2 = N3.frac (16672475913006587973951567351599492794417907761) (42839631235811894959552188873661975659510303000625) := rfl
  have hBridge3 : q11EdgeS003G017082P08LogY = N3.frac (359335417163) (2558358672715) := rfl
  have hInt4 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (359335417163 : Int) * (359335417163 : Int) * (6545199098256056485471225 : Int) = (129121942027707234968569 : Int) * 2558358672715 * 2558358672715 := rfl
  have hBridge8 : (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogY) = N3.frac (129121942027707234968569) (6545199098256056485471225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P08LogY ^ 2) = (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogY) := pow_two q11EdgeS003G017082P08LogY
  have hBridge10 : (q11EdgeS003G017082P08LogY ^ 2) = N3.frac (129121942027707234968569) (6545199098256056485471225) := hBridge9.trans hBridge8
  have hInt11 : (42839631235811894959552188873661975659510303000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (280393915734258005600057038273445609902885765088918572924027732834594515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16672475913006587973951567351599492794417907761 : Int) * (129121942027707234968569 : Int) * (280393915734258005600057038273445609902885765088918572924027732834594515625 : Int) = (2152782468297581905619952289503063204450070068984811862521001576164009 : Int) * 42839631235811894959552188873661975659510303000625 * 6545199098256056485471225 := rfl
  have hBridge15 : (q11EdgeS003G017082P08LogP2 * (q11EdgeS003G017082P08LogY ^ 2)) = N3.frac (2152782468297581905619952289503063204450070068984811862521001576164009) (280393915734258005600057038273445609902885765088918572924027732834594515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (280393915734258005600057038273445609902885765088918572924027732834594515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (280393915734258005600057038273445609902885765088918572924027732834594515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2152782468297581905619952289503063204450070068984811862521001576164009 : Int) * 280393915734258005600057038273445609902885765088918572924027732834594515625 = (2152782468297581905619952289503063204450070068984811862521001576164009 : Int) * 280393915734258005600057038273445609902885765088918572924027732834594515625 := rfl
  have hBridge19 : (q11EdgeS003G017082P08LogP2 * (q11EdgeS003G017082P08LogY ^ 2)) = q11EdgeS003G017082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P08LogY ^ 2) 2 q11EdgeS003G017082P08LogP2 q11EdgeS003G017082P08LogP3 q11EdgeS003G017082P08LogP2_exact hBridge19
theorem q11EdgeS003G017082P08LogP4_exact : (q11EdgeS003G017082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G017082P08LogP4 := by
  have hBridge1 : q11EdgeS003G017082P08LogP4 = N3.frac (277971453069784859243045999597680277805844774357573233782106980666753214040726995364704033121) (1835234004420350186563201197594844332997123606827848261189485086364141374702767232726196878750390625) := rfl
  have hBridge2 : q11EdgeS003G017082P08LogP3 = N3.frac (2152782468297581905619952289503063204450070068984811862521001576164009) (280393915734258005600057038273445609902885765088918572924027732834594515625) := rfl
  have hBridge3 : q11EdgeS003G017082P08LogY = N3.frac (359335417163) (2558358672715) := rfl
  have hInt4 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (359335417163 : Int) * (359335417163 : Int) * (6545199098256056485471225 : Int) = (129121942027707234968569 : Int) * 2558358672715 * 2558358672715 := rfl
  have hBridge8 : (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogY) = N3.frac (129121942027707234968569) (6545199098256056485471225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P08LogY ^ 2) = (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogY) := pow_two q11EdgeS003G017082P08LogY
  have hBridge10 : (q11EdgeS003G017082P08LogY ^ 2) = N3.frac (129121942027707234968569) (6545199098256056485471225) := hBridge9.trans hBridge8
  have hInt11 : (280393915734258005600057038273445609902885765088918572924027732834594515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1835234004420350186563201197594844332997123606827848261189485086364141374702767232726196878750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2152782468297581905619952289503063204450070068984811862521001576164009 : Int) * (129121942027707234968569 : Int) * (1835234004420350186563201197594844332997123606827848261189485086364141374702767232726196878750390625 : Int) = (277971453069784859243045999597680277805844774357573233782106980666753214040726995364704033121 : Int) * 280393915734258005600057038273445609902885765088918572924027732834594515625 * 6545199098256056485471225 := rfl
  have hBridge15 : (q11EdgeS003G017082P08LogP3 * (q11EdgeS003G017082P08LogY ^ 2)) = N3.frac (277971453069784859243045999597680277805844774357573233782106980666753214040726995364704033121) (1835234004420350186563201197594844332997123606827848261189485086364141374702767232726196878750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1835234004420350186563201197594844332997123606827848261189485086364141374702767232726196878750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1835234004420350186563201197594844332997123606827848261189485086364141374702767232726196878750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (277971453069784859243045999597680277805844774357573233782106980666753214040726995364704033121 : Int) * 1835234004420350186563201197594844332997123606827848261189485086364141374702767232726196878750390625 = (277971453069784859243045999597680277805844774357573233782106980666753214040726995364704033121 : Int) * 1835234004420350186563201197594844332997123606827848261189485086364141374702767232726196878750390625 := rfl
  have hBridge19 : (q11EdgeS003G017082P08LogP3 * (q11EdgeS003G017082P08LogY ^ 2)) = q11EdgeS003G017082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P08LogY ^ 2) 3 q11EdgeS003G017082P08LogP3 q11EdgeS003G017082P08LogP4 q11EdgeS003G017082P08LogP3_exact hBridge19
theorem q11EdgeS003G017082P08LogP5_exact : (q11EdgeS003G017082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G017082P08LogP5 := by
  have hBridge1 : q11EdgeS003G017082P08LogP5 = N3.frac (35892213848634302912417829216436285881184830314278795078097406710725522429149120212410585172715516141823317969973849) (12011971950820927623126753673463741943450355846370182587109716591856024492302370690014860908446830515329854590003605947265625) := rfl
  have hBridge2 : q11EdgeS003G017082P08LogP4 = N3.frac (277971453069784859243045999597680277805844774357573233782106980666753214040726995364704033121) (1835234004420350186563201197594844332997123606827848261189485086364141374702767232726196878750390625) := rfl
  have hBridge3 : q11EdgeS003G017082P08LogY = N3.frac (359335417163) (2558358672715) := rfl
  have hInt4 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (359335417163 : Int) * (359335417163 : Int) * (6545199098256056485471225 : Int) = (129121942027707234968569 : Int) * 2558358672715 * 2558358672715 := rfl
  have hBridge8 : (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogY) = N3.frac (129121942027707234968569) (6545199098256056485471225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P08LogY ^ 2) = (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogY) := pow_two q11EdgeS003G017082P08LogY
  have hBridge10 : (q11EdgeS003G017082P08LogY ^ 2) = N3.frac (129121942027707234968569) (6545199098256056485471225) := hBridge9.trans hBridge8
  have hInt11 : (1835234004420350186563201197594844332997123606827848261189485086364141374702767232726196878750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12011971950820927623126753673463741943450355846370182587109716591856024492302370690014860908446830515329854590003605947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (277971453069784859243045999597680277805844774357573233782106980666753214040726995364704033121 : Int) * (129121942027707234968569 : Int) * (12011971950820927623126753673463741943450355846370182587109716591856024492302370690014860908446830515329854590003605947265625 : Int) = (35892213848634302912417829216436285881184830314278795078097406710725522429149120212410585172715516141823317969973849 : Int) * 1835234004420350186563201197594844332997123606827848261189485086364141374702767232726196878750390625 * 6545199098256056485471225 := rfl
  have hBridge15 : (q11EdgeS003G017082P08LogP4 * (q11EdgeS003G017082P08LogY ^ 2)) = N3.frac (35892213848634302912417829216436285881184830314278795078097406710725522429149120212410585172715516141823317969973849) (12011971950820927623126753673463741943450355846370182587109716591856024492302370690014860908446830515329854590003605947265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12011971950820927623126753673463741943450355846370182587109716591856024492302370690014860908446830515329854590003605947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12011971950820927623126753673463741943450355846370182587109716591856024492302370690014860908446830515329854590003605947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35892213848634302912417829216436285881184830314278795078097406710725522429149120212410585172715516141823317969973849 : Int) * 12011971950820927623126753673463741943450355846370182587109716591856024492302370690014860908446830515329854590003605947265625 = (35892213848634302912417829216436285881184830314278795078097406710725522429149120212410585172715516141823317969973849 : Int) * 12011971950820927623126753673463741943450355846370182587109716591856024492302370690014860908446830515329854590003605947265625 := rfl
  have hBridge19 : (q11EdgeS003G017082P08LogP4 * (q11EdgeS003G017082P08LogY ^ 2)) = q11EdgeS003G017082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P08LogY ^ 2) 4 q11EdgeS003G017082P08LogP4 q11EdgeS003G017082P08LogP5 q11EdgeS003G017082P08LogP4_exact hBridge19
theorem q11EdgeS003G017082P08LogP6_exact : (q11EdgeS003G017082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G017082P08LogP6 := by
  have hBridge1 : q11EdgeS003G017082P08LogP6 = N3.frac (4634472355809429242513882910229711989695227796455509620325304848790303077541261289535298887155356860236241528490691683714897670983266952081) (78620747980790179159718653157365903178271904130206064330568966359820995282350994042117114961999070180278894497691720354254154521762630511328369140625) := rfl
  have hBridge2 : q11EdgeS003G017082P08LogP5 = N3.frac (35892213848634302912417829216436285881184830314278795078097406710725522429149120212410585172715516141823317969973849) (12011971950820927623126753673463741943450355846370182587109716591856024492302370690014860908446830515329854590003605947265625) := rfl
  have hBridge3 : q11EdgeS003G017082P08LogY = N3.frac (359335417163) (2558358672715) := rfl
  have hInt4 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (359335417163 : Int) * (359335417163 : Int) * (6545199098256056485471225 : Int) = (129121942027707234968569 : Int) * 2558358672715 * 2558358672715 := rfl
  have hBridge8 : (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogY) = N3.frac (129121942027707234968569) (6545199098256056485471225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P08LogY ^ 2) = (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogY) := pow_two q11EdgeS003G017082P08LogY
  have hBridge10 : (q11EdgeS003G017082P08LogY ^ 2) = N3.frac (129121942027707234968569) (6545199098256056485471225) := hBridge9.trans hBridge8
  have hInt11 : (12011971950820927623126753673463741943450355846370182587109716591856024492302370690014860908446830515329854590003605947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (78620747980790179159718653157365903178271904130206064330568966359820995282350994042117114961999070180278894497691720354254154521762630511328369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35892213848634302912417829216436285881184830314278795078097406710725522429149120212410585172715516141823317969973849 : Int) * (129121942027707234968569 : Int) * (78620747980790179159718653157365903178271904130206064330568966359820995282350994042117114961999070180278894497691720354254154521762630511328369140625 : Int) = (4634472355809429242513882910229711989695227796455509620325304848790303077541261289535298887155356860236241528490691683714897670983266952081 : Int) * 12011971950820927623126753673463741943450355846370182587109716591856024492302370690014860908446830515329854590003605947265625 * 6545199098256056485471225 := rfl
  have hBridge15 : (q11EdgeS003G017082P08LogP5 * (q11EdgeS003G017082P08LogY ^ 2)) = N3.frac (4634472355809429242513882910229711989695227796455509620325304848790303077541261289535298887155356860236241528490691683714897670983266952081) (78620747980790179159718653157365903178271904130206064330568966359820995282350994042117114961999070180278894497691720354254154521762630511328369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (78620747980790179159718653157365903178271904130206064330568966359820995282350994042117114961999070180278894497691720354254154521762630511328369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (78620747980790179159718653157365903178271904130206064330568966359820995282350994042117114961999070180278894497691720354254154521762630511328369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4634472355809429242513882910229711989695227796455509620325304848790303077541261289535298887155356860236241528490691683714897670983266952081 : Int) * 78620747980790179159718653157365903178271904130206064330568966359820995282350994042117114961999070180278894497691720354254154521762630511328369140625 = (4634472355809429242513882910229711989695227796455509620325304848790303077541261289535298887155356860236241528490691683714897670983266952081 : Int) * 78620747980790179159718653157365903178271904130206064330568966359820995282350994042117114961999070180278894497691720354254154521762630511328369140625 := rfl
  have hBridge19 : (q11EdgeS003G017082P08LogP5 * (q11EdgeS003G017082P08LogY ^ 2)) = q11EdgeS003G017082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P08LogY ^ 2) 5 q11EdgeS003G017082P08LogP5 q11EdgeS003G017082P08LogP6 q11EdgeS003G017082P08LogP5_exact hBridge19
def q11EdgeS003G017082P08LogPositive : QI := ⟨((155460126079 : Rat) / 549755813888), ((310920252197 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G017082P08LogPositive_exact : logPos q11EdgeS003G017082P08LogArgument q11EdgeS003G017082P08LogK = q11EdgeS003G017082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G017082P08LogArgument q11EdgeS003G017082P08LogK q11EdgeS003G017082P08LogDown q11EdgeS003G017082P08LogUp q11EdgeS003G017082P08LogY q11EdgeS003G017082P08LogH0 q11EdgeS003G017082P08LogP6 q11EdgeS003G017082P08LogPositive
    q11EdgeS003G017082P08LogDown_exact q11EdgeS003G017082P08LogUp_exact q11EdgeS003G017082P08LogY_exact q11EdgeS003G017082P08LogH0_exact q11EdgeS003G017082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P08LogDown = N3.frac (1458847044939) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G017082P08LogUp = N3.frac (364711761235) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G017082P08LogY = N3.frac (359335417163) (2558358672715) := rfl
  have hBridge7 : q11EdgeS003G017082P08LogH0 = N3.frac (8379693604282016800633685904807124402782045062967110615451854462994847296329143912649075138340614824508253445821052793665590812) (8324296561918902842826840295710373166811096601534536532867033598156224973165542888180298609553653547123589230872498921455078125) := rfl
  have hBridge8 : q11EdgeS003G017082P08LogP6 = N3.frac (4634472355809429242513882910229711989695227796455509620325304848790303077541261289535298887155356860236241528490691683714897670983266952081) (78620747980790179159718653157365903178271904130206064330568966359820995282350994042117114961999070180278894497691720354254154521762630511328369140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1458847044939 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1458847044938 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G017082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2558358672715 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2558358672714 rfl
  have hInt15 : (0 : Int) * 2558358672715 ≤ (359335417163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 359335417163 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G017082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8324296561918902842826840295710373166811096601534536532867033598156224973165542888180298609553653547123589230872498921455078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (21296536303436882090443515397510868403100188390635544116458382049758270393562734795377356412350045107398057450761834042089082708371630859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (359335417163 : Int) * (8379693604282016800633685904807124402782045062967110615451854462994847296329143912649075138340614824508253445821052793665590812 : Int) * (21296536303436882090443515397510868403100188390635544116458382049758270393562734795377356412350045107398057450761834042089082708371630859375 : Int) = (3011120696992801550154680127354181154328123400467551295552157797202216799545915606406417447261756763550575288290640224659671638348879906356 : Int) * 2558358672715 * 8324296561918902842826840295710373166811096601534536532867033598156224973165542888180298609553653547123589230872498921455078125 := rfl
  have hBridge21 : (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogH0) = N3.frac (3011120696992801550154680127354181154328123400467551295552157797202216799545915606406417447261756763550575288290640224659671638348879906356) (21296536303436882090443515397510868403100188390635544116458382049758270393562734795377356412350045107398057450761834042089082708371630859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (21296536303436882090443515397510868403100188390635544116458382049758270393562734795377356412350045107398057450761834042089082708371630859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (21296536303436882090443515397510868403100188390635544116458382049758270393562734795377356412350045107398057450761834042089082708371630859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3011120696992801550154680127354181154328123400467551295552157797202216799545915606406417447261756763550575288290640224659671638348879906356 : Int) * (21296536303436882090443515397510868403100188390635544116458382049758270393562734795377356412350045107398057450761834042089082708371630859375 : Int) = (6022241393985603100309360254708362308656246800935102591104315594404433599091831212812834894523513527101150576581280449319343276697759812712 : Int) * 1 * 21296536303436882090443515397510868403100188390635544116458382049758270393562734795377356412350045107398057450761834042089082708371630859375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogH0)) = N3.frac (6022241393985603100309360254708362308656246800935102591104315594404433599091831212812834894523513527101150576581280449319343276697759812712) (21296536303436882090443515397510868403100188390635544116458382049758270393562734795377356412350045107398057450761834042089082708371630859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (78620747980790179159718653157365903178271904130206064330568966359820995282350994042117114961999070180278894497691720354254154521762630511328369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (201140072451994879071964867484506076080760908677929713280198325777081126595545765782351615042765008849482448295642106316754608366071158977249008246134940185546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (359335417163 : Int) * (4634472355809429242513882910229711989695227796455509620325304848790303077541261289535298887155356860236241528490691683714897670983266952081 : Int) * (201140072451994879071964867484506076080760908677929713280198325777081126595545765782351615042765008849482448295642106316754608366071158977249008246134940185546875 : Int) = (1665330057305172623387657210366330037974477437469653802189353161605210192277491861820349952029859819763123736371427445930107608160629350618617665966203 : Int) * 2558358672715 * 78620747980790179159718653157365903178271904130206064330568966359820995282350994042117114961999070180278894497691720354254154521762630511328369140625 := rfl
  have hBridge31 : (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogP6) = N3.frac (1665330057305172623387657210366330037974477437469653802189353161605210192277491861820349952029859819763123736371427445930107608160629350618617665966203) (201140072451994879071964867484506076080760908677929713280198325777081126595545765782351615042765008849482448295642106316754608366071158977249008246134940185546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2558358672715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (359335417163 : Int) * (359335417163 : Int) * (6545199098256056485471225 : Int) = (129121942027707234968569 : Int) * 2558358672715 * 2558358672715 := rfl
  have hBridge36 : (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogY) = N3.frac (129121942027707234968569) (6545199098256056485471225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G017082P08LogY ^ 2) = (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogY) := pow_two q11EdgeS003G017082P08LogY
  have hBridge38 : (q11EdgeS003G017082P08LogY ^ 2) = N3.frac (129121942027707234968569) (6545199098256056485471225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6545199098256056485471225 - (129121942027707234968569 : Int) * 1) * (6545199098256056485471225 : Int) = (6416077156228349250502656 : Int) * 1 * 6545199098256056485471225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G017082P08LogY ^ 2)) = N3.frac (6416077156228349250502656) (6545199098256056485471225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (201140072451994879071964867484506076080760908677929713280198325777081126595545765782351615042765008849482448295642106316754608366071158977249008246134940185546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6545199098256056485471225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (197172034752192080189830564574509841753668618549496345871757417766512234134036450774570763864890668851651178948276101497768485974435038437526041159270400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6416077156228349250502656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1665330057305172623387657210366330037974477437469653802189353161605210192277491861820349952029859819763123736371427445930107608160629350618617665966203 : Int) * 6545199098256056485471225 * (197172034752192080189830564574509841753668618549496345871757417766512234134036450774570763864890668851651178948276101497768485974435038437526041159270400000000000 : Int) = (1665330057305172623387657210366330037974477437469653802189353161605210192277491861820349952029859819763123736371427445930107608160629350618617665966203 : Int) * 201140072451994879071964867484506076080760908677929713280198325777081126595545765782351615042765008849482448295642106316754608366071158977249008246134940185546875 * (6416077156228349250502656 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogP6) / ((1 : Rat) - (q11EdgeS003G017082P08LogY ^ 2))) = N3.frac (1665330057305172623387657210366330037974477437469653802189353161605210192277491861820349952029859819763123736371427445930107608160629350618617665966203) (197172034752192080189830564574509841753668618549496345871757417766512234134036450774570763864890668851651178948276101497768485974435038437526041159270400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (197172034752192080189830564574509841753668618549496345871757417766512234134036450774570763864890668851651178948276101497768485974435038437526041159270400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (98586017376096040094915282287254920876834309274748172935878708883256117067018225387285381932445334425825589474138050748884242987217519218763020579635200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1665330057305172623387657210366330037974477437469653802189353161605210192277491861820349952029859819763123736371427445930107608160629350618617665966203 : Int) * (98586017376096040094915282287254920876834309274748172935878708883256117067018225387285381932445334425825589474138050748884242987217519218763020579635200000000000 : Int) = (1665330057305172623387657210366330037974477437469653802189353161605210192277491861820349952029859819763123736371427445930107608160629350618617665966203 : Int) * 1 * 197172034752192080189830564574509841753668618549496345871757417766512234134036450774570763864890668851651178948276101497768485974435038437526041159270400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogP6) / ((1 : Rat) - (q11EdgeS003G017082P08LogY ^ 2)))) = N3.frac (1665330057305172623387657210366330037974477437469653802189353161605210192277491861820349952029859819763123736371427445930107608160629350618617665966203) (98586017376096040094915282287254920876834309274748172935878708883256117067018225387285381932445334425825589474138050748884242987217519218763020579635200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G017082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G017082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G017082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G017082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((364711761235 : Int) * 1099511627776 - (1458847044939 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G017082P08LogUp - q11EdgeS003G017082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1458847044939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1458847044939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1458847044939 : Int) = (1 : Int) * 1099511627776 * (1458847044939 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G017082P08LogUp - q11EdgeS003G017082P08LogDown) / q11EdgeS003G017082P08LogDown) = N3.frac (1) (1458847044939) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (21296536303436882090443515397510868403100188390635544116458382049758270393562734795377356412350045107398057450761834042089082708371630859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (98586017376096040094915282287254920876834309274748172935878708883256117067018225387285381932445334425825589474138050748884242987217519218763020579635200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (22773370013878185261925430208355886722548725442466827948187981752032163042481210064462923226394872252365711168525889722992260130047246939534257753895731200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((6022241393985603100309360254708362308656246800935102591104315594404433599091831212812834894523513527101150576581280449319343276697759812712 : Int) * 98586017376096040094915282287254920876834309274748172935878708883256117067018225387285381932445334425825589474138050748884242987217519218763020579635200000000000 - (1665330057305172623387657210366330037974477437469653802189353161605210192277491861820349952029859819763123736371427445930107608160629350618617665966203 : Int) * 21296536303436882090443515397510868403100188390635544116458382049758270393562734795377356412350045107398057450761834042089082708371630859375) * (22773370013878185261925430208355886722548725442466827948187981752032163042481210064462923226394872252365711168525889722992260130047246939534257753895731200000000000 : Int) = (6439860905822608449002562726013652741884099668940962412399368715960161070674471122114662677271080726870535860591284365545735767557888309844201511853218456231567619 : Int) * 21296536303436882090443515397510868403100188390635544116458382049758270393562734795377356412350045107398057450761834042089082708371630859375 * 98586017376096040094915282287254920876834309274748172935878708883256117067018225387285381932445334425825589474138050748884242987217519218763020579635200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogP6) / ((1 : Rat) - (q11EdgeS003G017082P08LogY ^ 2))))) = N3.frac (6439860905822608449002562726013652741884099668940962412399368715960161070674471122114662677271080726870535860591284365545735767557888309844201511853218456231567619) (22773370013878185261925430208355886722548725442466827948187981752032163042481210064462923226394872252365711168525889722992260130047246939534257753895731200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G017082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (22773370013878185261925430208355886722548725442466827948187981752032163042481210064462923226394872252365711168525889722992260130047246939534257753895731200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (22773370013878185261925430208355886722548725442466827948187981752032163042481210064462923226394872252365711168525889722992260130047246939534257753895731200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((6439860905822608449002562726013652741884099668940962412399368715960161070674471122114662677271080726870535860591284365545735767557888309844201511853218456231567619 : Int) * 1 + (0 : Int) * 22773370013878185261925430208355886722548725442466827948187981752032163042481210064462923226394872252365711168525889722992260130047246939534257753895731200000000000) * (22773370013878185261925430208355886722548725442466827948187981752032163042481210064462923226394872252365711168525889722992260130047246939534257753895731200000000000 : Int) = (6439860905822608449002562726013652741884099668940962412399368715960161070674471122114662677271080726870535860591284365545735767557888309844201511853218456231567619 : Int) * 22773370013878185261925430208355886722548725442466827948187981752032163042481210064462923226394872252365711168525889722992260130047246939534257753895731200000000000 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogP6) / ((1 : Rat) - (q11EdgeS003G017082P08LogY ^ 2))))) + ((q11EdgeS003G017082P08LogK : Rat) * L2.lo)) = N3.frac (6439860905822608449002562726013652741884099668940962412399368715960161070674471122114662677271080726870535860591284365545735767557888309844201511853218456231567619) (22773370013878185261925430208355886722548725442466827948187981752032163042481210064462923226394872252365711168525889722992260130047246939534257753895731200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (21296536303436882090443515397510868403100188390635544116458382049758270393562734795377356412350045107398057450761834042089082708371630859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (98586017376096040094915282287254920876834309274748172935878708883256117067018225387285381932445334425825589474138050748884242987217519218763020579635200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4554674002775637052385086041671177344509745088493365589637596350406432608496242012892584645278974450473142233705177944598452026009449387906851550779146240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((6022241393985603100309360254708362308656246800935102591104315594404433599091831212812834894523513527101150576581280449319343276697759812712 : Int) * 98586017376096040094915282287254920876834309274748172935878708883256117067018225387285381932445334425825589474138050748884242987217519218763020579635200000000000 + (1665330057305172623387657210366330037974477437469653802189353161605210192277491861820349952029859819763123736371427445930107608160629350618617665966203 : Int) * 21296536303436882090443515397510868403100188390635544116458382049758270393562734795377356412350045107398057450761834042089082708371630859375) * (4554674002775637052385086041671177344509745088493365589637596350406432608496242012892584645278974450473142233705177944598452026009449387906851550779146240000000000 : Int) = (1287972181318398187095510495603750074614668829297034197702069754514328446267215646189372783486416480941666219464369506349867049515519604962882454367803963581590681 : Int) * 21296536303436882090443515397510868403100188390635544116458382049758270393562734795377356412350045107398057450761834042089082708371630859375 * 98586017376096040094915282287254920876834309274748172935878708883256117067018225387285381932445334425825589474138050748884242987217519218763020579635200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogP6) / ((1 : Rat) - (q11EdgeS003G017082P08LogY ^ 2))))) = N3.frac (1287972181318398187095510495603750074614668829297034197702069754514328446267215646189372783486416480941666219464369506349867049515519604962882454367803963581590681) (4554674002775637052385086041671177344509745088493365589637596350406432608496242012892584645278974450473142233705177944598452026009449387906851550779146240000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4554674002775637052385086041671177344509745088493365589637596350406432608496242012892584645278974450473142233705177944598452026009449387906851550779146240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1458847044939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4554674002775637052385086041671177344509745088493365589637596350406432608496242012892584645278974450473142233705177944598452026009449387906851550779146240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1287972181318398187095510495603750074614668829297034197702069754514328446267215646189372783486416480941666219464369506349867049515519604962882454367803963581590681 : Int) * 1458847044939 + (1 : Int) * 4554674002775637052385086041671177344509745088493365589637596350406432608496242012892584645278974450473142233705177944598452026009449387906851550779146240000000000) * (4554674002775637052385086041671177344509745088493365589637596350406432608496242012892584645278974450473142233705177944598452026009449387906851550779146240000000000 : Int) = (1287972181321520292335108170815821772117135615245906732883696413829881861648507514897072051577995087798881514073108474734889384064707943232786505907608123581590681 : Int) * 4554674002775637052385086041671177344509745088493365589637596350406432608496242012892584645278974450473142233705177944598452026009449387906851550779146240000000000 * 1458847044939 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogP6) / ((1 : Rat) - (q11EdgeS003G017082P08LogY ^ 2))))) + ((q11EdgeS003G017082P08LogUp - q11EdgeS003G017082P08LogDown) / q11EdgeS003G017082P08LogDown)) = N3.frac (1287972181321520292335108170815821772117135615245906732883696413829881861648507514897072051577995087798881514073108474734889384064707943232786505907608123581590681) (4554674002775637052385086041671177344509745088493365589637596350406432608496242012892584645278974450473142233705177944598452026009449387906851550779146240000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G017082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4554674002775637052385086041671177344509745088493365589637596350406432608496242012892584645278974450473142233705177944598452026009449387906851550779146240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4554674002775637052385086041671177344509745088493365589637596350406432608496242012892584645278974450473142233705177944598452026009449387906851550779146240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1287972181321520292335108170815821772117135615245906732883696413829881861648507514897072051577995087798881514073108474734889384064707943232786505907608123581590681 : Int) * 1 + (0 : Int) * 4554674002775637052385086041671177344509745088493365589637596350406432608496242012892584645278974450473142233705177944598452026009449387906851550779146240000000000) * (4554674002775637052385086041671177344509745088493365589637596350406432608496242012892584645278974450473142233705177944598452026009449387906851550779146240000000000 : Int) = (1287972181321520292335108170815821772117135615245906732883696413829881861648507514897072051577995087798881514073108474734889384064707943232786505907608123581590681 : Int) * 4554674002775637052385086041671177344509745088493365589637596350406432608496242012892584645278974450473142233705177944598452026009449387906851550779146240000000000 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogP6) / ((1 : Rat) - (q11EdgeS003G017082P08LogY ^ 2))))) + ((q11EdgeS003G017082P08LogUp - q11EdgeS003G017082P08LogDown) / q11EdgeS003G017082P08LogDown)) + ((q11EdgeS003G017082P08LogK : Rat) * L2.hi)) = N3.frac (1287972181321520292335108170815821772117135615245906732883696413829881861648507514897072051577995087798881514073108474734889384064707943232786505907608123581590681) (4554674002775637052385086041671177344509745088493365589637596350406432608496242012892584645278974450473142233705177944598452026009449387906851550779146240000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (22773370013878185261925430208355886722548725442466827948187981752032163042481210064462923226394872252365711168525889722992260130047246939534257753895731200000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (310920252158 : Int) * 22773370013878185261925430208355886722548725442466827948187981752032163042481210064462923226394872252365711168525889722992260130047246939534257753895731200000000000 ≤ (6439860905822608449002562726013652741884099668940962412399368715960161070674471122114662677271080726870535860591284365545735767557888309844201511853218456231567619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9600730931804389500172447450058101116204024900252657153224927490008422464418507210991525628379817941037616775637054446538656972314249332064931651908793962902585344 rfl
  have hInt114 : (6439860905822608449002562726013652741884099668940962412399368715960161070674471122114662677271080726870535860591284365545735767557888309844201511853218456231567619 : Int) * 1099511627776 < ((310920252158 : Int)+1) * 22773370013878185261925430208355886722548725442466827948187981752032163042481210064462923226394872252365711168525889722992260130047246939534257753895731200000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13172639082073795761752982758297785606344700542214170794963054262023740578062702853471397598015054311328094392888835276453603157732997607469326101986937237097414655 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogP6) / ((1 : Rat) - (q11EdgeS003G017082P08LogY ^ 2))))) + ((q11EdgeS003G017082P08LogK : Rat) * L2.lo))) = N3.frac (310920252158) 1099511627776 := root129_rdn_cert (310920252158 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4554674002775637052385086041671177344509745088493365589637596350406432608496242012892584645278974450473142233705177944598452026009449387906851550779146240000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((310920252197 : Int)-1) * 4554674002775637052385086041671177344509745088493365589637596350406432608496242012892584645278974450473142233705177944598452026009449387906851550779146240000000000 < (1287972181321520292335108170815821772117135615245906732883696413829881861648507514897072051577995087798881514073108474734889384064707943232786505907608123581590681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1464323112257145581180229296401191167540587591081368950289910316598025498635159158461271490930355622486252878371176854223910810821978078175798983550597773662355455 rfl
  have hInt118 : (1287972181321520292335108170815821772117135615245906732883696413829881861648507514897072051577995087798881514073108474734889384064707943232786505907608123581590681 : Int) * 1099511627776 ≤ (310920252197 : Int) * 4554674002775637052385086041671177344509745088493365589637596350406432608496242012892584645278974450473142233705177944598452026009449387906851550779146240000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3090350890518491471204856745269986176969157497411996639347686033808407109861082854431313154348618827986889355334001090374541215187471309731052567228548466337644544 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogP6) / ((1 : Rat) - (q11EdgeS003G017082P08LogY ^ 2))))) + ((q11EdgeS003G017082P08LogUp - q11EdgeS003G017082P08LogDown) / q11EdgeS003G017082P08LogDown)) + ((q11EdgeS003G017082P08LogK : Rat) * L2.hi))) = N3.frac (310920252197) 1099511627776 := root129_rup_cert (310920252197 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G017082P08LogPositive.lo = N3.frac (155460126079) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G017082P08LogPositive.hi = N3.frac (310920252197) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (310920252158 : Int) * 549755813888 = (155460126079 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogP6) / ((1 : Rat) - (q11EdgeS003G017082P08LogY ^ 2))))) + ((q11EdgeS003G017082P08LogK : Rat) * L2.lo))) = q11EdgeS003G017082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (310920252197 : Int) * 1099511627776 = (310920252197 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G017082P08LogY * q11EdgeS003G017082P08LogP6) / ((1 : Rat) - (q11EdgeS003G017082P08LogY ^ 2))))) + ((q11EdgeS003G017082P08LogUp - q11EdgeS003G017082P08LogDown) / q11EdgeS003G017082P08LogDown)) + ((q11EdgeS003G017082P08LogK : Rat) * L2.hi))) = q11EdgeS003G017082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G017082P08LogValue : QI := ⟨((155460126079 : Rat) / 549755813888), ((310920252197 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G017082P08LogValue_exact : logI q11EdgeS003G017082P08LogArgument = q11EdgeS003G017082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G017082P08LogArgument q11EdgeS003G017082P08LogK q11EdgeS003G017082P08LogPositive q11EdgeS003G017082P08LogValue q11EdgeS003G017082P08LogK_exact q11EdgeS003G017082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P08LogArgument = N3.frac (34266393480039171062614760442974114352428881) (25826078343134631049929012346377372025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25826078343134631049929012346377372025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25826078343134631049929012346377372024999999 rfl
  have hInt7 : (0 : Int) * 25826078343134631049929012346377372025000000 < (34266393480039171062614760442974114352428881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34266393480039171062614760442974114352428880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G017082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082P08LogPositive.lo = N3.frac (155460126079) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G017082P08LogPositive.hi = N3.frac (310920252197) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G017082P08LogValue.lo = N3.frac (155460126079) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G017082P08LogValue.hi = N3.frac (310920252197) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (155460126079 : Int) * 549755813888 = (155460126079 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G017082P08LogPositive.lo = q11EdgeS003G017082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (310920252197 : Int) * 1099511627776 = (310920252197 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G017082P08LogPositive.hi = q11EdgeS003G017082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G017082P08AtanMagnitude : Rat := ((809610363816174264337 : Rat) / 209392481850000000000)
def q11EdgeS003G017082P08AtanReduced : Rat := ((209392481850000000000 : Rat) / 809610363816174264337)
def q11EdgeS003G017082P08AtanRatio : Rat := ((27959563583825735663 : Rat) / 3447833937114697057348)
def q11EdgeS003G017082P08AtanDown : Rat := ((4458141811 : Rat) / 549755813888)
def q11EdgeS003G017082P08AtanUp : Rat := ((8916283623 : Rat) / 1099511627776)
def q11EdgeS003G017082P08AtanIndex : Nat := 1
theorem q11EdgeS003G017082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G017082P08AtanArgument = q11EdgeS003G017082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G017082P08AtanArgument = N3.frac (809610363816174264337) (209392481850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (209392481850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209392481849999999999 rfl
  have hInt5 : (0 : Int) * 209392481850000000000 ≤ (809610363816174264337 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 809610363816174264337 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G017082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G017082P08AtanMagnitude = N3.frac (809610363816174264337) (209392481850000000000) := rfl
  have hInt8 : (209392481850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (209392481850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (809610363816174264337 : Int) * 209392481850000000000 = (809610363816174264337 : Int) * 209392481850000000000 := rfl
  have hBridge11 : q11EdgeS003G017082P08AtanArgument = q11EdgeS003G017082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G017082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G017082P08AtanMagnitude = q11EdgeS003G017082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G017082P08AtanMagnitude = N3.frac (809610363816174264337) (209392481850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (209392481850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209392481849999999999 rfl
  have hInt5 : (1 : Int) * 209392481850000000000 < (809610363816174264337 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 600217881966174264336 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G017082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (209392481850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (809610363816174264337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (809610363816174264337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 209392481850000000000 * (809610363816174264337 : Int) = (209392481850000000000 : Int) * 1 * (809610363816174264337 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G017082P08AtanMagnitude) = N3.frac (209392481850000000000) (809610363816174264337) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G017082P08AtanReduced = N3.frac (209392481850000000000) (809610363816174264337) := rfl
  have hInt14 : (809610363816174264337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (809610363816174264337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (209392481850000000000 : Int) * 809610363816174264337 = (209392481850000000000 : Int) * 809610363816174264337 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G017082P08AtanMagnitude) = q11EdgeS003G017082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G017082P08AtanIndex_exact : atIdx q11EdgeS003G017082P08AtanReduced = q11EdgeS003G017082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G017082P08AtanReduced = N3.frac (209392481850000000000) (809610363816174264337) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (809610363816174264337 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 809610363816174264336 rfl
  have hInt12 : (1 : Int) * 809610363816174264337 ≤ (209392481850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 865529490983825735663 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G017082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (809610363816174264337 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 809610363816174264336 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (209392481850000000000 : Int) * 8 < (3 : Int) * 809610363816174264337 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 753691236648522793010 rfl
  have hBridge25 : q11EdgeS003G017082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G017082P08AtanIndex]
theorem q11EdgeS003G017082P08AtanRatio_exact : (q11EdgeS003G017082P08AtanReduced - (q11EdgeS003G017082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G017082P08AtanReduced * ((q11EdgeS003G017082P08AtanIndex : Rat) / 4)) = q11EdgeS003G017082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G017082P08AtanReduced = N3.frac (209392481850000000000) (809610363816174264337) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G017082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G017082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G017082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G017082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (809610363816174264337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3238441455264697057348 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((209392481850000000000 : Int) * 4 - (1 : Int) * 809610363816174264337) * (3238441455264697057348 : Int) = (27959563583825735663 : Int) * 809610363816174264337 * 4 := rfl
  have hBridge16 : (q11EdgeS003G017082P08AtanReduced - ((q11EdgeS003G017082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (27959563583825735663) (3238441455264697057348) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (809610363816174264337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (809610363816174264337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (209392481850000000000 : Int) * (1 : Int) * (809610363816174264337 : Int) = (52348120462500000000 : Int) * 809610363816174264337 * 4 := rfl
  have hBridge22 : (q11EdgeS003G017082P08AtanReduced * ((q11EdgeS003G017082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (52348120462500000000) (809610363816174264337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (809610363816174264337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (809610363816174264337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 809610363816174264337 + (52348120462500000000 : Int) * 1) * (809610363816174264337 : Int) = (861958484278674264337 : Int) * 1 * 809610363816174264337 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G017082P08AtanReduced * ((q11EdgeS003G017082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (861958484278674264337) (809610363816174264337) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3238441455264697057348 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (809610363816174264337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3447833937114697057348 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (861958484278674264337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (27959563583825735663 : Int) * 809610363816174264337 * (3447833937114697057348 : Int) = (27959563583825735663 : Int) * 3238441455264697057348 * (861958484278674264337 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G017082P08AtanReduced - ((q11EdgeS003G017082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082P08AtanReduced * ((q11EdgeS003G017082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (27959563583825735663) (3447833937114697057348) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G017082P08AtanRatio = N3.frac (27959563583825735663) (3447833937114697057348) := rfl
  have hInt35 : (3447833937114697057348 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3447833937114697057348 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (27959563583825735663 : Int) * 3447833937114697057348 = (27959563583825735663 : Int) * 3447833937114697057348 := rfl
  have hBridge38 : ((q11EdgeS003G017082P08AtanReduced - ((q11EdgeS003G017082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082P08AtanReduced * ((q11EdgeS003G017082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G017082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G017082P08AtanDown_exact : rdn q11EdgeS003G017082P08AtanRatio = q11EdgeS003G017082P08AtanDown := by
  have hBridge1 : q11EdgeS003G017082P08AtanRatio = N3.frac (27959563583825735663) (3447833937114697057348) := rfl
  have hInt2 : 0 < (3447833937114697057348 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (8916283622 : Int) * 3447833937114697057348 ≤ (27959563583825735663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3087255536422257421032 rfl
  have hInt4 : (27959563583825735663 : Int) * 1099511627776 < ((8916283622 : Int)+1) * 3447833937114697057348 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360578400692439636315 rfl
  have hBridge5 : (rdn q11EdgeS003G017082P08AtanRatio) = N3.frac (8916283622) 1099511627776 := root129_rdn_cert (8916283622 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082P08AtanDown = N3.frac (4458141811) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8916283622 : Int) * 549755813888 = (4458141811 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G017082P08AtanRatio) = q11EdgeS003G017082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G017082P08AtanUp_exact : rup q11EdgeS003G017082P08AtanRatio = q11EdgeS003G017082P08AtanUp := by
  have hBridge1 : q11EdgeS003G017082P08AtanRatio = N3.frac (27959563583825735663) (3447833937114697057348) := rfl
  have hInt2 : 0 < (3447833937114697057348 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((8916283623 : Int)-1) * 3447833937114697057348 < (27959563583825735663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3087255536422257421031 rfl
  have hInt4 : (27959563583825735663 : Int) * 1099511627776 ≤ (8916283623 : Int) * 3447833937114697057348 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360578400692439636316 rfl
  have hBridge5 : (rup q11EdgeS003G017082P08AtanRatio) = N3.frac (8916283623) 1099511627776 := root129_rup_cert (8916283623 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082P08AtanUp = N3.frac (8916283623) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8916283623 : Int) * 1099511627776 = (8916283623 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G017082P08AtanRatio) = q11EdgeS003G017082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G017082P08AtanH0 : Rat := ((8737597366562046610511136537094172125932680810573886631975430604195264470429915720667306544259567073772294573445889404077 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G017082P08AtanH1 : Rat := ((9636592535675315157006982507193655547086448272441619639014199572000523695796309995809768329018523 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G017082P08AtanH2 : Rat := ((19130742265743104622864905402235057837495793124746650561308295454839265117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G017082P08AtanH3 : Rat := ((9042578877747136804197553729252577401872073588399 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G017082P08AtanH4 : Rat := ((3324367128684567353204495 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G017082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082P08AtanP1 : Rat := ((19875028406986359721 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G017082P08AtanP2 : Rat := ((395016754178514755783791374951211197841 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G017082P08AtanP3 : Rat := ((7850969210533528581534851770242403018114243937160524562361 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G017082P08AtanP4 : Rat := ((156038236081729154773499507525395387634593383547595428254769189966110043061281 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G017082P08AtanP5 : Rat := ((3101264374700410919728579710394198888055311041230056569303724872384296938299211375277309113062601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G017082P08AtanP6 : Rat := ((61637717544745457032854844327488791636583603858853558327094337574759265826421391143876809096000413445635190577894321 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G017082P08AtanH6_exact : hsum (-q11EdgeS003G017082P08AtanDown ^ 2) 6 0 = q11EdgeS003G017082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G017082P08AtanDown = N3.frac (4458141811) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4458141811 : Int) * (4458141811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (19875028406986359721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanDown) = N3.frac (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P08AtanDown ^ 2) = (q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanDown) := pow_two q11EdgeS003G017082P08AtanDown
  have hBridge8 : (q11EdgeS003G017082P08AtanDown ^ 2) = N3.frac (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P08AtanDown ^ 2)) = N3.frac (-19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G017082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G017082P08AtanH5_exact : hsum (-q11EdgeS003G017082P08AtanDown ^ 2) 5 1 = q11EdgeS003G017082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G017082P08AtanDown = N3.frac (4458141811) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4458141811 : Int) * (4458141811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (19875028406986359721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanDown) = N3.frac (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P08AtanDown ^ 2) = (q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanDown) := pow_two q11EdgeS003G017082P08AtanDown
  have hBridge8 : (q11EdgeS003G017082P08AtanDown ^ 2) = N3.frac (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P08AtanDown ^ 2)) = N3.frac (-19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-19875028406986359721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P08AtanDown ^ 2)) * q11EdgeS003G017082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082P08AtanDown ^ 2)) * q11EdgeS003G017082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082P08AtanDown ^ 2)) * q11EdgeS003G017082P08AtanH6)) = q11EdgeS003G017082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P08AtanDown ^ 2) 5 0 q11EdgeS003G017082P08AtanH6 q11EdgeS003G017082P08AtanH5 q11EdgeS003G017082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6751734a7e117205 : q11EdgeS003G017082P08AtanH4 = N3.frac (3324367128684567353204495) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G017082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P08AtanH4_exact : hsum (-q11EdgeS003G017082P08AtanDown ^ 2) 4 2 = q11EdgeS003G017082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G017082P08AtanDown = N3.frac (4458141811) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4458141811 : Int) * (4458141811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (19875028406986359721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanDown) = N3.frac (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P08AtanDown ^ 2) = (q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanDown) := pow_two q11EdgeS003G017082P08AtanDown
  have hBridge8 : (q11EdgeS003G017082P08AtanDown ^ 2) = N3.frac (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P08AtanDown ^ 2)) = N3.frac (-19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P08AtanH4 = N3.frac (3324367128684567353204495) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6751734a7e117205
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-19875028406986359721 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-19875028406986359721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P08AtanDown ^ 2)) * q11EdgeS003G017082P08AtanH5) = N3.frac (-19875028406986359721) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-19875028406986359721 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324367128684567353204495 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082P08AtanDown ^ 2)) * q11EdgeS003G017082P08AtanH5)) = N3.frac (3324367128684567353204495) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324367128684567353204495 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324367128684567353204495 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082P08AtanDown ^ 2)) * q11EdgeS003G017082P08AtanH5)) = q11EdgeS003G017082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P08AtanDown ^ 2) 4 1 q11EdgeS003G017082P08AtanH5 q11EdgeS003G017082P08AtanH4 q11EdgeS003G017082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_03fbb70dab1171a8 : q11EdgeS003G017082P08AtanH3 = N3.frac (9042578877747136804197553729252577401872073588399) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G017082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P08AtanH3_exact : hsum (-q11EdgeS003G017082P08AtanDown ^ 2) 3 3 = q11EdgeS003G017082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G017082P08AtanDown = N3.frac (4458141811) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4458141811 : Int) * (4458141811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (19875028406986359721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanDown) = N3.frac (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P08AtanDown ^ 2) = (q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanDown) := pow_two q11EdgeS003G017082P08AtanDown
  have hBridge8 : (q11EdgeS003G017082P08AtanDown ^ 2) = N3.frac (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P08AtanDown ^ 2)) = N3.frac (-19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P08AtanH3 = N3.frac (9042578877747136804197553729252577401872073588399) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_03fbb70dab1171a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P08AtanH4 = N3.frac (3324367128684567353204495) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6751734a7e117205
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-19875028406986359721 : Int) * (3324367128684567353204495 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-66071891117857455392310454203397464144145895 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P08AtanDown ^ 2)) * q11EdgeS003G017082P08AtanH4) = N3.frac (-66071891117857455392310454203397464144145895) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-66071891117857455392310454203397464144145895 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042578877747136804197553729252577401872073588399 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082P08AtanDown ^ 2)) * q11EdgeS003G017082P08AtanH4)) = N3.frac (9042578877747136804197553729252577401872073588399) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042578877747136804197553729252577401872073588399 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042578877747136804197553729252577401872073588399 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082P08AtanDown ^ 2)) * q11EdgeS003G017082P08AtanH4)) = q11EdgeS003G017082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P08AtanDown ^ 2) 3 2 q11EdgeS003G017082P08AtanH4 q11EdgeS003G017082P08AtanH3 q11EdgeS003G017082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_97a339ff99cc0ca8 : q11EdgeS003G017082P08AtanH2 = N3.frac (19130742265743104622864905402235057837495793124746650561308295454839265117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G017082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P08AtanH2_exact : hsum (-q11EdgeS003G017082P08AtanDown ^ 2) 2 4 = q11EdgeS003G017082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G017082P08AtanDown = N3.frac (4458141811) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4458141811 : Int) * (4458141811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (19875028406986359721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanDown) = N3.frac (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P08AtanDown ^ 2) = (q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanDown) := pow_two q11EdgeS003G017082P08AtanDown
  have hBridge8 : (q11EdgeS003G017082P08AtanDown ^ 2) = N3.frac (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P08AtanDown ^ 2)) = N3.frac (-19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P08AtanH2 = N3.frac (19130742265743104622864905402235057837495793124746650561308295454839265117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_97a339ff99cc0ca8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P08AtanH3 = N3.frac (9042578877747136804197553729252577401872073588399) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_03fbb70dab1171a8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-19875028406986359721 : Int) * (9042578877747136804197553729252577401872073588399 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-179721512067639180847569599371343339736189221932193920444338706476679 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P08AtanDown ^ 2)) * q11EdgeS003G017082P08AtanH3) = N3.frac (-179721512067639180847569599371343339736189221932193920444338706476679) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-179721512067639180847569599371343339736189221932193920444338706476679 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19130742265743104622864905402235057837495793124746650561308295454839265117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082P08AtanDown ^ 2)) * q11EdgeS003G017082P08AtanH3)) = N3.frac (19130742265743104622864905402235057837495793124746650561308295454839265117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19130742265743104622864905402235057837495793124746650561308295454839265117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19130742265743104622864905402235057837495793124746650561308295454839265117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082P08AtanDown ^ 2)) * q11EdgeS003G017082P08AtanH3)) = q11EdgeS003G017082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P08AtanDown ^ 2) 2 3 q11EdgeS003G017082P08AtanH3 q11EdgeS003G017082P08AtanH2 q11EdgeS003G017082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_33f45739762a5767 : q11EdgeS003G017082P08AtanH1 = N3.frac (9636592535675315157006982507193655547086448272441619639014199572000523695796309995809768329018523) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G017082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P08AtanH1_exact : hsum (-q11EdgeS003G017082P08AtanDown ^ 2) 1 5 = q11EdgeS003G017082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G017082P08AtanDown = N3.frac (4458141811) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4458141811 : Int) * (4458141811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (19875028406986359721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanDown) = N3.frac (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P08AtanDown ^ 2) = (q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanDown) := pow_two q11EdgeS003G017082P08AtanDown
  have hBridge8 : (q11EdgeS003G017082P08AtanDown ^ 2) = N3.frac (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P08AtanDown ^ 2)) = N3.frac (-19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P08AtanH1 = N3.frac (9636592535675315157006982507193655547086448272441619639014199572000523695796309995809768329018523) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_33f45739762a5767
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P08AtanH2 = N3.frac (19130742265743104622864905402235057837495793124746650561308295454839265117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_97a339ff99cc0ca8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-19875028406986359721 : Int) * (19130742265743104622864905402235057837495793124746650561308295454839265117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-380224045978378798681831188503407468722521784684850395304557041131707628064360739142649152357 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P08AtanDown ^ 2)) * q11EdgeS003G017082P08AtanH2) = N3.frac (-380224045978378798681831188503407468722521784684850395304557041131707628064360739142649152357) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-380224045978378798681831188503407468722521784684850395304557041131707628064360739142649152357 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636592535675315157006982507193655547086448272441619639014199572000523695796309995809768329018523 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082P08AtanDown ^ 2)) * q11EdgeS003G017082P08AtanH2)) = N3.frac (9636592535675315157006982507193655547086448272441619639014199572000523695796309995809768329018523) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636592535675315157006982507193655547086448272441619639014199572000523695796309995809768329018523 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636592535675315157006982507193655547086448272441619639014199572000523695796309995809768329018523 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082P08AtanDown ^ 2)) * q11EdgeS003G017082P08AtanH2)) = q11EdgeS003G017082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P08AtanDown ^ 2) 1 4 q11EdgeS003G017082P08AtanH2 q11EdgeS003G017082P08AtanH1 q11EdgeS003G017082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1970edb4e9da2e04 : q11EdgeS003G017082P08AtanH0 = N3.frac (8737597366562046610511136537094172125932680810573886631975430604195264470429915720667306544259567073772294573445889404077) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G017082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P08AtanH0_exact : hsum (-q11EdgeS003G017082P08AtanDown ^ 2) 0 6 = q11EdgeS003G017082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G017082P08AtanDown = N3.frac (4458141811) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4458141811 : Int) * (4458141811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (19875028406986359721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanDown) = N3.frac (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P08AtanDown ^ 2) = (q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanDown) := pow_two q11EdgeS003G017082P08AtanDown
  have hBridge8 : (q11EdgeS003G017082P08AtanDown ^ 2) = N3.frac (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P08AtanDown ^ 2)) = N3.frac (-19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P08AtanH0 = N3.frac (8737597366562046610511136537094172125932680810573886631975430604195264470429915720667306544259567073772294573445889404077) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1970edb4e9da2e04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P08AtanH1 = N3.frac (9636592535675315157006982507193655547086448272441619639014199572000523695796309995809768329018523) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_33f45739762a5767
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-19875028406986359721 : Int) * (9636592535675315157006982507193655547086448272441619639014199572000523695796309995809768329018523 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-191527550393099603863395513675671481802170044530821108782941130266789617305704519921140423711818732983249684550112083 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P08AtanDown ^ 2)) * q11EdgeS003G017082P08AtanH1) = N3.frac (-191527550393099603863395513675671481802170044530821108782941130266789617305704519921140423711818732983249684550112083) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-191527550393099603863395513675671481802170044530821108782941130266789617305704519921140423711818732983249684550112083 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737597366562046610511136537094172125932680810573886631975430604195264470429915720667306544259567073772294573445889404077 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082P08AtanDown ^ 2)) * q11EdgeS003G017082P08AtanH1)) = N3.frac (8737597366562046610511136537094172125932680810573886631975430604195264470429915720667306544259567073772294573445889404077) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737597366562046610511136537094172125932680810573886631975430604195264470429915720667306544259567073772294573445889404077 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737597366562046610511136537094172125932680810573886631975430604195264470429915720667306544259567073772294573445889404077 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082P08AtanDown ^ 2)) * q11EdgeS003G017082P08AtanH1)) = q11EdgeS003G017082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P08AtanDown ^ 2) 0 5 q11EdgeS003G017082P08AtanH1 q11EdgeS003G017082P08AtanH0 q11EdgeS003G017082P08AtanH1_exact hBridge33
theorem q11EdgeS003G017082P08AtanP0_exact : (q11EdgeS003G017082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G017082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G017082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5004882156a5cb36 : q11EdgeS003G017082P08AtanP1 = N3.frac (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G017082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P08AtanP1_exact : (q11EdgeS003G017082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G017082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G017082P08AtanP1 = N3.frac (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5004882156a5cb36
  have hBridge2 : q11EdgeS003G017082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082P08AtanDown = N3.frac (4458141811) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4458141811 : Int) * (4458141811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (19875028406986359721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanDown) = N3.frac (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P08AtanDown ^ 2) = (q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanDown) := pow_two q11EdgeS003G017082P08AtanDown
  have hBridge10 : (q11EdgeS003G017082P08AtanDown ^ 2) = N3.frac (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (19875028406986359721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (19875028406986359721 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P08AtanP0 * (q11EdgeS003G017082P08AtanDown ^ 2)) = N3.frac (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19875028406986359721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (19875028406986359721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P08AtanP0 * (q11EdgeS003G017082P08AtanDown ^ 2)) = q11EdgeS003G017082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P08AtanDown ^ 2) 0 q11EdgeS003G017082P08AtanP0 q11EdgeS003G017082P08AtanP1 q11EdgeS003G017082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a1da8a51a8181cba : q11EdgeS003G017082P08AtanP2 = N3.frac (395016754178514755783791374951211197841) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G017082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P08AtanP2_exact : (q11EdgeS003G017082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G017082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G017082P08AtanP2 = N3.frac (395016754178514755783791374951211197841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a1da8a51a8181cba
  have hBridge2 : q11EdgeS003G017082P08AtanP1 = N3.frac (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5004882156a5cb36
  have hBridge3 : q11EdgeS003G017082P08AtanDown = N3.frac (4458141811) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4458141811 : Int) * (4458141811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (19875028406986359721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanDown) = N3.frac (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P08AtanDown ^ 2) = (q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanDown) := pow_two q11EdgeS003G017082P08AtanDown
  have hBridge10 : (q11EdgeS003G017082P08AtanDown ^ 2) = N3.frac (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19875028406986359721 : Int) * (19875028406986359721 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (395016754178514755783791374951211197841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P08AtanP1 * (q11EdgeS003G017082P08AtanDown ^ 2)) = N3.frac (395016754178514755783791374951211197841) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (395016754178514755783791374951211197841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (395016754178514755783791374951211197841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P08AtanP1 * (q11EdgeS003G017082P08AtanDown ^ 2)) = q11EdgeS003G017082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P08AtanDown ^ 2) 1 q11EdgeS003G017082P08AtanP1 q11EdgeS003G017082P08AtanP2 q11EdgeS003G017082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c56b75caf1e4186d : q11EdgeS003G017082P08AtanP3 = N3.frac (7850969210533528581534851770242403018114243937160524562361) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G017082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P08AtanP3_exact : (q11EdgeS003G017082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G017082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G017082P08AtanP3 = N3.frac (7850969210533528581534851770242403018114243937160524562361) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c56b75caf1e4186d
  have hBridge2 : q11EdgeS003G017082P08AtanP2 = N3.frac (395016754178514755783791374951211197841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a1da8a51a8181cba
  have hBridge3 : q11EdgeS003G017082P08AtanDown = N3.frac (4458141811) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4458141811 : Int) * (4458141811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (19875028406986359721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanDown) = N3.frac (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P08AtanDown ^ 2) = (q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanDown) := pow_two q11EdgeS003G017082P08AtanDown
  have hBridge10 : (q11EdgeS003G017082P08AtanDown ^ 2) = N3.frac (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (395016754178514755783791374951211197841 : Int) * (19875028406986359721 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (7850969210533528581534851770242403018114243937160524562361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P08AtanP2 * (q11EdgeS003G017082P08AtanDown ^ 2)) = N3.frac (7850969210533528581534851770242403018114243937160524562361) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7850969210533528581534851770242403018114243937160524562361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (7850969210533528581534851770242403018114243937160524562361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P08AtanP2 * (q11EdgeS003G017082P08AtanDown ^ 2)) = q11EdgeS003G017082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P08AtanDown ^ 2) 2 q11EdgeS003G017082P08AtanP2 q11EdgeS003G017082P08AtanP3 q11EdgeS003G017082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a56896e2bcaf3dfb : q11EdgeS003G017082P08AtanP4 = N3.frac (156038236081729154773499507525395387634593383547595428254769189966110043061281) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G017082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P08AtanP4_exact : (q11EdgeS003G017082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G017082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G017082P08AtanP4 = N3.frac (156038236081729154773499507525395387634593383547595428254769189966110043061281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a56896e2bcaf3dfb
  have hBridge2 : q11EdgeS003G017082P08AtanP3 = N3.frac (7850969210533528581534851770242403018114243937160524562361) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c56b75caf1e4186d
  have hBridge3 : q11EdgeS003G017082P08AtanDown = N3.frac (4458141811) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4458141811 : Int) * (4458141811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (19875028406986359721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanDown) = N3.frac (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P08AtanDown ^ 2) = (q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanDown) := pow_two q11EdgeS003G017082P08AtanDown
  have hBridge10 : (q11EdgeS003G017082P08AtanDown ^ 2) = N3.frac (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7850969210533528581534851770242403018114243937160524562361 : Int) * (19875028406986359721 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (156038236081729154773499507525395387634593383547595428254769189966110043061281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P08AtanP3 * (q11EdgeS003G017082P08AtanDown ^ 2)) = N3.frac (156038236081729154773499507525395387634593383547595428254769189966110043061281) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (156038236081729154773499507525395387634593383547595428254769189966110043061281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (156038236081729154773499507525395387634593383547595428254769189966110043061281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P08AtanP3 * (q11EdgeS003G017082P08AtanDown ^ 2)) = q11EdgeS003G017082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P08AtanDown ^ 2) 3 q11EdgeS003G017082P08AtanP3 q11EdgeS003G017082P08AtanP4 q11EdgeS003G017082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d46135e84ddc3159 : q11EdgeS003G017082P08AtanP5 = N3.frac (3101264374700410919728579710394198888055311041230056569303724872384296938299211375277309113062601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G017082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P08AtanP5_exact : (q11EdgeS003G017082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G017082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G017082P08AtanP5 = N3.frac (3101264374700410919728579710394198888055311041230056569303724872384296938299211375277309113062601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d46135e84ddc3159
  have hBridge2 : q11EdgeS003G017082P08AtanP4 = N3.frac (156038236081729154773499507525395387634593383547595428254769189966110043061281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a56896e2bcaf3dfb
  have hBridge3 : q11EdgeS003G017082P08AtanDown = N3.frac (4458141811) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4458141811 : Int) * (4458141811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (19875028406986359721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanDown) = N3.frac (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P08AtanDown ^ 2) = (q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanDown) := pow_two q11EdgeS003G017082P08AtanDown
  have hBridge10 : (q11EdgeS003G017082P08AtanDown ^ 2) = N3.frac (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (156038236081729154773499507525395387634593383547595428254769189966110043061281 : Int) * (19875028406986359721 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (3101264374700410919728579710394198888055311041230056569303724872384296938299211375277309113062601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P08AtanP4 * (q11EdgeS003G017082P08AtanDown ^ 2)) = N3.frac (3101264374700410919728579710394198888055311041230056569303724872384296938299211375277309113062601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3101264374700410919728579710394198888055311041230056569303724872384296938299211375277309113062601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (3101264374700410919728579710394198888055311041230056569303724872384296938299211375277309113062601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P08AtanP4 * (q11EdgeS003G017082P08AtanDown ^ 2)) = q11EdgeS003G017082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P08AtanDown ^ 2) 4 q11EdgeS003G017082P08AtanP4 q11EdgeS003G017082P08AtanP5 q11EdgeS003G017082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7362e76b3fdb724b : q11EdgeS003G017082P08AtanP6 = N3.frac (61637717544745457032854844327488791636583603858853558327094337574759265826421391143876809096000413445635190577894321) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G017082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P08AtanP6_exact : (q11EdgeS003G017082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G017082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G017082P08AtanP6 = N3.frac (61637717544745457032854844327488791636583603858853558327094337574759265826421391143876809096000413445635190577894321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7362e76b3fdb724b
  have hBridge2 : q11EdgeS003G017082P08AtanP5 = N3.frac (3101264374700410919728579710394198888055311041230056569303724872384296938299211375277309113062601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d46135e84ddc3159
  have hBridge3 : q11EdgeS003G017082P08AtanDown = N3.frac (4458141811) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4458141811 : Int) * (4458141811 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (19875028406986359721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanDown) = N3.frac (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P08AtanDown ^ 2) = (q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanDown) := pow_two q11EdgeS003G017082P08AtanDown
  have hBridge10 : (q11EdgeS003G017082P08AtanDown ^ 2) = N3.frac (19875028406986359721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3101264374700410919728579710394198888055311041230056569303724872384296938299211375277309113062601 : Int) * (19875028406986359721 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (61637717544745457032854844327488791636583603858853558327094337574759265826421391143876809096000413445635190577894321 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P08AtanP5 * (q11EdgeS003G017082P08AtanDown ^ 2)) = N3.frac (61637717544745457032854844327488791636583603858853558327094337574759265826421391143876809096000413445635190577894321) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61637717544745457032854844327488791636583603858853558327094337574759265826421391143876809096000413445635190577894321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (61637717544745457032854844327488791636583603858853558327094337574759265826421391143876809096000413445635190577894321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P08AtanP5 * (q11EdgeS003G017082P08AtanDown ^ 2)) = q11EdgeS003G017082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P08AtanDown ^ 2) 5 q11EdgeS003G017082P08AtanP5 q11EdgeS003G017082P08AtanP6 q11EdgeS003G017082P08AtanP5_exact hBridge19
def q11EdgeS003G017082P08AtanSeries : QI := ⟨((153048444992941484239034727994418233387357843301984047940314125130081073760922428364914603483085739152943292312671435758077442289788641922021019044754711269 : Rat) / (45045 * 2 ^ 507)), ((153048445010106909464740768724709784633941006615053041082431167399502296769889761685036473774714314653401354837340688448096745211853377879444698111229336859 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G017082P08AtanShifted : QI := ⟨((455539128913969178434994046723304608317410100770361516341454683287583881801940824856092478276851387610875996989124492028139459867035999276737303951640247625477236482595797 : Rat) / (4295825958251953125 * 2 ^ 507)), ((455539128915606200955388678108445796857246761209455143252416434687216120713587638954178816233045789182491749138680390980269576876944234585142978699553477941420221920224299 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G017082P08AtanPositive : QI := ⟨((2371776908494122428191702218847779600717146892834969485395994493861687340490599574499020151992038116028284230597385660583479106650855093467481993465804791607345027070516181 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2371776908495759450721096476693655756940988932295889235586472763874845571433635235012871281626641243510832410805341239269426465523954609500900497273844328535231810330731563 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G017082P08AtanValue : QI := ⟨((724417924665 : Rat) / 549755813888), ((362208962333 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_609872a92f127fbf : q11EdgeS003G017082P08AtanSeries.lo = N3.frac (153048444992941484239034727994418233387357843301984047940314125130081073760922428364914603483085739152943292312671435758077442289788641922021019044754711269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G017082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_10b097d336bba700 : q11EdgeS003G017082P08AtanSeries.hi = N3.frac (153048445010106909464740768724709784633941006615053041082431167399502296769889761685036473774714314653401354837340688448096745211853377879444698111229336859) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G017082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P08AtanSeries_exact : atser q11EdgeS003G017082P08AtanRatio = q11EdgeS003G017082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G017082P08AtanRatio q11EdgeS003G017082P08AtanDown q11EdgeS003G017082P08AtanUp q11EdgeS003G017082P08AtanH0 q11EdgeS003G017082P08AtanP6 q11EdgeS003G017082P08AtanSeries
    q11EdgeS003G017082P08AtanDown_exact q11EdgeS003G017082P08AtanUp_exact q11EdgeS003G017082P08AtanH0_exact q11EdgeS003G017082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P08AtanDown = N3.frac (4458141811) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G017082P08AtanUp = N3.frac (8916283623) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G017082P08AtanH0 = N3.frac (8737597366562046610511136537094172125932680810573886631975430604195264470429915720667306544259567073772294573445889404077) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1970edb4e9da2e04
  have hBridge7 : q11EdgeS003G017082P08AtanP6 = N3.frac (61637717544745457032854844327488791636583603858853558327094337574759265826421391143876809096000413445635190577894321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7362e76b3fdb724b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (4458141811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4458141811 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G017082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4458141811 : Int) * (8737597366562046610511136537094172125932680810573886631975430604195264470429915720667306544259567073772294573445889404077 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (38953448147553753320050529877149281199051241692936814898783636701291900543826380419513116125717498008343187931287529898397547563447 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanH0) = N3.frac (38953448147553753320050529877149281199051241692936814898783636701291900543826380419513116125717498008343187931287529898397547563447) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4458141811 : Int) * (61637717544745457032854844327488791636583603858853558327094337574759265826421391143876809096000413445635190577894321 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (274789685720837985350474182190273958628920481560215990904146480483382621240432672363302319264144556055272818568263924789555331 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanP6) = N3.frac (274789685720837985350474182190273958628920481560215990904146480483382621240432672363302319264144556055272818568263924789555331) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274789685720837985350474182190273958628920481560215990904146480483382621240432672363302319264144556055272818568263924789555331 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (274789685720837985350474182190273958628920481560215990904146480483382621240432672363302319264144556055272818568263924789555331 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanP6) / (13 : Rat)) = N3.frac (274789685720837985350474182190273958628920481560215990904146480483382621240432672363302319264144556055272818568263924789555331) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((38953448147553753320050529877149281199051241692936814898783636701291900543826380419513116125717498008343187931287529898397547563447 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (274789685720837985350474182190273958628920481560215990904146480483382621240432672363302319264144556055272818568263924789555331 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (153048444992941484239034727994418233387357843301984047940314125130081073760922428364914603483085739152943292312671435758077442289788641922021019044754711269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanH0) - ((q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanP6) / (13 : Rat))) = N3.frac (153048444992941484239034727994418233387357843301984047940314125130081073760922428364914603483085739152943292312671435758077442289788641922021019044754711269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((38953448147553753320050529877149281199051241692936814898783636701291900543826380419513116125717498008343187931287529898397547563447 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (274789685720837985350474182190273958628920481560215990904146480483382621240432672363302319264144556055272818568263924789555331 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (153048444992941484239034729898710755432765081780770130518912658428500010973219245330649713232927304349141711790356508258599215752829274600090017836373155099 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanH0) + ((q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanP6) / (13 : Rat))) = N3.frac (153048444992941484239034729898710755432765081780770130518912658428500010973219245330649713232927304349141711790356508258599215752829274600090017836373155099) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8916283623 : Int) * 549755813888 - (4458141811 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G017082P08AtanUp - q11EdgeS003G017082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((153048444992941484239034729898710755432765081780770130518912658428500010973219245330649713232927304349141711790356508258599215752829274600090017836373155099 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (153048445010106909464740768724709784633941006615053041082431167399502296769889761685036473774714314653401354837340688448096745211853377879444698111229336859 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanH0) + ((q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G017082P08AtanUp - q11EdgeS003G017082P08AtanDown)) = N3.frac (153048445010106909464740768724709784633941006615053041082431167399502296769889761685036473774714314653401354837340688448096745211853377879444698111229336859) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G017082P08AtanSeries.lo = N3.frac (153048444992941484239034727994418233387357843301984047940314125130081073760922428364914603483085739152943292312671435758077442289788641922021019044754711269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_609872a92f127fbf
  have hBridge52 : q11EdgeS003G017082P08AtanSeries.hi = N3.frac (153048445010106909464740768724709784633941006615053041082431167399502296769889761685036473774714314653401354837340688448096745211853377879444698111229336859) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_10b097d336bba700
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (153048444992941484239034727994418233387357843301984047940314125130081073760922428364914603483085739152943292312671435758077442289788641922021019044754711269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (153048444992941484239034727994418233387357843301984047940314125130081073760922428364914603483085739152943292312671435758077442289788641922021019044754711269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanH0) - ((q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanP6) / (13 : Rat))) = q11EdgeS003G017082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (153048445010106909464740768724709784633941006615053041082431167399502296769889761685036473774714314653401354837340688448096745211853377879444698111229336859 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (153048445010106909464740768724709784633941006615053041082431167399502296769889761685036473774714314653401354837340688448096745211853377879444698111229336859 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanH0) + ((q11EdgeS003G017082P08AtanDown * q11EdgeS003G017082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G017082P08AtanUp - q11EdgeS003G017082P08AtanDown)) = q11EdgeS003G017082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_30a2e5a329c49718 : q11EdgeS003G017082P08AtanShifted.lo = N3.frac (455539128913969178434994046723304608317410100770361516341454683287583881801940824856092478276851387610875996989124492028139459867035999276737303951640247625477236482595797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G017082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e20e6e4782ac3212 : q11EdgeS003G017082P08AtanShifted.hi = N3.frac (455539128915606200955388678108445796857246761209455143252416434687216120713587638954178816233045789182491749138680390980269576876944234585142978699553477941420221920224299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G017082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P08AtanShifted_exact : atanS q11EdgeS003G017082P08AtanReduced = q11EdgeS003G017082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G017082P08AtanReduced q11EdgeS003G017082P08AtanRatio q11EdgeS003G017082P08AtanIndex q11EdgeS003G017082P08AtanSeries q11EdgeS003G017082P08AtanShifted
    q11EdgeS003G017082P08AtanIndex_exact q11EdgeS003G017082P08AtanRatio_exact q11EdgeS003G017082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G017082P08AtanSeries.lo = N3.frac (153048444992941484239034727994418233387357843301984047940314125130081073760922428364914603483085739152943292312671435758077442289788641922021019044754711269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_609872a92f127fbf
  have hBridge9 : q11EdgeS003G017082P08AtanSeries.hi = N3.frac (153048445010106909464740768724709784633941006615053041082431167399502296769889761685036473774714314653401354837340688448096745211853377879444698111229336859) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_10b097d336bba700
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (153048444992941484239034727994418233387357843301984047940314125130081073760922428364914603483085739152943292312671435758077442289788641922021019044754711269 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (455539128913969178434994046723304608317410100770361516341454683287583881801940824856092478276851387610875996989124492028139459867035999276737303951640247625477236482595797 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G017082P08AtanSeries.lo) = N3.frac (455539128913969178434994046723304608317410100770361516341454683287583881801940824856092478276851387610875996989124492028139459867035999276737303951640247625477236482595797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (153048445010106909464740768724709784633941006615053041082431167399502296769889761685036473774714314653401354837340688448096745211853377879444698111229336859 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (455539128915606200955388678108445796857246761209455143252416434687216120713587638954178816233045789182491749138680390980269576876944234585142978699553477941420221920224299 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G017082P08AtanSeries.hi) = N3.frac (455539128915606200955388678108445796857246761209455143252416434687216120713587638954178816233045789182491749138680390980269576876944234585142978699553477941420221920224299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G017082P08AtanShifted.lo = N3.frac (455539128913969178434994046723304608317410100770361516341454683287583881801940824856092478276851387610875996989124492028139459867035999276737303951640247625477236482595797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_30a2e5a329c49718
  have hBridge21 : q11EdgeS003G017082P08AtanShifted.hi = N3.frac (455539128915606200955388678108445796857246761209455143252416434687216120713587638954178816233045789182491749138680390980269576876944234585142978699553477941420221920224299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e20e6e4782ac3212
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (455539128913969178434994046723304608317410100770361516341454683287583881801940824856092478276851387610875996989124492028139459867035999276737303951640247625477236482595797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (455539128913969178434994046723304608317410100770361516341454683287583881801940824856092478276851387610875996989124492028139459867035999276737303951640247625477236482595797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G017082P08AtanSeries.lo) = q11EdgeS003G017082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (455539128915606200955388678108445796857246761209455143252416434687216120713587638954178816233045789182491749138680390980269576876944234585142978699553477941420221920224299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (455539128915606200955388678108445796857246761209455143252416434687216120713587638954178816233045789182491749138680390980269576876944234585142978699553477941420221920224299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G017082P08AtanSeries.hi) = q11EdgeS003G017082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G017082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_af08d6161bd0a1e5 : q11EdgeS003G017082P08AtanPositive.lo = N3.frac (2371776908494122428191702218847779600717146892834969485395994493861687340490599574499020151992038116028284230597385660583479106650855093467481993465804791607345027070516181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G017082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c04a6d2eb1b3bd01 : q11EdgeS003G017082P08AtanPositive.hi = N3.frac (2371776908495759450721096476693655756940988932295889235586472763874845571433635235012871281626641243510832410805341239269426465523954609500900497273844328535231810330731563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G017082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P08AtanPositive_exact : atanP q11EdgeS003G017082P08AtanMagnitude = q11EdgeS003G017082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G017082P08AtanMagnitude q11EdgeS003G017082P08AtanReduced q11EdgeS003G017082P08AtanShifted q11EdgeS003G017082P08AtanPositive
    q11EdgeS003G017082P08AtanReduced_exact q11EdgeS003G017082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P08AtanMagnitude = N3.frac (809610363816174264337) (209392481850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (209392481850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209392481849999999999 rfl
  have hInt7 : (1 : Int) * 209392481850000000000 < (809610363816174264337 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 600217881966174264336 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G017082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G017082P08AtanShifted.lo = N3.frac (455539128913969178434994046723304608317410100770361516341454683287583881801940824856092478276851387610875996989124492028139459867035999276737303951640247625477236482595797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_30a2e5a329c49718
  have hBridge24 : q11EdgeS003G017082P08AtanShifted.hi = N3.frac (455539128915606200955388678108445796857246761209455143252416434687216120713587638954178816233045789182491749138680390980269576876944234585142978699553477941420221920224299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e20e6e4782ac3212
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (455539128915606200955388678108445796857246761209455143252416434687216120713587638954178816233045789182491749138680390980269576876944234585142978699553477941420221920224299 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2371776908494122428191702218847779600717146892834969485395994493861687340490599574499020151992038116028284230597385660583479106650855093467481993465804791607345027070516181 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082P08AtanShifted.hi) = N3.frac (2371776908494122428191702218847779600717146892834969485395994493861687340490599574499020151992038116028284230597385660583479106650855093467481993465804791607345027070516181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (455539128913969178434994046723304608317410100770361516341454683287583881801940824856092478276851387610875996989124492028139459867035999276737303951640247625477236482595797 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2371776908495759450721096476693655756940988932295889235586472763874845571433635235012871281626641243510832410805341239269426465523954609500900497273844328535231810330731563 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082P08AtanShifted.lo) = N3.frac (2371776908495759450721096476693655756940988932295889235586472763874845571433635235012871281626641243510832410805341239269426465523954609500900497273844328535231810330731563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G017082P08AtanPositive.lo = N3.frac (2371776908494122428191702218847779600717146892834969485395994493861687340490599574499020151992038116028284230597385660583479106650855093467481993465804791607345027070516181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af08d6161bd0a1e5
  have hBridge46 : q11EdgeS003G017082P08AtanPositive.hi = N3.frac (2371776908495759450721096476693655756940988932295889235586472763874845571433635235012871281626641243510832410805341239269426465523954609500900497273844328535231810330731563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c04a6d2eb1b3bd01
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2371776908494122428191702218847779600717146892834969485395994493861687340490599574499020151992038116028284230597385660583479106650855093467481993465804791607345027070516181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2371776908494122428191702218847779600717146892834969485395994493861687340490599574499020151992038116028284230597385660583479106650855093467481993465804791607345027070516181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082P08AtanShifted.hi) = q11EdgeS003G017082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2371776908495759450721096476693655756940988932295889235586472763874845571433635235012871281626641243510832410805341239269426465523954609500900497273844328535231810330731563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2371776908495759450721096476693655756940988932295889235586472763874845571433635235012871281626641243510832410805341239269426465523954609500900497273844328535231810330731563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082P08AtanShifted.lo) = q11EdgeS003G017082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G017082P08AtanValue_exact : atanI q11EdgeS003G017082P08AtanArgument = q11EdgeS003G017082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G017082P08AtanArgument q11EdgeS003G017082P08AtanMagnitude q11EdgeS003G017082P08AtanPositive q11EdgeS003G017082P08AtanValue
    q11EdgeS003G017082P08AtanMagnitude_exact q11EdgeS003G017082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P08AtanArgument = N3.frac (809610363816174264337) (209392481850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (209392481850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209392481849999999999 rfl
  have hInt7 : (0 : Int) * 209392481850000000000 ≤ (809610363816174264337 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 809610363816174264337 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G017082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082P08AtanPositive.lo = N3.frac (2371776908494122428191702218847779600717146892834969485395994493861687340490599574499020151992038116028284230597385660583479106650855093467481993465804791607345027070516181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af08d6161bd0a1e5
  have hBridge10 : q11EdgeS003G017082P08AtanPositive.hi = N3.frac (2371776908495759450721096476693655756940988932295889235586472763874845571433635235012871281626641243510832410805341239269426465523954609500900497273844328535231810330731563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c04a6d2eb1b3bd01
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1448835849330 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2371776908494122428191702218847779600717146892834969485395994493861687340490599574499020151992038116028284230597385660583479106650855093467481993465804791607345027070516181 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1563791852480904546389950095877469656940992057424702641495437365226966973838159387668192397076762869569077863298081192127376082414342656863033711094314151962030907857043456 rfl
  have hInt13 : (2371776908494122428191702218847779600717146892834969485395994493861687340490599574499020151992038116028284230597385660583479106650855093467481993465804791607345027070516181 : Int) * 1099511627776 < ((1448835849330 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 236133439666088990411125708487754998962311665280495764782331917925991361843585794518293214603173077194370509340174952875189729610918665525725853423061848037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G017082P08AtanPositive.lo) = N3.frac (1448835849330) 1099511627776 := root129_rdn_cert (1448835849330 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1448835849332 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2371776908495759450721096476693655756940988932295889235586472763874845571433635235012871281626641243510832410805341239269426465523954609500900497273844328535231810330731563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1563791866334176260975626150094879229413188404759552953341723524903679260556198344560583579473817575601453996745856698334496162730871270290280029522997542237953751030693887 rfl
  have hInt17 : (2371776908495759450721096476693655756940988932295889235586472763874845571433635235012871281626641243510832410805341239269426465523954609500900497273844328535231810330731563 : Int) * 1099511627776 ≤ (1448835849332 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 236133425812817275825449654270345426490115317945645452936045758249279075125546837625902032206118371161994375892399446668069649294390052098479534994378457762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G017082P08AtanPositive.hi) = N3.frac (1448835849332) 1099511627776 := root129_rup_cert (1448835849332 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G017082P08AtanValue.lo = N3.frac (724417924665) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G017082P08AtanValue.hi = N3.frac (362208962333) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1448835849330 : Int) * 549755813888 = (724417924665 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G017082P08AtanPositive.lo) = q11EdgeS003G017082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1448835849332 : Int) * 274877906944 = (362208962333 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G017082P08AtanPositive.hi) = q11EdgeS003G017082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G017082P08 : EV := ⟨⟨((-634909514057 : Rat) / 1099511627776), ((-317454757017 : Rat) / 549755813888)⟩, ⟨((155460126079 : Rat) / 1099511627776), ((310920252197 : Rat) / 2199023255552)⟩, ⟨((724417924665 : Rat) / 549755813888), ((362208962333 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G017082P08AtU_exact : edge q11EdgeS003G017082P08U q11EdgeS003G017082Y = q11EdgeS003G017082P08 := by
  refine q11Edge082_exact q11EdgeS003G017082P08U q11EdgeS003G017082Y q11EdgeS003G017082P08LogArgument q11EdgeS003G017082P08AtanArgument q11EdgeS003G017082P08LogValue q11EdgeS003G017082P08AtanValue q11EdgeS003G017082P08
    q11EdgeS003G017082P08LogArgument_exact q11EdgeS003G017082P08AtanArgument_exact q11EdgeS003G017082P08LogValue_exact q11EdgeS003G017082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P08U = N3.frac (5667272546713219850359) (5081936475708313205000) := rfl
  have hBridge5 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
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
  have hInt17 : 0 < (5081936475708313205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5081936475708313204999 rfl
  have hInt18 : (0 : Int) * 5081936475708313205000 ≤ (5667272546713219850359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5667272546713219850359 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G017082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1016387295141662641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016387295141662640 rfl
  have hInt22 : (0 : Int) * 1016387295141662641 ≤ (293149474590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293149474590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G017082P08LogValue.lo = N3.frac (155460126079) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G017082P08LogValue.hi = N3.frac (310920252197) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (155460126079 : Int) * (1099511627776 : Int) = (155460126079 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P08LogValue.lo) = N3.frac (155460126079) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (310920252197 : Int) * (2199023255552 : Int) = (310920252197 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P08LogValue.hi) = N3.frac (310920252197) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G017082P08AtanValue.lo = N3.frac (724417924665) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G017082P08AtanValue.hi = N3.frac (362208962333) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((155460126079 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-944051501697 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P08LogValue.lo) - (1 : Rat)) = N3.frac (-944051501697) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5587648246660276134604785582080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5667272546713219850359 : Int) * (-944051501697 : Int) * (5587648246660276134604785582080000 : Int) = (-5350197158250796781333523574559223 : Int) * 5081936475708313205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P08LogValue.lo) - (1 : Rat))) = N3.frac (-5350197158250796781333523574559223) (5587648246660276134604785582080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4365350192703340730159988736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (293149474590000000 : Int) * (724417924665 : Int) * (4365350192703340730159988736 : Int) = (1659083859368148060643359375 : Int) * 1016387295141662641 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G017082Y * q11EdgeS003G017082P08AtanValue.lo) = N3.frac (1659083859368148060643359375) (4365350192703340730159988736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5587648246660276134604785582080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4365350192703340730159988736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5587648246660276134604785582080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5350197158250796781333523574559223 : Int) * 4365350192703340730159988736 + (1659083859368148060643359375 : Int) * 5587648246660276134604785582080000) * (5587648246660276134604785582080000 : Int) = (-3226569818259567263710023574559223 : Int) * 5587648246660276134604785582080000 * 4365350192703340730159988736 := rfl
  have hBridge57 : ((q11EdgeS003G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P08AtanValue.lo)) = N3.frac (-3226569818259567263710023574559223) (5587648246660276134604785582080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((310920252197 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1888103003355 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1888103003355) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2235059298664110453841914232832000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5667272546713219850359 : Int) * (-1888103003355 : Int) * (2235059298664110453841914232832000 : Int) = (-2140078863256113986669046314990889 : Int) * 5081936475708313205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P08LogValue.hi) - (1 : Rat))) = N3.frac (-2140078863256113986669046314990889) (2235059298664110453841914232832000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2182675096351670365079994368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (293149474590000000 : Int) * (362208962333 : Int) * (2182675096351670365079994368 : Int) = (829541929685219145456796875 : Int) * 1016387295141662641 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G017082Y * q11EdgeS003G017082P08AtanValue.hi) = N3.frac (829541929685219145456796875) (2182675096351670365079994368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2235059298664110453841914232832000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2182675096351670365079994368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2235059298664110453841914232832000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2140078863256113986669046314990889 : Int) * 2182675096351670365079994368 + (829541929685219145456796875 : Int) * 2235059298664110453841914232832000) * (2235059298664110453841914232832000 : Int) = (-1290627927258449581721286314990889 : Int) * 2235059298664110453841914232832000 * 2182675096351670365079994368 := rfl
  have hBridge77 : ((q11EdgeS003G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P08AtanValue.hi)) = N3.frac (-1290627927258449581721286314990889) (2235059298664110453841914232832000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5587648246660276134604785582080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-634909514057 : Int) * 5587648246660276134604785582080000 ≤ (-3226569818259567263710023574559223 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1034704380188462354147304854781952 rfl
  have hInt80 : (-3226569818259567263710023574559223 : Int) * 1099511627776 < ((-634909514057 : Int)+1) * 5587648246660276134604785582080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4552943866471813780457480727298047 rfl
  have hBridge81 : (rdn ((q11EdgeS003G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P08AtanValue.lo))) = N3.frac (-634909514057) 1099511627776 := root129_rdn_cert (-634909514057 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2235059298664110453841914232832000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-634909514034 : Int)-1) * 2235059298664110453841914232832000 < (-1290627927258449581721286314990889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1135472295935212137329926797787135 rfl
  have hInt84 : (-1290627927258449581721286314990889 : Int) * 1099511627776 ≤ (-634909514034 : Int) * 2235059298664110453841914232832000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1099587002728898316511987435044864 rfl
  have hBridge85 : (rup ((q11EdgeS003G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P08AtanValue.hi))) = N3.frac (-634909514034) 1099511627776 := root129_rup_cert (-634909514034 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G017082P08.g.lo = N3.frac (-634909514057) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-634909514057 : Int) * 1099511627776 = (-634909514057 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P08AtanValue.lo))) = q11EdgeS003G017082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G017082P08.g.hi = N3.frac (-317454757017) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-634909514034 : Int) * 549755813888 = (-317454757017 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G017082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P08AtanValue.hi))) = q11EdgeS003G017082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G017082P08.l.lo = N3.frac (155460126079) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (155460126079 : Int) * 1099511627776 = (155460126079 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P08LogValue.lo) = q11EdgeS003G017082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G017082P08.l.hi = N3.frac (310920252197) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (310920252197 : Int) * 2199023255552 = (310920252197 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P08LogValue.hi) = q11EdgeS003G017082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G017082P08.a.lo = N3.frac (724417924665) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (724417924665 : Int) * 549755813888 = (724417924665 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G017082P08AtanValue.lo = q11EdgeS003G017082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G017082P08.a.hi = N3.frac (362208962333) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (362208962333 : Int) * 274877906944 = (362208962333 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G017082P08AtanValue.hi = q11EdgeS003G017082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G017082P08_exact : edge (q11EdgeS003G017082X - pinnedEdge 8) q11EdgeS003G017082Y = q11EdgeS003G017082P08 := by
  rw [q11EdgeS003G017082P08U_exact]
  exact q11EdgeS003G017082P08AtU_exact

end Li2Lean.P0.Q11Data
end
