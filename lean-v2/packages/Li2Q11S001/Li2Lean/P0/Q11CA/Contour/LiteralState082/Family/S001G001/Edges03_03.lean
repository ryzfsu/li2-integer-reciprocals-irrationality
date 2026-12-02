/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G001.Coordinates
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
def q11EdgeS001G001082P03U : Rat := ((89030703559773201471 : Rat) / 50050692002356551250)
def q11EdgeS001G001082P03LogArgument : Rat := ((7939757872826112128899815311092756563841 : Rat) / 2505071769914758041597483333793876562500)
def q11EdgeS001G001082P03AtanArgument : Rat := ((89030703559773201471 : Rat) / 3645777897500000000)
theorem q11EdgeS001G001082P03U_exact : q11EdgeS001G001082X - pinnedEdge 3 = q11EdgeS001G001082P03U := by
  have hBridge1 : q11EdgeS001G001082X = N3.frac (481249544244984184009) (200202768009426205000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50050692002356551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481249544244984184009 : Int) * 32 - (20 : Int) * 200202768009426205000) * (50050692002356551250 : Int) = (89030703559773201471 : Int) * 200202768009426205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G001082X - pinnedEdge 3) = N3.frac (89030703559773201471) (50050692002356551250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G001082P03U = N3.frac (89030703559773201471) (50050692002356551250) := rfl
  have hInt9 : (50050692002356551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50050692002356551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (89030703559773201471 : Int) * 50050692002356551250 = (89030703559773201471 : Int) * 50050692002356551250 := rfl
  have hBridge12 : (q11EdgeS001G001082X - pinnedEdge 3) = q11EdgeS001G001082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G001082P03LogArgument_exact : q11EdgeS001G001082P03U ^ 2 + q11EdgeS001G001082Y ^ 2 = q11EdgeS001G001082P03LogArgument := by
  have hBridge1 : q11EdgeS001G001082P03U = N3.frac (89030703559773201471) (50050692002356551250) := rfl
  have hInt2 : (50050692002356551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50050692002356551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2505071769914758041597483333793876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89030703559773201471 : Int) * (89030703559773201471 : Int) * (2505071769914758041597483333793876562500 : Int) = (7926466176348212608393565311092756563841 : Int) * 50050692002356551250 * 50050692002356551250 := rfl
  have hBridge6 : (q11EdgeS001G001082P03U * q11EdgeS001G001082P03U) = N3.frac (7926466176348212608393565311092756563841) (2505071769914758041597483333793876562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P03U ^ 2) = (q11EdgeS001G001082P03U * q11EdgeS001G001082P03U) := pow_two q11EdgeS001G001082P03U
  have hBridge8 : (q11EdgeS001G001082P03U ^ 2) = N3.frac (7926466176348212608393565311092756563841) (2505071769914758041597483333793876562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
  have hInt10 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1603245932745445146622389333628081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2916622318000000 : Int) * (2916622318000000 : Int) * (1603245932745445146622389333628081 : Int) = (8506685745855693124000000000000 : Int) * 40040553601885241 * 40040553601885241 := rfl
  have hBridge14 : (q11EdgeS001G001082Y * q11EdgeS001G001082Y) = N3.frac (8506685745855693124000000000000) (1603245932745445146622389333628081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G001082Y ^ 2) = (q11EdgeS001G001082Y * q11EdgeS001G001082Y) := pow_two q11EdgeS001G001082Y
  have hBridge16 : (q11EdgeS001G001082Y ^ 2) = N3.frac (8506685745855693124000000000000) (1603245932745445146622389333628081) := hBridge15.trans hBridge14
  have hInt17 : (2505071769914758041597483333793876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1603245932745445146622389333628081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2505071769914758041597483333793876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7926466176348212608393565311092756563841 : Int) * 1603245932745445146622389333628081 + (8506685745855693124000000000000 : Int) * 2505071769914758041597483333793876562500) * (2505071769914758041597483333793876562500 : Int) = (7939757872826112128899815311092756563841 : Int) * 2505071769914758041597483333793876562500 * 1603245932745445146622389333628081 := rfl
  have hBridge21 : ((q11EdgeS001G001082P03U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = N3.frac (7939757872826112128899815311092756563841) (2505071769914758041597483333793876562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G001082P03LogArgument = N3.frac (7939757872826112128899815311092756563841) (2505071769914758041597483333793876562500) := rfl
  have hInt23 : (2505071769914758041597483333793876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2505071769914758041597483333793876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7939757872826112128899815311092756563841 : Int) * 2505071769914758041597483333793876562500 = (7939757872826112128899815311092756563841 : Int) * 2505071769914758041597483333793876562500 := rfl
  have hBridge26 : ((q11EdgeS001G001082P03U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = q11EdgeS001G001082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G001082P03AtanArgument_exact : q11EdgeS001G001082P03U / q11EdgeS001G001082Y = q11EdgeS001G001082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G001082P03U = N3.frac (89030703559773201471) (50050692002356551250) := rfl
  have hBridge2 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
  have hInt3 : (50050692002356551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3645777897500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2916622318000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89030703559773201471 : Int) * 40040553601885241 * (3645777897500000000 : Int) = (89030703559773201471 : Int) * 50050692002356551250 * (2916622318000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G001082P03U / q11EdgeS001G001082Y) = N3.frac (89030703559773201471) (3645777897500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G001082P03AtanArgument = N3.frac (89030703559773201471) (3645777897500000000) := rfl
  have hInt10 : (3645777897500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3645777897500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89030703559773201471 : Int) * 3645777897500000000 = (89030703559773201471 : Int) * 3645777897500000000 := rfl
  have hBridge13 : (q11EdgeS001G001082P03U / q11EdgeS001G001082Y) = q11EdgeS001G001082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G001082P03LogK : Int := 2
def q11EdgeS001G001082P03LogDown : Rat := ((435609081531 : Rat) / 549755813888)
def q11EdgeS001G001082P03LogUp : Rat := ((871218163063 : Rat) / 1099511627776)
def q11EdgeS001G001082P03LogY : Rat := ((-114146732357 : Rat) / 985364895419)
theorem q11EdgeS001G001082P03LogK_exact : logRed q11EdgeS001G001082P03LogArgument = q11EdgeS001G001082P03LogK := by
  have hBridge1 : q11EdgeS001G001082P03LogArgument = N3.frac (7939757872826112128899815311092756563841) (2505071769914758041597483333793876562500) := rfl
  have hInt2 : (2505071769914758041597483333793876562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (102270538373558113422016153303536462761 : Int) * 7939757872826112128899815311092756563841 + (-324143731912820081152238238258603624490 : Int) * 2505071769914758041597483333793876562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G001082P03LogArgument.num = (7939757872826112128899815311092756563841 : Int) ∧ q11EdgeS001G001082P03LogArgument.den = (2505071769914758041597483333793876562500 : Nat) := N3.canonical hInt2 (102270538373558113422016153303536462761) (-324143731912820081152238238258603624490) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 7939757872826112128899815311092756563841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7939757872826112128899815311092756563841 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7939757872826112128899815311092756563841 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2505071769914758041597483333793876562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2505071769914758041597483333793876562500 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2505071769914758041597483333793876562500 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (2505071769914758041597483333793876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10020287079659032166389933335175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7939757872826112128899815311092756563841 : Int) * 1 * (10020287079659032166389933335175506250000 : Int) = (7939757872826112128899815311092756563841 : Int) * 2505071769914758041597483333793876562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G001082P03LogArgument / pow2z (2 : Int)) = N3.frac (7939757872826112128899815311092756563841) (10020287079659032166389933335175506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10020287079659032166389933335175506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10020287079659032166389933335175506249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7939757872826112128899815311092756563841 : Int) * 3 ≤ (4 : Int) * 10020287079659032166389933335175506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16261874700157792278860287407423755308477 rfl
  have hBridge42 : (q11EdgeS001G001082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (10020287079659032166389933335175506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10020287079659032166389933335175506249999 rfl
  have hInt45 : (2 : Int) * 10020287079659032166389933335175506250000 ≤ (7939757872826112128899815311092756563841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3778699459160272053919579262927257191523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G001082P03LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G001082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G001082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7939757872826112128899815311092756563841 : Int) - (Nat.log2 2505071769914758041597483333793876562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G001082P03LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G001082P03LogDown_exact : rdn (q11EdgeS001G001082P03LogArgument / pow2z q11EdgeS001G001082P03LogK) = q11EdgeS001G001082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G001082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G001082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G001082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P03LogArgument = N3.frac (7939757872826112128899815311092756563841) (2505071769914758041597483333793876562500) := rfl
  have hInt10 : (2505071769914758041597483333793876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10020287079659032166389933335175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7939757872826112128899815311092756563841 : Int) * 1 * (10020287079659032166389933335175506250000 : Int) = (7939757872826112128899815311092756563841 : Int) * 2505071769914758041597483333793876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P03LogArgument / pow2z q11EdgeS001G001082P03LogK) = N3.frac (7939757872826112128899815311092756563841) (10020287079659032166389933335175506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10020287079659032166389933335175506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (871218163062 : Int) * 10020287079659032166389933335175506250000 ≤ (7939757872826112128899815311092756563841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3915274945124608445120894330826235347616 rfl
  have hInt18 : (7939757872826112128899815311092756563841 : Int) * 1099511627776 < ((871218163062 : Int)+1) * 10020287079659032166389933335175506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6105012134534423721269039004349270902383 rfl
  have hBridge19 : (rdn (q11EdgeS001G001082P03LogArgument / pow2z q11EdgeS001G001082P03LogK)) = N3.frac (871218163062) 1099511627776 := root129_rdn_cert (871218163062 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G001082P03LogDown = N3.frac (435609081531) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871218163062 : Int) * 549755813888 = (435609081531 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G001082P03LogArgument / pow2z q11EdgeS001G001082P03LogK)) = q11EdgeS001G001082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G001082P03LogUp_exact : rup (q11EdgeS001G001082P03LogArgument / pow2z q11EdgeS001G001082P03LogK) = q11EdgeS001G001082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G001082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G001082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G001082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P03LogArgument = N3.frac (7939757872826112128899815311092756563841) (2505071769914758041597483333793876562500) := rfl
  have hInt10 : (2505071769914758041597483333793876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10020287079659032166389933335175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7939757872826112128899815311092756563841 : Int) * 1 * (10020287079659032166389933335175506250000 : Int) = (7939757872826112128899815311092756563841 : Int) * 2505071769914758041597483333793876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P03LogArgument / pow2z q11EdgeS001G001082P03LogK) = N3.frac (7939757872826112128899815311092756563841) (10020287079659032166389933335175506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10020287079659032166389933335175506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((871218163063 : Int)-1) * 10020287079659032166389933335175506250000 < (7939757872826112128899815311092756563841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3915274945124608445120894330826235347615 rfl
  have hInt18 : (7939757872826112128899815311092756563841 : Int) * 1099511627776 ≤ (871218163063 : Int) * 10020287079659032166389933335175506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6105012134534423721269039004349270902384 rfl
  have hBridge19 : (rup (q11EdgeS001G001082P03LogArgument / pow2z q11EdgeS001G001082P03LogK)) = N3.frac (871218163063) 1099511627776 := root129_rup_cert (871218163063 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G001082P03LogUp = N3.frac (871218163063) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871218163063 : Int) * 1099511627776 = (871218163063 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G001082P03LogArgument / pow2z q11EdgeS001G001082P03LogK)) = q11EdgeS001G001082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G001082P03LogY_exact : logCoordinate q11EdgeS001G001082P03LogDown = q11EdgeS001G001082P03LogY := by
  have hBridge1 : q11EdgeS001G001082P03LogDown = N3.frac (435609081531) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((435609081531 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-114146732357 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G001082P03LogDown - (1 : Rat)) = N3.frac (-114146732357) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((435609081531 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (985364895419 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G001082P03LogDown + (1 : Rat)) = N3.frac (985364895419) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-114146732357 : Int) * 549755813888 * (985364895419 : Int) = (-114146732357 : Int) * 549755813888 * (985364895419 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G001082P03LogDown - (1 : Rat)) / (q11EdgeS001G001082P03LogDown + (1 : Rat))) = N3.frac (-114146732357) (985364895419) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G001082P03LogDown = ((q11EdgeS001G001082P03LogDown - (1 : Rat)) / (q11EdgeS001G001082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G001082P03LogDown = N3.frac (-114146732357) (985364895419) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G001082P03LogY = N3.frac (-114146732357) (985364895419) := rfl
  have hInt23 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-114146732357 : Int) * 985364895419 = (-114146732357 : Int) * 985364895419 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G001082P03LogDown = q11EdgeS001G001082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G001082P03LogH0 : Rat := ((429071931883416258232269888588262652063465074014688106681573789764078822561224846793409157665354975497675955030399192626324 : Rat) / 427145720356950284418052880559283178310232880766571736462788722341398419823633867497409459212473657251700462352214313781495)
def q11EdgeS001G001082P03LogH1 : Rat := ((147834913038580702266873264008304194867477293550277745815061110866570018714898477595465333134259621 : Rat) / 439928286719632834846384148001678969764986967000205988355276696114367242044427540567175019907681295)
def q11EdgeS001G001082P03LogH2 : Rat := ((91496446383797096122146245944093560622278162564621657934496727761784758944 : Rat) / 453093378283972189720296910202512885684444983746288651960713569241043173095)
def q11EdgeS001G001082P03LogH3 : Rat := ((94315302465904342125465425863145433730838103213695 : Rat) / 653313419252496126445098785366790102839627611111653)
def q11EdgeS001G001082P03LogH4 : Rat := ((10797649036935090196020212 : Rat) / 96123453735285583911370539)
def q11EdgeS001G001082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082P03LogP1 : Rat := ((13029476507780590775449 : Rat) / 970943977124096807185561)
def q11EdgeS001G001082P03LogP2 : Rat := ((169767258066806299390196637712002071141151601 : Rat) / 942732206713558624018901566185844304241886884721)
def q11EdgeS001G001082P03LogP3 : Rat := ((2211978500771777670044394347066792867129181680001303299559457843849 : Rat) / 915340158149438767111710929702046233705949462113714448405481958062713481)
def q11EdgeS001G001082P03LogP4 : Rat := ((28820921911521608533664592168584558263727265116461603021040561344021179493855116464863201 : Rat) / 888744013575015827972493228286220140939367610101426239101569083059327761705914223368030343247841)
def q11EdgeS001G001082P03LogP5 : Rat := ((375521524978749676796303250051121745162756863962107062456510990723243955968027137001671951090082680630294352249 : Rat) / 862920647185758150339500768806632683455015920740548962551088327962421050148755287873554463055502337882223156267099623801)
def q11EdgeS001G001082P03LogP6 : Rat := ((4892848887876561226432229454445721803568945522296171453650720217250689452202800269639639820771895797070924655649854194746172067134801 : Rat) / 837847605121039573421049317203463961170091677281282166135241177778403042894996670345811062221336120255055452578731288062519110141684576699137361)
theorem q11EdgeS001G001082P03LogH6_exact : hsum (q11EdgeS001G001082P03LogY ^ 2) 6 0 = q11EdgeS001G001082P03LogH6 := by
  have hBridge1 : q11EdgeS001G001082P03LogY = N3.frac (-114146732357) (985364895419) := rfl
  have hInt2 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114146732357 : Int) * (-114146732357 : Int) * (970943977124096807185561 : Int) = (13029476507780590775449 : Int) * 985364895419 * 985364895419 := rfl
  have hBridge6 : (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogY) = N3.frac (13029476507780590775449) (970943977124096807185561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P03LogY ^ 2) = (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogY) := pow_two q11EdgeS001G001082P03LogY
  have hBridge8 : (q11EdgeS001G001082P03LogY ^ 2) = N3.frac (13029476507780590775449) (970943977124096807185561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G001082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G001082P03LogH5_exact : hsum (q11EdgeS001G001082P03LogY ^ 2) 5 1 = q11EdgeS001G001082P03LogH5 := by
  have hBridge1 : q11EdgeS001G001082P03LogY = N3.frac (-114146732357) (985364895419) := rfl
  have hInt2 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114146732357 : Int) * (-114146732357 : Int) * (970943977124096807185561 : Int) = (13029476507780590775449 : Int) * 985364895419 * 985364895419 := rfl
  have hBridge6 : (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogY) = N3.frac (13029476507780590775449) (970943977124096807185561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P03LogY ^ 2) = (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogY) := pow_two q11EdgeS001G001082P03LogY
  have hBridge8 : (q11EdgeS001G001082P03LogY ^ 2) = N3.frac (13029476507780590775449) (970943977124096807185561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13029476507780590775449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 970943977124096807185561 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G001082P03LogY ^ 2) * q11EdgeS001G001082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082P03LogY ^ 2) * q11EdgeS001G001082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082P03LogY ^ 2) * q11EdgeS001G001082P03LogH6)) = q11EdgeS001G001082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P03LogY ^ 2) 5 0 q11EdgeS001G001082P03LogH6 q11EdgeS001G001082P03LogH5 q11EdgeS001G001082P03LogH6_exact hBridge32
theorem q11EdgeS001G001082P03LogH4_exact : hsum (q11EdgeS001G001082P03LogY ^ 2) 4 2 = q11EdgeS001G001082P03LogH4 := by
  have hBridge1 : q11EdgeS001G001082P03LogY = N3.frac (-114146732357) (985364895419) := rfl
  have hInt2 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114146732357 : Int) * (-114146732357 : Int) * (970943977124096807185561 : Int) = (13029476507780590775449 : Int) * 985364895419 * 985364895419 := rfl
  have hBridge6 : (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogY) = N3.frac (13029476507780590775449) (970943977124096807185561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P03LogY ^ 2) = (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogY) := pow_two q11EdgeS001G001082P03LogY
  have hBridge8 : (q11EdgeS001G001082P03LogY ^ 2) = N3.frac (13029476507780590775449) (970943977124096807185561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P03LogH4 = N3.frac (10797649036935090196020212) (96123453735285583911370539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10680383748365064879041171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13029476507780590775449 : Int) * (1 : Int) * (10680383748365064879041171 : Int) = (13029476507780590775449 : Int) * 970943977124096807185561 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G001082P03LogY ^ 2) * q11EdgeS001G001082P03LogH5) = N3.frac (13029476507780590775449) (10680383748365064879041171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10680383748365064879041171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96123453735285583911370539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10680383748365064879041171 + (13029476507780590775449 : Int) * 9) * (96123453735285583911370539 : Int) = (10797649036935090196020212 : Int) * 9 * 10680383748365064879041171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082P03LogY ^ 2) * q11EdgeS001G001082P03LogH5)) = N3.frac (10797649036935090196020212) (96123453735285583911370539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96123453735285583911370539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96123453735285583911370539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10797649036935090196020212 : Int) * 96123453735285583911370539 = (10797649036935090196020212 : Int) * 96123453735285583911370539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082P03LogY ^ 2) * q11EdgeS001G001082P03LogH5)) = q11EdgeS001G001082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P03LogY ^ 2) 4 1 q11EdgeS001G001082P03LogH5 q11EdgeS001G001082P03LogH4 q11EdgeS001G001082P03LogH5_exact hBridge32
theorem q11EdgeS001G001082P03LogH3_exact : hsum (q11EdgeS001G001082P03LogY ^ 2) 3 3 = q11EdgeS001G001082P03LogH3 := by
  have hBridge1 : q11EdgeS001G001082P03LogY = N3.frac (-114146732357) (985364895419) := rfl
  have hInt2 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114146732357 : Int) * (-114146732357 : Int) * (970943977124096807185561 : Int) = (13029476507780590775449 : Int) * 985364895419 * 985364895419 := rfl
  have hBridge6 : (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogY) = N3.frac (13029476507780590775449) (970943977124096807185561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P03LogY ^ 2) = (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogY) := pow_two q11EdgeS001G001082P03LogY
  have hBridge8 : (q11EdgeS001G001082P03LogY ^ 2) = N3.frac (13029476507780590775449) (970943977124096807185561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P03LogH3 = N3.frac (94315302465904342125465425863145433730838103213695) (653313419252496126445098785366790102839627611111653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P03LogH4 = N3.frac (10797649036935090196020212) (96123453735285583911370539) := rfl
  have hInt19 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96123453735285583911370539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93330488464642303777871255052398586119946801587379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13029476507780590775449 : Int) * (10797649036935090196020212 : Int) * (93330488464642303777871255052398586119946801587379 : Int) = (140687714466005478227738687249549658698757375188 : Int) * 970943977124096807185561 * 96123453735285583911370539 := rfl
  have hBridge23 : ((q11EdgeS001G001082P03LogY ^ 2) * q11EdgeS001G001082P03LogH4) = N3.frac (140687714466005478227738687249549658698757375188) (93330488464642303777871255052398586119946801587379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93330488464642303777871255052398586119946801587379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (653313419252496126445098785366790102839627611111653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 93330488464642303777871255052398586119946801587379 + (140687714466005478227738687249549658698757375188 : Int) * 7) * (653313419252496126445098785366790102839627611111653 : Int) = (94315302465904342125465425863145433730838103213695 : Int) * 7 * 93330488464642303777871255052398586119946801587379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082P03LogY ^ 2) * q11EdgeS001G001082P03LogH4)) = N3.frac (94315302465904342125465425863145433730838103213695) (653313419252496126445098785366790102839627611111653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (653313419252496126445098785366790102839627611111653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (653313419252496126445098785366790102839627611111653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (94315302465904342125465425863145433730838103213695 : Int) * 653313419252496126445098785366790102839627611111653 = (94315302465904342125465425863145433730838103213695 : Int) * 653313419252496126445098785366790102839627611111653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082P03LogY ^ 2) * q11EdgeS001G001082P03LogH4)) = q11EdgeS001G001082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P03LogY ^ 2) 3 2 q11EdgeS001G001082P03LogH4 q11EdgeS001G001082P03LogH3 q11EdgeS001G001082P03LogH4_exact hBridge32
theorem q11EdgeS001G001082P03LogH2_exact : hsum (q11EdgeS001G001082P03LogY ^ 2) 2 4 = q11EdgeS001G001082P03LogH2 := by
  have hBridge1 : q11EdgeS001G001082P03LogY = N3.frac (-114146732357) (985364895419) := rfl
  have hInt2 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114146732357 : Int) * (-114146732357 : Int) * (970943977124096807185561 : Int) = (13029476507780590775449 : Int) * 985364895419 * 985364895419 := rfl
  have hBridge6 : (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogY) = N3.frac (13029476507780590775449) (970943977124096807185561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P03LogY ^ 2) = (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogY) := pow_two q11EdgeS001G001082P03LogY
  have hBridge8 : (q11EdgeS001G001082P03LogY ^ 2) = N3.frac (13029476507780590775449) (970943977124096807185561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P03LogH2 = N3.frac (91496446383797096122146245944093560622278162564621657934496727761784758944) (453093378283972189720296910202512885684444983746288651960713569241043173095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P03LogH3 = N3.frac (94315302465904342125465425863145433730838103213695) (653313419252496126445098785366790102839627611111653) := rfl
  have hInt19 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (653313419252496126445098785366790102839627611111653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90618675656794437944059382040502577136888996749257730392142713848208634619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13029476507780590775449 : Int) * (94315302465904342125465425863145433730838103213695 : Int) * (90618675656794437944059382040502577136888996749257730392142713848208634619 : Int) = (175554145400531635617372780718196697077833163072785508470802782715224865 : Int) * 970943977124096807185561 * 653313419252496126445098785366790102839627611111653 := rfl
  have hBridge23 : ((q11EdgeS001G001082P03LogY ^ 2) * q11EdgeS001G001082P03LogH3) = N3.frac (175554145400531635617372780718196697077833163072785508470802782715224865) (90618675656794437944059382040502577136888996749257730392142713848208634619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90618675656794437944059382040502577136888996749257730392142713848208634619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (453093378283972189720296910202512885684444983746288651960713569241043173095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 90618675656794437944059382040502577136888996749257730392142713848208634619 + (175554145400531635617372780718196697077833163072785508470802782715224865 : Int) * 5) * (453093378283972189720296910202512885684444983746288651960713569241043173095 : Int) = (91496446383797096122146245944093560622278162564621657934496727761784758944 : Int) * 5 * 90618675656794437944059382040502577136888996749257730392142713848208634619 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082P03LogY ^ 2) * q11EdgeS001G001082P03LogH3)) = N3.frac (91496446383797096122146245944093560622278162564621657934496727761784758944) (453093378283972189720296910202512885684444983746288651960713569241043173095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (453093378283972189720296910202512885684444983746288651960713569241043173095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (453093378283972189720296910202512885684444983746288651960713569241043173095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91496446383797096122146245944093560622278162564621657934496727761784758944 : Int) * 453093378283972189720296910202512885684444983746288651960713569241043173095 = (91496446383797096122146245944093560622278162564621657934496727761784758944 : Int) * 453093378283972189720296910202512885684444983746288651960713569241043173095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082P03LogY ^ 2) * q11EdgeS001G001082P03LogH3)) = q11EdgeS001G001082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P03LogY ^ 2) 2 3 q11EdgeS001G001082P03LogH3 q11EdgeS001G001082P03LogH2 q11EdgeS001G001082P03LogH3_exact hBridge32
theorem q11EdgeS001G001082P03LogH1_exact : hsum (q11EdgeS001G001082P03LogY ^ 2) 1 5 = q11EdgeS001G001082P03LogH1 := by
  have hBridge1 : q11EdgeS001G001082P03LogY = N3.frac (-114146732357) (985364895419) := rfl
  have hInt2 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114146732357 : Int) * (-114146732357 : Int) * (970943977124096807185561 : Int) = (13029476507780590775449 : Int) * 985364895419 * 985364895419 := rfl
  have hBridge6 : (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogY) = N3.frac (13029476507780590775449) (970943977124096807185561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P03LogY ^ 2) = (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogY) := pow_two q11EdgeS001G001082P03LogY
  have hBridge8 : (q11EdgeS001G001082P03LogY ^ 2) = N3.frac (13029476507780590775449) (970943977124096807185561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P03LogH1 = N3.frac (147834913038580702266873264008304194867477293550277745815061110866570018714898477595465333134259621) (439928286719632834846384148001678969764986967000205988355276696114367242044427540567175019907681295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P03LogH2 = N3.frac (91496446383797096122146245944093560622278162564621657934496727761784758944) (453093378283972189720296910202512885684444983746288651960713569241043173095) := rfl
  have hInt19 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (453093378283972189720296910202512885684444983746288651960713569241043173095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (439928286719632834846384148001678969764986967000205988355276696114367242044427540567175019907681295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13029476507780590775449 : Int) * (91496446383797096122146245944093560622278162564621657934496727761784758944 : Int) * (439928286719632834846384148001678969764986967000205988355276696114367242044427540567175019907681295 : Int) = (1192150798703090651411881341077871612481637883542416363302212161780938033422630739740326498365856 : Int) * 970943977124096807185561 * 453093378283972189720296910202512885684444983746288651960713569241043173095 := rfl
  have hBridge23 : ((q11EdgeS001G001082P03LogY ^ 2) * q11EdgeS001G001082P03LogH2) = N3.frac (1192150798703090651411881341077871612481637883542416363302212161780938033422630739740326498365856) (439928286719632834846384148001678969764986967000205988355276696114367242044427540567175019907681295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (439928286719632834846384148001678969764986967000205988355276696114367242044427540567175019907681295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (439928286719632834846384148001678969764986967000205988355276696114367242044427540567175019907681295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 439928286719632834846384148001678969764986967000205988355276696114367242044427540567175019907681295 + (1192150798703090651411881341077871612481637883542416363302212161780938033422630739740326498365856 : Int) * 3) * (439928286719632834846384148001678969764986967000205988355276696114367242044427540567175019907681295 : Int) = (147834913038580702266873264008304194867477293550277745815061110866570018714898477595465333134259621 : Int) * 3 * 439928286719632834846384148001678969764986967000205988355276696114367242044427540567175019907681295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082P03LogY ^ 2) * q11EdgeS001G001082P03LogH2)) = N3.frac (147834913038580702266873264008304194867477293550277745815061110866570018714898477595465333134259621) (439928286719632834846384148001678969764986967000205988355276696114367242044427540567175019907681295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (439928286719632834846384148001678969764986967000205988355276696114367242044427540567175019907681295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (439928286719632834846384148001678969764986967000205988355276696114367242044427540567175019907681295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (147834913038580702266873264008304194867477293550277745815061110866570018714898477595465333134259621 : Int) * 439928286719632834846384148001678969764986967000205988355276696114367242044427540567175019907681295 = (147834913038580702266873264008304194867477293550277745815061110866570018714898477595465333134259621 : Int) * 439928286719632834846384148001678969764986967000205988355276696114367242044427540567175019907681295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082P03LogY ^ 2) * q11EdgeS001G001082P03LogH2)) = q11EdgeS001G001082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P03LogY ^ 2) 1 4 q11EdgeS001G001082P03LogH2 q11EdgeS001G001082P03LogH1 q11EdgeS001G001082P03LogH2_exact hBridge32
theorem q11EdgeS001G001082P03LogH0_exact : hsum (q11EdgeS001G001082P03LogY ^ 2) 0 6 = q11EdgeS001G001082P03LogH0 := by
  have hBridge1 : q11EdgeS001G001082P03LogY = N3.frac (-114146732357) (985364895419) := rfl
  have hInt2 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114146732357 : Int) * (-114146732357 : Int) * (970943977124096807185561 : Int) = (13029476507780590775449 : Int) * 985364895419 * 985364895419 := rfl
  have hBridge6 : (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogY) = N3.frac (13029476507780590775449) (970943977124096807185561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P03LogY ^ 2) = (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogY) := pow_two q11EdgeS001G001082P03LogY
  have hBridge8 : (q11EdgeS001G001082P03LogY ^ 2) = N3.frac (13029476507780590775449) (970943977124096807185561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P03LogH0 = N3.frac (429071931883416258232269888588262652063465074014688106681573789764078822561224846793409157665354975497675955030399192626324) (427145720356950284418052880559283178310232880766571736462788722341398419823633867497409459212473657251700462352214313781495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P03LogH1 = N3.frac (147834913038580702266873264008304194867477293550277745815061110866570018714898477595465333134259621) (439928286719632834846384148001678969764986967000205988355276696114367242044427540567175019907681295) := rfl
  have hInt19 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (439928286719632834846384148001678969764986967000205988355276696114367242044427540567175019907681295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (427145720356950284418052880559283178310232880766571736462788722341398419823633867497409459212473657251700462352214313781495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13029476507780590775449 : Int) * (147834913038580702266873264008304194867477293550277745815061110866570018714898477595465333134259621 : Int) * (427145720356950284418052880559283178310232880766571736462788722341398419823633867497409459212473657251700462352214313781495 : Int) = (1926211526465973814217008028979473753232193248116370218785067422680402737590979295999698452881318245975492678184878844829 : Int) * 970943977124096807185561 * 439928286719632834846384148001678969764986967000205988355276696114367242044427540567175019907681295 := rfl
  have hBridge23 : ((q11EdgeS001G001082P03LogY ^ 2) * q11EdgeS001G001082P03LogH1) = N3.frac (1926211526465973814217008028979473753232193248116370218785067422680402737590979295999698452881318245975492678184878844829) (427145720356950284418052880559283178310232880766571736462788722341398419823633867497409459212473657251700462352214313781495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (427145720356950284418052880559283178310232880766571736462788722341398419823633867497409459212473657251700462352214313781495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (427145720356950284418052880559283178310232880766571736462788722341398419823633867497409459212473657251700462352214313781495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 427145720356950284418052880559283178310232880766571736462788722341398419823633867497409459212473657251700462352214313781495 + (1926211526465973814217008028979473753232193248116370218785067422680402737590979295999698452881318245975492678184878844829 : Int) * 1) * (427145720356950284418052880559283178310232880766571736462788722341398419823633867497409459212473657251700462352214313781495 : Int) = (429071931883416258232269888588262652063465074014688106681573789764078822561224846793409157665354975497675955030399192626324 : Int) * 1 * 427145720356950284418052880559283178310232880766571736462788722341398419823633867497409459212473657251700462352214313781495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082P03LogY ^ 2) * q11EdgeS001G001082P03LogH1)) = N3.frac (429071931883416258232269888588262652063465074014688106681573789764078822561224846793409157665354975497675955030399192626324) (427145720356950284418052880559283178310232880766571736462788722341398419823633867497409459212473657251700462352214313781495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (427145720356950284418052880559283178310232880766571736462788722341398419823633867497409459212473657251700462352214313781495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (427145720356950284418052880559283178310232880766571736462788722341398419823633867497409459212473657251700462352214313781495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (429071931883416258232269888588262652063465074014688106681573789764078822561224846793409157665354975497675955030399192626324 : Int) * 427145720356950284418052880559283178310232880766571736462788722341398419823633867497409459212473657251700462352214313781495 = (429071931883416258232269888588262652063465074014688106681573789764078822561224846793409157665354975497675955030399192626324 : Int) * 427145720356950284418052880559283178310232880766571736462788722341398419823633867497409459212473657251700462352214313781495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082P03LogY ^ 2) * q11EdgeS001G001082P03LogH1)) = q11EdgeS001G001082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P03LogY ^ 2) 0 5 q11EdgeS001G001082P03LogH1 q11EdgeS001G001082P03LogH0 q11EdgeS001G001082P03LogH1_exact hBridge32
theorem q11EdgeS001G001082P03LogP0_exact : (q11EdgeS001G001082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G001082P03LogP0 := by
  have hBridge1 : q11EdgeS001G001082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G001082P03LogP1_exact : (q11EdgeS001G001082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G001082P03LogP1 := by
  have hBridge1 : q11EdgeS001G001082P03LogP1 = N3.frac (13029476507780590775449) (970943977124096807185561) := rfl
  have hBridge2 : q11EdgeS001G001082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082P03LogY = N3.frac (-114146732357) (985364895419) := rfl
  have hInt4 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114146732357 : Int) * (-114146732357 : Int) * (970943977124096807185561 : Int) = (13029476507780590775449 : Int) * 985364895419 * 985364895419 := rfl
  have hBridge8 : (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogY) = N3.frac (13029476507780590775449) (970943977124096807185561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P03LogY ^ 2) = (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogY) := pow_two q11EdgeS001G001082P03LogY
  have hBridge10 : (q11EdgeS001G001082P03LogY ^ 2) = N3.frac (13029476507780590775449) (970943977124096807185561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13029476507780590775449 : Int) * (970943977124096807185561 : Int) = (13029476507780590775449 : Int) * 1 * 970943977124096807185561 := rfl
  have hBridge15 : (q11EdgeS001G001082P03LogP0 * (q11EdgeS001G001082P03LogY ^ 2)) = N3.frac (13029476507780590775449) (970943977124096807185561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13029476507780590775449 : Int) * 970943977124096807185561 = (13029476507780590775449 : Int) * 970943977124096807185561 := rfl
  have hBridge19 : (q11EdgeS001G001082P03LogP0 * (q11EdgeS001G001082P03LogY ^ 2)) = q11EdgeS001G001082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P03LogY ^ 2) 0 q11EdgeS001G001082P03LogP0 q11EdgeS001G001082P03LogP1 q11EdgeS001G001082P03LogP0_exact hBridge19
theorem q11EdgeS001G001082P03LogP2_exact : (q11EdgeS001G001082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G001082P03LogP2 := by
  have hBridge1 : q11EdgeS001G001082P03LogP2 = N3.frac (169767258066806299390196637712002071141151601) (942732206713558624018901566185844304241886884721) := rfl
  have hBridge2 : q11EdgeS001G001082P03LogP1 = N3.frac (13029476507780590775449) (970943977124096807185561) := rfl
  have hBridge3 : q11EdgeS001G001082P03LogY = N3.frac (-114146732357) (985364895419) := rfl
  have hInt4 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114146732357 : Int) * (-114146732357 : Int) * (970943977124096807185561 : Int) = (13029476507780590775449 : Int) * 985364895419 * 985364895419 := rfl
  have hBridge8 : (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogY) = N3.frac (13029476507780590775449) (970943977124096807185561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P03LogY ^ 2) = (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogY) := pow_two q11EdgeS001G001082P03LogY
  have hBridge10 : (q11EdgeS001G001082P03LogY ^ 2) = N3.frac (13029476507780590775449) (970943977124096807185561) := hBridge9.trans hBridge8
  have hInt11 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (942732206713558624018901566185844304241886884721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13029476507780590775449 : Int) * (13029476507780590775449 : Int) * (942732206713558624018901566185844304241886884721 : Int) = (169767258066806299390196637712002071141151601 : Int) * 970943977124096807185561 * 970943977124096807185561 := rfl
  have hBridge15 : (q11EdgeS001G001082P03LogP1 * (q11EdgeS001G001082P03LogY ^ 2)) = N3.frac (169767258066806299390196637712002071141151601) (942732206713558624018901566185844304241886884721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (942732206713558624018901566185844304241886884721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (942732206713558624018901566185844304241886884721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (169767258066806299390196637712002071141151601 : Int) * 942732206713558624018901566185844304241886884721 = (169767258066806299390196637712002071141151601 : Int) * 942732206713558624018901566185844304241886884721 := rfl
  have hBridge19 : (q11EdgeS001G001082P03LogP1 * (q11EdgeS001G001082P03LogY ^ 2)) = q11EdgeS001G001082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P03LogY ^ 2) 1 q11EdgeS001G001082P03LogP1 q11EdgeS001G001082P03LogP2 q11EdgeS001G001082P03LogP1_exact hBridge19
theorem q11EdgeS001G001082P03LogP3_exact : (q11EdgeS001G001082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G001082P03LogP3 := by
  have hBridge1 : q11EdgeS001G001082P03LogP3 = N3.frac (2211978500771777670044394347066792867129181680001303299559457843849) (915340158149438767111710929702046233705949462113714448405481958062713481) := rfl
  have hBridge2 : q11EdgeS001G001082P03LogP2 = N3.frac (169767258066806299390196637712002071141151601) (942732206713558624018901566185844304241886884721) := rfl
  have hBridge3 : q11EdgeS001G001082P03LogY = N3.frac (-114146732357) (985364895419) := rfl
  have hInt4 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114146732357 : Int) * (-114146732357 : Int) * (970943977124096807185561 : Int) = (13029476507780590775449 : Int) * 985364895419 * 985364895419 := rfl
  have hBridge8 : (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogY) = N3.frac (13029476507780590775449) (970943977124096807185561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P03LogY ^ 2) = (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogY) := pow_two q11EdgeS001G001082P03LogY
  have hBridge10 : (q11EdgeS001G001082P03LogY ^ 2) = N3.frac (13029476507780590775449) (970943977124096807185561) := hBridge9.trans hBridge8
  have hInt11 : (942732206713558624018901566185844304241886884721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (915340158149438767111710929702046233705949462113714448405481958062713481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (169767258066806299390196637712002071141151601 : Int) * (13029476507780590775449 : Int) * (915340158149438767111710929702046233705949462113714448405481958062713481 : Int) = (2211978500771777670044394347066792867129181680001303299559457843849 : Int) * 942732206713558624018901566185844304241886884721 * 970943977124096807185561 := rfl
  have hBridge15 : (q11EdgeS001G001082P03LogP2 * (q11EdgeS001G001082P03LogY ^ 2)) = N3.frac (2211978500771777670044394347066792867129181680001303299559457843849) (915340158149438767111710929702046233705949462113714448405481958062713481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (915340158149438767111710929702046233705949462113714448405481958062713481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (915340158149438767111710929702046233705949462113714448405481958062713481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2211978500771777670044394347066792867129181680001303299559457843849 : Int) * 915340158149438767111710929702046233705949462113714448405481958062713481 = (2211978500771777670044394347066792867129181680001303299559457843849 : Int) * 915340158149438767111710929702046233705949462113714448405481958062713481 := rfl
  have hBridge19 : (q11EdgeS001G001082P03LogP2 * (q11EdgeS001G001082P03LogY ^ 2)) = q11EdgeS001G001082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P03LogY ^ 2) 2 q11EdgeS001G001082P03LogP2 q11EdgeS001G001082P03LogP3 q11EdgeS001G001082P03LogP2_exact hBridge19
theorem q11EdgeS001G001082P03LogP4_exact : (q11EdgeS001G001082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G001082P03LogP4 := by
  have hBridge1 : q11EdgeS001G001082P03LogP4 = N3.frac (28820921911521608533664592168584558263727265116461603021040561344021179493855116464863201) (888744013575015827972493228286220140939367610101426239101569083059327761705914223368030343247841) := rfl
  have hBridge2 : q11EdgeS001G001082P03LogP3 = N3.frac (2211978500771777670044394347066792867129181680001303299559457843849) (915340158149438767111710929702046233705949462113714448405481958062713481) := rfl
  have hBridge3 : q11EdgeS001G001082P03LogY = N3.frac (-114146732357) (985364895419) := rfl
  have hInt4 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114146732357 : Int) * (-114146732357 : Int) * (970943977124096807185561 : Int) = (13029476507780590775449 : Int) * 985364895419 * 985364895419 := rfl
  have hBridge8 : (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogY) = N3.frac (13029476507780590775449) (970943977124096807185561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P03LogY ^ 2) = (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogY) := pow_two q11EdgeS001G001082P03LogY
  have hBridge10 : (q11EdgeS001G001082P03LogY ^ 2) = N3.frac (13029476507780590775449) (970943977124096807185561) := hBridge9.trans hBridge8
  have hInt11 : (915340158149438767111710929702046233705949462113714448405481958062713481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (888744013575015827972493228286220140939367610101426239101569083059327761705914223368030343247841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2211978500771777670044394347066792867129181680001303299559457843849 : Int) * (13029476507780590775449 : Int) * (888744013575015827972493228286220140939367610101426239101569083059327761705914223368030343247841 : Int) = (28820921911521608533664592168584558263727265116461603021040561344021179493855116464863201 : Int) * 915340158149438767111710929702046233705949462113714448405481958062713481 * 970943977124096807185561 := rfl
  have hBridge15 : (q11EdgeS001G001082P03LogP3 * (q11EdgeS001G001082P03LogY ^ 2)) = N3.frac (28820921911521608533664592168584558263727265116461603021040561344021179493855116464863201) (888744013575015827972493228286220140939367610101426239101569083059327761705914223368030343247841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (888744013575015827972493228286220140939367610101426239101569083059327761705914223368030343247841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (888744013575015827972493228286220140939367610101426239101569083059327761705914223368030343247841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28820921911521608533664592168584558263727265116461603021040561344021179493855116464863201 : Int) * 888744013575015827972493228286220140939367610101426239101569083059327761705914223368030343247841 = (28820921911521608533664592168584558263727265116461603021040561344021179493855116464863201 : Int) * 888744013575015827972493228286220140939367610101426239101569083059327761705914223368030343247841 := rfl
  have hBridge19 : (q11EdgeS001G001082P03LogP3 * (q11EdgeS001G001082P03LogY ^ 2)) = q11EdgeS001G001082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P03LogY ^ 2) 3 q11EdgeS001G001082P03LogP3 q11EdgeS001G001082P03LogP4 q11EdgeS001G001082P03LogP3_exact hBridge19
theorem q11EdgeS001G001082P03LogP5_exact : (q11EdgeS001G001082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G001082P03LogP5 := by
  have hBridge1 : q11EdgeS001G001082P03LogP5 = N3.frac (375521524978749676796303250051121745162756863962107062456510990723243955968027137001671951090082680630294352249) (862920647185758150339500768806632683455015920740548962551088327962421050148755287873554463055502337882223156267099623801) := rfl
  have hBridge2 : q11EdgeS001G001082P03LogP4 = N3.frac (28820921911521608533664592168584558263727265116461603021040561344021179493855116464863201) (888744013575015827972493228286220140939367610101426239101569083059327761705914223368030343247841) := rfl
  have hBridge3 : q11EdgeS001G001082P03LogY = N3.frac (-114146732357) (985364895419) := rfl
  have hInt4 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114146732357 : Int) * (-114146732357 : Int) * (970943977124096807185561 : Int) = (13029476507780590775449 : Int) * 985364895419 * 985364895419 := rfl
  have hBridge8 : (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogY) = N3.frac (13029476507780590775449) (970943977124096807185561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P03LogY ^ 2) = (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogY) := pow_two q11EdgeS001G001082P03LogY
  have hBridge10 : (q11EdgeS001G001082P03LogY ^ 2) = N3.frac (13029476507780590775449) (970943977124096807185561) := hBridge9.trans hBridge8
  have hInt11 : (888744013575015827972493228286220140939367610101426239101569083059327761705914223368030343247841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (862920647185758150339500768806632683455015920740548962551088327962421050148755287873554463055502337882223156267099623801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28820921911521608533664592168584558263727265116461603021040561344021179493855116464863201 : Int) * (13029476507780590775449 : Int) * (862920647185758150339500768806632683455015920740548962551088327962421050148755287873554463055502337882223156267099623801 : Int) = (375521524978749676796303250051121745162756863962107062456510990723243955968027137001671951090082680630294352249 : Int) * 888744013575015827972493228286220140939367610101426239101569083059327761705914223368030343247841 * 970943977124096807185561 := rfl
  have hBridge15 : (q11EdgeS001G001082P03LogP4 * (q11EdgeS001G001082P03LogY ^ 2)) = N3.frac (375521524978749676796303250051121745162756863962107062456510990723243955968027137001671951090082680630294352249) (862920647185758150339500768806632683455015920740548962551088327962421050148755287873554463055502337882223156267099623801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (862920647185758150339500768806632683455015920740548962551088327962421050148755287873554463055502337882223156267099623801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (862920647185758150339500768806632683455015920740548962551088327962421050148755287873554463055502337882223156267099623801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (375521524978749676796303250051121745162756863962107062456510990723243955968027137001671951090082680630294352249 : Int) * 862920647185758150339500768806632683455015920740548962551088327962421050148755287873554463055502337882223156267099623801 = (375521524978749676796303250051121745162756863962107062456510990723243955968027137001671951090082680630294352249 : Int) * 862920647185758150339500768806632683455015920740548962551088327962421050148755287873554463055502337882223156267099623801 := rfl
  have hBridge19 : (q11EdgeS001G001082P03LogP4 * (q11EdgeS001G001082P03LogY ^ 2)) = q11EdgeS001G001082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P03LogY ^ 2) 4 q11EdgeS001G001082P03LogP4 q11EdgeS001G001082P03LogP5 q11EdgeS001G001082P03LogP4_exact hBridge19
theorem q11EdgeS001G001082P03LogP6_exact : (q11EdgeS001G001082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G001082P03LogP6 := by
  have hBridge1 : q11EdgeS001G001082P03LogP6 = N3.frac (4892848887876561226432229454445721803568945522296171453650720217250689452202800269639639820771895797070924655649854194746172067134801) (837847605121039573421049317203463961170091677281282166135241177778403042894996670345811062221336120255055452578731288062519110141684576699137361) := rfl
  have hBridge2 : q11EdgeS001G001082P03LogP5 = N3.frac (375521524978749676796303250051121745162756863962107062456510990723243955968027137001671951090082680630294352249) (862920647185758150339500768806632683455015920740548962551088327962421050148755287873554463055502337882223156267099623801) := rfl
  have hBridge3 : q11EdgeS001G001082P03LogY = N3.frac (-114146732357) (985364895419) := rfl
  have hInt4 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114146732357 : Int) * (-114146732357 : Int) * (970943977124096807185561 : Int) = (13029476507780590775449 : Int) * 985364895419 * 985364895419 := rfl
  have hBridge8 : (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogY) = N3.frac (13029476507780590775449) (970943977124096807185561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P03LogY ^ 2) = (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogY) := pow_two q11EdgeS001G001082P03LogY
  have hBridge10 : (q11EdgeS001G001082P03LogY ^ 2) = N3.frac (13029476507780590775449) (970943977124096807185561) := hBridge9.trans hBridge8
  have hInt11 : (862920647185758150339500768806632683455015920740548962551088327962421050148755287873554463055502337882223156267099623801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (837847605121039573421049317203463961170091677281282166135241177778403042894996670345811062221336120255055452578731288062519110141684576699137361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (375521524978749676796303250051121745162756863962107062456510990723243955968027137001671951090082680630294352249 : Int) * (13029476507780590775449 : Int) * (837847605121039573421049317203463961170091677281282166135241177778403042894996670345811062221336120255055452578731288062519110141684576699137361 : Int) = (4892848887876561226432229454445721803568945522296171453650720217250689452202800269639639820771895797070924655649854194746172067134801 : Int) * 862920647185758150339500768806632683455015920740548962551088327962421050148755287873554463055502337882223156267099623801 * 970943977124096807185561 := rfl
  have hBridge15 : (q11EdgeS001G001082P03LogP5 * (q11EdgeS001G001082P03LogY ^ 2)) = N3.frac (4892848887876561226432229454445721803568945522296171453650720217250689452202800269639639820771895797070924655649854194746172067134801) (837847605121039573421049317203463961170091677281282166135241177778403042894996670345811062221336120255055452578731288062519110141684576699137361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (837847605121039573421049317203463961170091677281282166135241177778403042894996670345811062221336120255055452578731288062519110141684576699137361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (837847605121039573421049317203463961170091677281282166135241177778403042894996670345811062221336120255055452578731288062519110141684576699137361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4892848887876561226432229454445721803568945522296171453650720217250689452202800269639639820771895797070924655649854194746172067134801 : Int) * 837847605121039573421049317203463961170091677281282166135241177778403042894996670345811062221336120255055452578731288062519110141684576699137361 = (4892848887876561226432229454445721803568945522296171453650720217250689452202800269639639820771895797070924655649854194746172067134801 : Int) * 837847605121039573421049317203463961170091677281282166135241177778403042894996670345811062221336120255055452578731288062519110141684576699137361 := rfl
  have hBridge19 : (q11EdgeS001G001082P03LogP5 * (q11EdgeS001G001082P03LogY ^ 2)) = q11EdgeS001G001082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P03LogY ^ 2) 5 q11EdgeS001G001082P03LogP5 q11EdgeS001G001082P03LogP6 q11EdgeS001G001082P03LogP5_exact hBridge19
def q11EdgeS001G001082P03LogPositive : QI := ⟨((317089641409 : Rat) / 274877906944), ((634179282821 : Rat) / 549755813888)⟩
theorem q11EdgeS001G001082P03LogPositive_exact : logPos q11EdgeS001G001082P03LogArgument q11EdgeS001G001082P03LogK = q11EdgeS001G001082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G001082P03LogArgument q11EdgeS001G001082P03LogK q11EdgeS001G001082P03LogDown q11EdgeS001G001082P03LogUp q11EdgeS001G001082P03LogY q11EdgeS001G001082P03LogH0 q11EdgeS001G001082P03LogP6 q11EdgeS001G001082P03LogPositive
    q11EdgeS001G001082P03LogDown_exact q11EdgeS001G001082P03LogUp_exact q11EdgeS001G001082P03LogY_exact q11EdgeS001G001082P03LogH0_exact q11EdgeS001G001082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P03LogDown = N3.frac (435609081531) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G001082P03LogUp = N3.frac (871218163063) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G001082P03LogY = N3.frac (-114146732357) (985364895419) := rfl
  have hBridge7 : q11EdgeS001G001082P03LogH0 = N3.frac (429071931883416258232269888588262652063465074014688106681573789764078822561224846793409157665354975497675955030399192626324) (427145720356950284418052880559283178310232880766571736462788722341398419823633867497409459212473657251700462352214313781495) := rfl
  have hBridge8 : q11EdgeS001G001082P03LogP6 = N3.frac (4892848887876561226432229454445721803568945522296171453650720217250689452202800269639639820771895797070924655649854194746172067134801) (837847605121039573421049317203463961170091677281282166135241177778403042894996670345811062221336120255055452578731288062519110141684576699137361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (435609081531 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 435609081530 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G001082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (985364895419 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 985364895418 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-114146732357 : Int) * 1 < (0 : Int) * 985364895419 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114146732356 rfl
  have hBridge16 : q11EdgeS001G001082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G001082P03LogY) = N3.frac (114146732357) (985364895419) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-114146732357) (985364895419))
  have hInt18 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (427145720356950284418052880559283178310232880766571736462788722341398419823633867497409459212473657251700462352214313781495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (420894398068199736355376981927909767225268551694088055650817038375024682763726842271131375030320451378114277045603604042377671092471405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-114146732357 : Int) * (429071931883416258232269888588262652063465074014688106681573789764078822561224846793409157665354975497675955030399192626324 : Int) * (420894398068199736355376981927909767225268551694088055650817038375024682763726842271131375030320451378114277045603604042377671092471405 : Int) = (-48977158970597250555261308913274625516707361581571798800212666803746491531547825833025604791620089359531510114369344439585893540765668 : Int) * 985364895419 * 427145720356950284418052880559283178310232880766571736462788722341398419823633867497409459212473657251700462352214313781495 := rfl
  have hBridge22 : (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogH0) = N3.frac (-48977158970597250555261308913274625516707361581571798800212666803746491531547825833025604791620089359531510114369344439585893540765668) (420894398068199736355376981927909767225268551694088055650817038375024682763726842271131375030320451378114277045603604042377671092471405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (420894398068199736355376981927909767225268551694088055650817038375024682763726842271131375030320451378114277045603604042377671092471405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (420894398068199736355376981927909767225268551694088055650817038375024682763726842271131375030320451378114277045603604042377671092471405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-48977158970597250555261308913274625516707361581571798800212666803746491531547825833025604791620089359531510114369344439585893540765668 : Int) * (420894398068199736355376981927909767225268551694088055650817038375024682763726842271131375030320451378114277045603604042377671092471405 : Int) = (-97954317941194501110522617826549251033414723163143597600425333607492983063095651666051209583240178719063020228738688879171787081531336 : Int) * 1 * 420894398068199736355376981927909767225268551694088055650817038375024682763726842271131375030320451378114277045603604042377671092471405 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogH0)) = N3.frac (-97954317941194501110522617826549251033414723163143597600425333607492983063095651666051209583240178719063020228738688879171787081531336) (420894398068199736355376981927909767225268551694088055650817038375024682763726842271131375030320451378114277045603604042377671092471405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (837847605121039573421049317203463961170091677281282166135241177778403042894996670345811062221336120255055452578731288062519110141684576699137361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (825585617797152768100592632499432623642902862454912899880081706551958501119059765073653335890460167965569923636287269525427306098449965191630769949280649259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114146732357 : Int) * (4892848887876561226432229454445721803568945522296171453650720217250689452202800269639639820771895797070924655649854194746172067134801 : Int) * (825585617797152768100592632499432623642902862454912899880081706551958501119059765073653335890460167965569923636287269525427306098449965191630769949280649259 : Int) = (558502712467690936367083369535427930495663751930254659005652391198803343274315986464483399459529038695748021214976294673765058497505565587455957 : Int) * 985364895419 * 837847605121039573421049317203463961170091677281282166135241177778403042894996670345811062221336120255055452578731288062519110141684576699137361 := rfl
  have hBridge32 : ((-q11EdgeS001G001082P03LogY) * q11EdgeS001G001082P03LogP6) = N3.frac (558502712467690936367083369535427930495663751930254659005652391198803343274315986464483399459529038695748021214976294673765058497505565587455957) (825585617797152768100592632499432623642902862454912899880081706551958501119059765073653335890460167965569923636287269525427306098449965191630769949280649259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (985364895419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-114146732357 : Int) * (-114146732357 : Int) * (970943977124096807185561 : Int) = (13029476507780590775449 : Int) * 985364895419 * 985364895419 := rfl
  have hBridge37 : (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogY) = N3.frac (13029476507780590775449) (970943977124096807185561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G001082P03LogY ^ 2) = (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogY) := pow_two q11EdgeS001G001082P03LogY
  have hBridge39 : (q11EdgeS001G001082P03LogY ^ 2) = N3.frac (13029476507780590775449) (970943977124096807185561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 970943977124096807185561 - (13029476507780590775449 : Int) * 1) * (970943977124096807185561 : Int) = (957914500616316216410112 : Int) * 1 * 970943977124096807185561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G001082P03LogY ^ 2)) = N3.frac (957914500616316216410112) (970943977124096807185561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (825585617797152768100592632499432623642902862454912899880081706551958501119059765073653335890460167965569923636287269525427306098449965191630769949280649259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (970943977124096807185561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (814506761894352645003226623794488532824637594747280356777605362037105851628209888647127975212630258296369424194357597907788809460194535023241724979553763328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (957914500616316216410112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (558502712467690936367083369535427930495663751930254659005652391198803343274315986464483399459529038695748021214976294673765058497505565587455957 : Int) * 970943977124096807185561 * (814506761894352645003226623794488532824637594747280356777605362037105851628209888647127975212630258296369424194357597907788809460194535023241724979553763328 : Int) = (558502712467690936367083369535427930495663751930254659005652391198803343274315986464483399459529038695748021214976294673765058497505565587455957 : Int) * 825585617797152768100592632499432623642902862454912899880081706551958501119059765073653335890460167965569923636287269525427306098449965191630769949280649259 * (957914500616316216410112 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G001082P03LogY) * q11EdgeS001G001082P03LogP6) / ((1 : Rat) - (q11EdgeS001G001082P03LogY ^ 2))) = N3.frac (558502712467690936367083369535427930495663751930254659005652391198803343274315986464483399459529038695748021214976294673765058497505565587455957) (814506761894352645003226623794488532824637594747280356777605362037105851628209888647127975212630258296369424194357597907788809460194535023241724979553763328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (814506761894352645003226623794488532824637594747280356777605362037105851628209888647127975212630258296369424194357597907788809460194535023241724979553763328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (407253380947176322501613311897244266412318797373640178388802681018552925814104944323563987606315129148184712097178798953894404730097267511620862489776881664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (558502712467690936367083369535427930495663751930254659005652391198803343274315986464483399459529038695748021214976294673765058497505565587455957 : Int) * (407253380947176322501613311897244266412318797373640178388802681018552925814104944323563987606315129148184712097178798953894404730097267511620862489776881664 : Int) = (558502712467690936367083369535427930495663751930254659005652391198803343274315986464483399459529038695748021214976294673765058497505565587455957 : Int) * 1 * 814506761894352645003226623794488532824637594747280356777605362037105851628209888647127975212630258296369424194357597907788809460194535023241724979553763328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G001082P03LogY) * q11EdgeS001G001082P03LogP6) / ((1 : Rat) - (q11EdgeS001G001082P03LogY ^ 2)))) = N3.frac (558502712467690936367083369535427930495663751930254659005652391198803343274315986464483399459529038695748021214976294673765058497505565587455957) (407253380947176322501613311897244266412318797373640178388802681018552925814104944323563987606315129148184712097178798953894404730097267511620862489776881664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G001082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G001082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G001082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G001082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((871218163063 : Int) * 549755813888 - (435609081531 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G001082P03LogUp - q11EdgeS001G001082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (871218163062 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (435609081531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (871218163062 : Int) = (1 : Int) * 1099511627776 * (435609081531 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G001082P03LogUp - q11EdgeS001G001082P03LogDown) / q11EdgeS001G001082P03LogDown) = N3.frac (1) (871218163062) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (420894398068199736355376981927909767225268551694088055650817038375024682763726842271131375030320451378114277045603604042377671092471405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (407253380947176322501613311897244266412318797373640178388802681018552925814104944323563987606315129148184712097178798953894404730097267511620862489776881664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2488770661343855304176525794927603850297503761727801090153794161780045657752863548644002146483036900350017685038314882496021362239483301459905270770858721280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-97954317941194501110522617826549251033414723163143597600425333607492983063095651666051209583240178719063020228738688879171787081531336 : Int) * 407253380947176322501613311897244266412318797373640178388802681018552925814104944323563987606315129148184712097178798953894404730097267511620862489776881664 - (558502712467690936367083369535427930495663751930254659005652391198803343274315986464483399459529038695748021214976294673765058497505565587455957 : Int) * 420894398068199736355376981927909767225268551694088055650817038375024682763726842271131375030320451378114277045603604042377671092471405) * (2488770661343855304176525794927603850297503761727801090153794161780045657752863548644002146483036900350017685038314882496021362239483301459905270770858721280 : Int) = (-579209021940766124900795548796035073491355876909147179113799858185027170927740085877386097405997677726419412784625562945001764832712929434237697175661337451 : Int) * 420894398068199736355376981927909767225268551694088055650817038375024682763726842271131375030320451378114277045603604042377671092471405 * 407253380947176322501613311897244266412318797373640178388802681018552925814104944323563987606315129148184712097178798953894404730097267511620862489776881664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082P03LogY) * q11EdgeS001G001082P03LogP6) / ((1 : Rat) - (q11EdgeS001G001082P03LogY ^ 2))))) = N3.frac (-579209021940766124900795548796035073491355876909147179113799858185027170927740085877386097405997677726419412784625562945001764832712929434237697175661337451) (2488770661343855304176525794927603850297503761727801090153794161780045657752863548644002146483036900350017685038314882496021362239483301459905270770858721280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G001082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2488770661343855304176525794927603850297503761727801090153794161780045657752863548644002146483036900350017685038314882496021362239483301459905270770858721280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (237347665914903192918446139805565247564077736065654858603839317491535726332937579025650229118636789355279701713401306390382896636913614412298705174528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-579209021940766124900795548796035073491355876909147179113799858185027170927740085877386097405997677726419412784625562945001764832712929434237697175661337451 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2488770661343855304176525794927603850297503761727801090153794161780045657752863548644002146483036900350017685038314882496021362239483301459905270770858721280) * (237347665914903192918446139805565247564077736065654858603839317491535726332937579025650229118636789355279701713401306390382896636913614412298705174528000000000000000000000 : Int) = (273796054077228681564662948967382576918410869998107901582245499497029309561391503153897157232076934651184524622047923952455323108522519931322801628932537988555077208313477 : Int) * 2488770661343855304176525794927603850297503761727801090153794161780045657752863548644002146483036900350017685038314882496021362239483301459905270770858721280 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082P03LogY) * q11EdgeS001G001082P03LogP6) / ((1 : Rat) - (q11EdgeS001G001082P03LogY ^ 2))))) + ((q11EdgeS001G001082P03LogK : Rat) * L2.lo)) = N3.frac (273796054077228681564662948967382576918410869998107901582245499497029309561391503153897157232076934651184524622047923952455323108522519931322801628932537988555077208313477) (237347665914903192918446139805565247564077736065654858603839317491535726332937579025650229118636789355279701713401306390382896636913614412298705174528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (420894398068199736355376981927909767225268551694088055650817038375024682763726842271131375030320451378114277045603604042377671092471405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (407253380947176322501613311897244266412318797373640178388802681018552925814104944323563987606315129148184712097178798953894404730097267511620862489776881664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (22398935952094697737588732154348434652677533855550209811384147456020410919775771937796019318347332103150159165344833942464192260155349713139147436937728491520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-97954317941194501110522617826549251033414723163143597600425333607492983063095651666051209583240178719063020228738688879171787081531336 : Int) * 407253380947176322501613311897244266412318797373640178388802681018552925814104944323563987606315129148184712097178798953894404730097267511620862489776881664 + (558502712467690936367083369535427930495663751930254659005652391198803343274315986464483399459529038695748021214976294673765058497505565587455957 : Int) * 420894398068199736355376981927909767225268551694088055650817038375024682763726842271131375030320451378114277045603604042377671092471405) * (22398935952094697737588732154348434652677533855550209811384147456020410919775771937796019318347332103150159165344833942464192260155349713139147436937728491520 : Int) = (-5212881197405459825735713936163936490773305819827801599311870711174622775317792405136300118142885925597226520805097784171368491080302208473413662366331881789 : Int) * 420894398068199736355376981927909767225268551694088055650817038375024682763726842271131375030320451378114277045603604042377671092471405 * 407253380947176322501613311897244266412318797373640178388802681018552925814104944323563987606315129148184712097178798953894404730097267511620862489776881664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082P03LogY) * q11EdgeS001G001082P03LogP6) / ((1 : Rat) - (q11EdgeS001G001082P03LogY ^ 2))))) = N3.frac (-5212881197405459825735713936163936490773305819827801599311870711174622775317792405136300118142885925597226520805097784171368491080302208473413662366331881789) (22398935952094697737588732154348434652677533855550209811384147456020410919775771937796019318347332103150159165344833942464192260155349713139147436937728491520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (22398935952094697737588732154348434652677533855550209811384147456020410919775771937796019318347332103150159165344833942464192260155349713139147436937728491520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (871218163062 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (22398935952094697737588732154348434652677533855550209811384147456020410919775771937796019318347332103150159165344833942464192260155349713139147436937728491520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5212881197405459825735713936163936490773305819827801599311870711174622775317792405136300118142885925597226520805097784171368491080302208473413662366331881789 : Int) * 871218163062 + (1 : Int) * 22398935952094697737588732154348434652677533855550209811384147456020410919775771937796019318347332103150159165344833942464192260155349713139147436937728491520) * (22398935952094697737588732154348434652677533855550209811384147456020410919775771937796019318347332103150159165344833942464192260155349713139147436937728491520 : Int) = (-5212881197379749921027838047164936791272768141891851361525653557815483402155121358086871045323232810992074700757894812437159766032241828094067041547982784829 : Int) * 22398935952094697737588732154348434652677533855550209811384147456020410919775771937796019318347332103150159165344833942464192260155349713139147436937728491520 * 871218163062 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082P03LogY) * q11EdgeS001G001082P03LogP6) / ((1 : Rat) - (q11EdgeS001G001082P03LogY ^ 2))))) + ((q11EdgeS001G001082P03LogUp - q11EdgeS001G001082P03LogDown) / q11EdgeS001G001082P03LogDown)) = N3.frac (-5212881197379749921027838047164936791272768141891851361525653557815483402155121358086871045323232810992074700757894812437159766032241828094067041547982784829) (22398935952094697737588732154348434652677533855550209811384147456020410919775771937796019318347332103150159165344833942464192260155349713139147436937728491520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G001082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (22398935952094697737588732154348434652677533855550209811384147456020410919775771937796019318347332103150159165344833942464192260155349713139147436937728491520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2136128993234128736266015258250087228076699624590893727434553857423821536996438211230852062067731104197517315420611757513446069732222529710688346570752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5212881197379749921027838047164936791272768141891851361525653557815483402155121358086871045323232810992074700757894812437159766032241828094067041547982784829 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 22398935952094697737588732154348434652677533855550209811384147456020410919775771937796019318347332103150159165344833942464192260155349713139147436937728491520) * (2136128993234128736266015258250087228076699624590893727434553857423821536996438211230852062067731104197517315420611757513446069732222529710688346570752000000000000000000000 : Int) = (2464164486703368948283714412477642253242166127426281863275463042527636721902410204193184142296858327580769903282966334328407077344766053395710662959159927130329119907806547 : Int) * 22398935952094697737588732154348434652677533855550209811384147456020410919775771937796019318347332103150159165344833942464192260155349713139147436937728491520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082P03LogY) * q11EdgeS001G001082P03LogP6) / ((1 : Rat) - (q11EdgeS001G001082P03LogY ^ 2))))) + ((q11EdgeS001G001082P03LogUp - q11EdgeS001G001082P03LogDown) / q11EdgeS001G001082P03LogDown)) + ((q11EdgeS001G001082P03LogK : Rat) * L2.hi)) = N3.frac (2464164486703368948283714412477642253242166127426281863275463042527636721902410204193184142296858327580769903282966334328407077344766053395710662959159927130329119907806547) (2136128993234128736266015258250087228076699624590893727434553857423821536996438211230852062067731104197517315420611757513446069732222529710688346570752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (237347665914903192918446139805565247564077736065654858603839317491535726332937579025650229118636789355279701713401306390382896636913614412298705174528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1268358565636 : Int) * 237347665914903192918446139805565247564077736065654858603839317491535726332937579025650229118636789355279701713401306390382896636913614412298705174528000000000000000000000 ≤ (273796054077228681564662948967382576918410869998107901582245499497029309561391503153897157232076934651184524622047923952455323108522519931322801628932537988555077208313477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 220287876319983010215374147120581299355758526982324797043426009732830321060778129191002397265439764933051511491000499745023922018574535187974057767341799542108935948337152 rfl
  have hInt115 : (273796054077228681564662948967382576918410869998107901582245499497029309561391503153897157232076934651184524622047923952455323108522519931322801628932537988555077208313477 : Int) * 1099511627776 < ((1268358565636 : Int)+1) * 237347665914903192918446139805565247564077736065654858603839317491535726332937579025650229118636789355279701713401306390382896636913614412298705174528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17059789594920182703071992684983948208319209083330061560413307758705405272159449834647831853197024422228190222400806645358974618339079224324647407186200457891064051662847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082P03LogY) * q11EdgeS001G001082P03LogP6) / ((1 : Rat) - (q11EdgeS001G001082P03LogY ^ 2))))) + ((q11EdgeS001G001082P03LogK : Rat) * L2.lo))) = N3.frac (1268358565636) 1099511627776 := root129_rdn_cert (1268358565636 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2136128993234128736266015258250087228076699624590893727434553857423821536996438211230852062067731104197517315420611757513446069732222529710688346570752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1268358565642 : Int)-1) * 2136128993234128736266015258250087228076699624590893727434553857423821536996438211230852062067731104197517315420611757513446069732222529710688346570752000000000000000000000 < (2464164486703368948283714412477642253242166127426281863275463042527636721902410204193184142296858327580769903282966334328407077344766053395710662959159927130329119907806547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 439782771816903966103090802394133307372269374235903666849461475745290107473138490834583257949175933816301224740131591931822580151985323293132645845683128445863541679849471 rfl
  have hInt119 : (2464164486703368948283714412477642253242166127426281863275463042527636721902410204193184142296858327580769903282966334328407077344766053395710662959159927130329119907806547 : Int) * 1099511627776 ≤ (1268358565642 : Int) * 2136128993234128736266015258250087228076699624590893727434553857423821536996438211230852062067731104197517315420611757513446069732222529710688346570752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1696346221417224770162924455855953920704430250354990060585092381678531429523299720396268804118555170381216090680480165581623489580237206417555700725068871554136458320150528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082P03LogY) * q11EdgeS001G001082P03LogP6) / ((1 : Rat) - (q11EdgeS001G001082P03LogY ^ 2))))) + ((q11EdgeS001G001082P03LogUp - q11EdgeS001G001082P03LogDown) / q11EdgeS001G001082P03LogDown)) + ((q11EdgeS001G001082P03LogK : Rat) * L2.hi))) = N3.frac (1268358565642) 1099511627776 := root129_rup_cert (1268358565642 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G001082P03LogPositive.lo = N3.frac (317089641409) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G001082P03LogPositive.hi = N3.frac (634179282821) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1268358565636 : Int) * 274877906944 = (317089641409 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082P03LogY) * q11EdgeS001G001082P03LogP6) / ((1 : Rat) - (q11EdgeS001G001082P03LogY ^ 2))))) + ((q11EdgeS001G001082P03LogK : Rat) * L2.lo))) = q11EdgeS001G001082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1268358565642 : Int) * 549755813888 = (634179282821 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G001082P03LogY * q11EdgeS001G001082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082P03LogY) * q11EdgeS001G001082P03LogP6) / ((1 : Rat) - (q11EdgeS001G001082P03LogY ^ 2))))) + ((q11EdgeS001G001082P03LogUp - q11EdgeS001G001082P03LogDown) / q11EdgeS001G001082P03LogDown)) + ((q11EdgeS001G001082P03LogK : Rat) * L2.hi))) = q11EdgeS001G001082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G001082P03LogValue : QI := ⟨((317089641409 : Rat) / 274877906944), ((634179282821 : Rat) / 549755813888)⟩
theorem q11EdgeS001G001082P03LogValue_exact : logI q11EdgeS001G001082P03LogArgument = q11EdgeS001G001082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G001082P03LogArgument q11EdgeS001G001082P03LogK q11EdgeS001G001082P03LogPositive q11EdgeS001G001082P03LogValue q11EdgeS001G001082P03LogK_exact q11EdgeS001G001082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P03LogArgument = N3.frac (7939757872826112128899815311092756563841) (2505071769914758041597483333793876562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2505071769914758041597483333793876562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2505071769914758041597483333793876562499 rfl
  have hInt7 : (0 : Int) * 2505071769914758041597483333793876562500 < (7939757872826112128899815311092756563841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7939757872826112128899815311092756563840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G001082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082P03LogPositive.lo = N3.frac (317089641409) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G001082P03LogPositive.hi = N3.frac (634179282821) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G001082P03LogValue.lo = N3.frac (317089641409) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G001082P03LogValue.hi = N3.frac (634179282821) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (317089641409 : Int) * 274877906944 = (317089641409 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G001082P03LogPositive.lo = q11EdgeS001G001082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (634179282821 : Int) * 549755813888 = (634179282821 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G001082P03LogPositive.hi = q11EdgeS001G001082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G001082P03AtanMagnitude : Rat := ((89030703559773201471 : Rat) / 3645777897500000000)
def q11EdgeS001G001082P03AtanReduced : Rat := ((3645777897500000000 : Rat) / 89030703559773201471)
def q11EdgeS001G001082P03AtanRatio : Rat := ((3645777897500000000 : Rat) / 89030703559773201471)
def q11EdgeS001G001082P03AtanDown : Rat := ((45024637909 : Rat) / 1099511627776)
def q11EdgeS001G001082P03AtanUp : Rat := ((22512318955 : Rat) / 549755813888)
def q11EdgeS001G001082P03AtanIndex : Nat := 0
theorem q11EdgeS001G001082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G001082P03AtanArgument = q11EdgeS001G001082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G001082P03AtanArgument = N3.frac (89030703559773201471) (3645777897500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3645777897500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3645777897499999999 rfl
  have hInt5 : (0 : Int) * 3645777897500000000 ≤ (89030703559773201471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89030703559773201471 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G001082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G001082P03AtanMagnitude = N3.frac (89030703559773201471) (3645777897500000000) := rfl
  have hInt8 : (3645777897500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3645777897500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (89030703559773201471 : Int) * 3645777897500000000 = (89030703559773201471 : Int) * 3645777897500000000 := rfl
  have hBridge11 : q11EdgeS001G001082P03AtanArgument = q11EdgeS001G001082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G001082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G001082P03AtanMagnitude = q11EdgeS001G001082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G001082P03AtanMagnitude = N3.frac (89030703559773201471) (3645777897500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3645777897500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3645777897499999999 rfl
  have hInt5 : (1 : Int) * 3645777897500000000 < (89030703559773201471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85384925662273201470 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G001082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3645777897500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89030703559773201471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (89030703559773201471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3645777897500000000 * (89030703559773201471 : Int) = (3645777897500000000 : Int) * 1 * (89030703559773201471 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G001082P03AtanMagnitude) = N3.frac (3645777897500000000) (89030703559773201471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G001082P03AtanReduced = N3.frac (3645777897500000000) (89030703559773201471) := rfl
  have hInt14 : (89030703559773201471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (89030703559773201471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3645777897500000000 : Int) * 89030703559773201471 = (3645777897500000000 : Int) * 89030703559773201471 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G001082P03AtanMagnitude) = q11EdgeS001G001082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G001082P03AtanIndex_exact : atIdx q11EdgeS001G001082P03AtanReduced = q11EdgeS001G001082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G001082P03AtanReduced = N3.frac (3645777897500000000) (89030703559773201471) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (89030703559773201471 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89030703559773201470 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3645777897500000000 : Int) * 8 < (1 : Int) * 89030703559773201471 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59864480379773201470 rfl
  have hBridge13 : q11EdgeS001G001082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G001082P03AtanIndex]
theorem q11EdgeS001G001082P03AtanRatio_exact : (q11EdgeS001G001082P03AtanReduced - (q11EdgeS001G001082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G001082P03AtanReduced * ((q11EdgeS001G001082P03AtanIndex : Rat) / 4)) = q11EdgeS001G001082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G001082P03AtanReduced = N3.frac (3645777897500000000) (89030703559773201471) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G001082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G001082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G001082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G001082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (89030703559773201471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89030703559773201471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3645777897500000000 : Int) * 1 - (0 : Int) * 89030703559773201471) * (89030703559773201471 : Int) = (3645777897500000000 : Int) * 89030703559773201471 * 1 := rfl
  have hBridge16 : (q11EdgeS001G001082P03AtanReduced - ((q11EdgeS001G001082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (3645777897500000000) (89030703559773201471) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (89030703559773201471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3645777897500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 89030703559773201471 * 1 := rfl
  have hBridge22 : (q11EdgeS001G001082P03AtanReduced * ((q11EdgeS001G001082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G001082P03AtanReduced * ((q11EdgeS001G001082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (89030703559773201471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89030703559773201471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3645777897500000000 : Int) * 1 * (89030703559773201471 : Int) = (3645777897500000000 : Int) * 89030703559773201471 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082P03AtanReduced - ((q11EdgeS001G001082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082P03AtanReduced * ((q11EdgeS001G001082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3645777897500000000) (89030703559773201471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G001082P03AtanRatio = N3.frac (3645777897500000000) (89030703559773201471) := rfl
  have hInt35 : (89030703559773201471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (89030703559773201471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3645777897500000000 : Int) * 89030703559773201471 = (3645777897500000000 : Int) * 89030703559773201471 := rfl
  have hBridge38 : ((q11EdgeS001G001082P03AtanReduced - ((q11EdgeS001G001082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082P03AtanReduced * ((q11EdgeS001G001082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G001082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G001082P03AtanDown_exact : rdn q11EdgeS001G001082P03AtanRatio = q11EdgeS001G001082P03AtanDown := by
  have hBridge1 : q11EdgeS001G001082P03AtanRatio = N3.frac (3645777897500000000) (89030703559773201471) := rfl
  have hInt2 : 0 < (89030703559773201471 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (45024637909 : Int) * 89030703559773201471 ≤ (3645777897500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27682146566518835861 rfl
  have hInt4 : (3645777897500000000 : Int) * 1099511627776 < ((45024637909 : Int)+1) * 89030703559773201471 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61348556993254365609 rfl
  have hBridge5 : (rdn q11EdgeS001G001082P03AtanRatio) = N3.frac (45024637909) 1099511627776 := root129_rdn_cert (45024637909 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082P03AtanDown = N3.frac (45024637909) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45024637909 : Int) * 1099511627776 = (45024637909 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G001082P03AtanRatio) = q11EdgeS001G001082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G001082P03AtanUp_exact : rup q11EdgeS001G001082P03AtanRatio = q11EdgeS001G001082P03AtanUp := by
  have hBridge1 : q11EdgeS001G001082P03AtanRatio = N3.frac (3645777897500000000) (89030703559773201471) := rfl
  have hInt2 : 0 < (89030703559773201471 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((45024637910 : Int)-1) * 89030703559773201471 < (3645777897500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27682146566518835860 rfl
  have hInt4 : (3645777897500000000 : Int) * 1099511627776 ≤ (45024637910 : Int) * 89030703559773201471 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61348556993254365610 rfl
  have hBridge5 : (rup q11EdgeS001G001082P03AtanRatio) = N3.frac (45024637910) 1099511627776 := root129_rup_cert (45024637910 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082P03AtanUp = N3.frac (22512318955) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45024637910 : Int) * 549755813888 = (22512318955 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G001082P03AtanRatio) = q11EdgeS001G001082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G001082P03AtanH0 : Rat := ((8942499574789419227405029104112160088174785832641531017291830035790703562342027201008601859993017730015876918809805814975933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G001082P03AtanH1 : Rat := ((2464585819233411186697357125570070244181528263004197516803980039670337380036470669197185213546598747 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G001082P03AtanH2 : Rat := ((1222960348716118648520740724053451080014510475090494430429025128110156492493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G001082P03AtanH3 : Rat := ((144500212773589946290834914317323742023054016967055 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G001082P03AtanH4 : Rat := ((13279939053591391882737407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G001082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082P03AtanP1 : Rat := ((2027218018836559892281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G001082P03AtanP2 : Rat := ((4109612895895626898236197091489198323382961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G001082P03AtanP3 : Rat := ((8331081313002710417016925268673536481288618504675593657670824041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G001082P03AtanP4 : Rat := ((16888918154111640726002804186735199706763967953548711176019536333933602087095465127521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G001082P03AtanP5 : Rat := ((34237519200671010415041745288868511946539366784370022155017619409253147112469391999588137960620559688565401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G001082P03AtanP6 : Rat := ((69406915843862965378120293967487613791846938673955363999569442262351618926264491538137762615924788950606351911575420767983569681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G001082P03AtanH6_exact : hsum (-q11EdgeS001G001082P03AtanDown ^ 2) 6 0 = q11EdgeS001G001082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G001082P03AtanDown = N3.frac (45024637909) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45024637909 : Int) * (45024637909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2027218018836559892281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanDown) = N3.frac (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P03AtanDown ^ 2) = (q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanDown) := pow_two q11EdgeS001G001082P03AtanDown
  have hBridge8 : (q11EdgeS001G001082P03AtanDown ^ 2) = N3.frac (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P03AtanDown ^ 2)) = N3.frac (-2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G001082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G001082P03AtanH5_exact : hsum (-q11EdgeS001G001082P03AtanDown ^ 2) 5 1 = q11EdgeS001G001082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G001082P03AtanDown = N3.frac (45024637909) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45024637909 : Int) * (45024637909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2027218018836559892281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanDown) = N3.frac (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P03AtanDown ^ 2) = (q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanDown) := pow_two q11EdgeS001G001082P03AtanDown
  have hBridge8 : (q11EdgeS001G001082P03AtanDown ^ 2) = N3.frac (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P03AtanDown ^ 2)) = N3.frac (-2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2027218018836559892281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P03AtanDown ^ 2)) * q11EdgeS001G001082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082P03AtanDown ^ 2)) * q11EdgeS001G001082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082P03AtanDown ^ 2)) * q11EdgeS001G001082P03AtanH6)) = q11EdgeS001G001082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P03AtanDown ^ 2) 5 0 q11EdgeS001G001082P03AtanH6 q11EdgeS001G001082P03AtanH5 q11EdgeS001G001082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1b9fe8d81ddc92f7 : q11EdgeS001G001082P03AtanH4 = N3.frac (13279939053591391882737407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G001082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P03AtanH4_exact : hsum (-q11EdgeS001G001082P03AtanDown ^ 2) 4 2 = q11EdgeS001G001082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G001082P03AtanDown = N3.frac (45024637909) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45024637909 : Int) * (45024637909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2027218018836559892281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanDown) = N3.frac (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P03AtanDown ^ 2) = (q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanDown) := pow_two q11EdgeS001G001082P03AtanDown
  have hBridge8 : (q11EdgeS001G001082P03AtanDown ^ 2) = N3.frac (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P03AtanDown ^ 2)) = N3.frac (-2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P03AtanH4 = N3.frac (13279939053591391882737407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b9fe8d81ddc92f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2027218018836559892281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2027218018836559892281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P03AtanDown ^ 2)) * q11EdgeS001G001082P03AtanH5) = N3.frac (-2027218018836559892281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2027218018836559892281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13279939053591391882737407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082P03AtanDown ^ 2)) * q11EdgeS001G001082P03AtanH5)) = N3.frac (13279939053591391882737407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13279939053591391882737407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13279939053591391882737407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082P03AtanDown ^ 2)) * q11EdgeS001G001082P03AtanH5)) = q11EdgeS001G001082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P03AtanDown ^ 2) 4 1 q11EdgeS001G001082P03AtanH5 q11EdgeS001G001082P03AtanH4 q11EdgeS001G001082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_37b9aa117cb4a4a4 : q11EdgeS001G001082P03AtanH3 = N3.frac (144500212773589946290834914317323742023054016967055) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G001082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P03AtanH3_exact : hsum (-q11EdgeS001G001082P03AtanDown ^ 2) 3 3 = q11EdgeS001G001082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G001082P03AtanDown = N3.frac (45024637909) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45024637909 : Int) * (45024637909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2027218018836559892281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanDown) = N3.frac (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P03AtanDown ^ 2) = (q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanDown) := pow_two q11EdgeS001G001082P03AtanDown
  have hBridge8 : (q11EdgeS001G001082P03AtanDown ^ 2) = N3.frac (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P03AtanDown ^ 2)) = N3.frac (-2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P03AtanH3 = N3.frac (144500212773589946290834914317323742023054016967055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_37b9aa117cb4a4a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P03AtanH4 = N3.frac (13279939053591391882737407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b9fe8d81ddc92f7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2027218018836559892281 : Int) * (13279939053591391882737407 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-26921331738491801618554874512610988983329255367 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P03AtanDown ^ 2)) * q11EdgeS001G001082P03AtanH4) = N3.frac (-26921331738491801618554874512610988983329255367) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-26921331738491801618554874512610988983329255367 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144500212773589946290834914317323742023054016967055 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082P03AtanDown ^ 2)) * q11EdgeS001G001082P03AtanH4)) = N3.frac (144500212773589946290834914317323742023054016967055) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144500212773589946290834914317323742023054016967055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144500212773589946290834914317323742023054016967055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082P03AtanDown ^ 2)) * q11EdgeS001G001082P03AtanH4)) = q11EdgeS001G001082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P03AtanDown ^ 2) 3 2 q11EdgeS001G001082P03AtanH4 q11EdgeS001G001082P03AtanH3 q11EdgeS001G001082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6fe4b9e41ca9a6e5 : q11EdgeS001G001082P03AtanH2 = N3.frac (1222960348716118648520740724053451080014510475090494430429025128110156492493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G001082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P03AtanH2_exact : hsum (-q11EdgeS001G001082P03AtanDown ^ 2) 2 4 = q11EdgeS001G001082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G001082P03AtanDown = N3.frac (45024637909) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45024637909 : Int) * (45024637909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2027218018836559892281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanDown) = N3.frac (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P03AtanDown ^ 2) = (q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanDown) := pow_two q11EdgeS001G001082P03AtanDown
  have hBridge8 : (q11EdgeS001G001082P03AtanDown ^ 2) = N3.frac (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P03AtanDown ^ 2)) = N3.frac (-2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P03AtanH2 = N3.frac (1222960348716118648520740724053451080014510475090494430429025128110156492493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6fe4b9e41ca9a6e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P03AtanH3 = N3.frac (144500212773589946290834914317323742023054016967055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_37b9aa117cb4a4a4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2027218018836559892281 : Int) * (144500212773589946290834914317323742023054016967055 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-292933435060338376096888792278290290787173088861901509849593877125802455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P03AtanDown ^ 2)) * q11EdgeS001G001082P03AtanH3) = N3.frac (-292933435060338376096888792278290290787173088861901509849593877125802455) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-292933435060338376096888792278290290787173088861901509849593877125802455 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222960348716118648520740724053451080014510475090494430429025128110156492493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082P03AtanDown ^ 2)) * q11EdgeS001G001082P03AtanH3)) = N3.frac (1222960348716118648520740724053451080014510475090494430429025128110156492493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222960348716118648520740724053451080014510475090494430429025128110156492493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222960348716118648520740724053451080014510475090494430429025128110156492493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082P03AtanDown ^ 2)) * q11EdgeS001G001082P03AtanH3)) = q11EdgeS001G001082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P03AtanDown ^ 2) 2 3 q11EdgeS001G001082P03AtanH3 q11EdgeS001G001082P03AtanH2 q11EdgeS001G001082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a1445e7cfc63115c : q11EdgeS001G001082P03AtanH1 = N3.frac (2464585819233411186697357125570070244181528263004197516803980039670337380036470669197185213546598747) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G001082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P03AtanH1_exact : hsum (-q11EdgeS001G001082P03AtanDown ^ 2) 1 5 = q11EdgeS001G001082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G001082P03AtanDown = N3.frac (45024637909) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45024637909 : Int) * (45024637909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2027218018836559892281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanDown) = N3.frac (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P03AtanDown ^ 2) = (q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanDown) := pow_two q11EdgeS001G001082P03AtanDown
  have hBridge8 : (q11EdgeS001G001082P03AtanDown ^ 2) = N3.frac (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P03AtanDown ^ 2)) = N3.frac (-2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P03AtanH1 = N3.frac (2464585819233411186697357125570070244181528263004197516803980039670337380036470669197185213546598747) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a1445e7cfc63115c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P03AtanH2 = N3.frac (1222960348716118648520740724053451080014510475090494430429025128110156492493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6fe4b9e41ca9a6e5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2027218018836559892281 : Int) * (1222960348716118648520740724053451080014510475090494430429025128110156492493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2479207255239958468892945055762448184595460317736432484853017364326403240169166079335996865146533 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P03AtanDown ^ 2)) * q11EdgeS001G001082P03AtanH2) = N3.frac (-2479207255239958468892945055762448184595460317736432484853017364326403240169166079335996865146533) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2479207255239958468892945055762448184595460317736432484853017364326403240169166079335996865146533 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464585819233411186697357125570070244181528263004197516803980039670337380036470669197185213546598747 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082P03AtanDown ^ 2)) * q11EdgeS001G001082P03AtanH2)) = N3.frac (2464585819233411186697357125570070244181528263004197516803980039670337380036470669197185213546598747) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464585819233411186697357125570070244181528263004197516803980039670337380036470669197185213546598747 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464585819233411186697357125570070244181528263004197516803980039670337380036470669197185213546598747 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082P03AtanDown ^ 2)) * q11EdgeS001G001082P03AtanH2)) = q11EdgeS001G001082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P03AtanDown ^ 2) 1 4 q11EdgeS001G001082P03AtanH2 q11EdgeS001G001082P03AtanH1 q11EdgeS001G001082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_11d271b5ae179a70 : q11EdgeS001G001082P03AtanH0 = N3.frac (8942499574789419227405029104112160088174785832641531017291830035790703562342027201008601859993017730015876918809805814975933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G001082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P03AtanH0_exact : hsum (-q11EdgeS001G001082P03AtanDown ^ 2) 0 6 = q11EdgeS001G001082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G001082P03AtanDown = N3.frac (45024637909) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45024637909 : Int) * (45024637909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2027218018836559892281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanDown) = N3.frac (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P03AtanDown ^ 2) = (q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanDown) := pow_two q11EdgeS001G001082P03AtanDown
  have hBridge8 : (q11EdgeS001G001082P03AtanDown ^ 2) = N3.frac (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P03AtanDown ^ 2)) = N3.frac (-2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P03AtanH0 = N3.frac (8942499574789419227405029104112160088174785832641531017291830035790703562342027201008601859993017730015876918809805814975933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_11d271b5ae179a70
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P03AtanH1 = N3.frac (2464585819233411186697357125570070244181528263004197516803980039670337380036470669197185213546598747) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a1445e7cfc63115c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2027218018836559892281 : Int) * (2464585819233411186697357125570070244181528263004197516803980039670337380036470669197185213546598747 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4996252781719035752730826878276056377644739511728454666404634622640447946327538383119289122659855909527572075764249571907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P03AtanDown ^ 2)) * q11EdgeS001G001082P03AtanH1) = N3.frac (-4996252781719035752730826878276056377644739511728454666404634622640447946327538383119289122659855909527572075764249571907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4996252781719035752730826878276056377644739511728454666404634622640447946327538383119289122659855909527572075764249571907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942499574789419227405029104112160088174785832641531017291830035790703562342027201008601859993017730015876918809805814975933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082P03AtanDown ^ 2)) * q11EdgeS001G001082P03AtanH1)) = N3.frac (8942499574789419227405029104112160088174785832641531017291830035790703562342027201008601859993017730015876918809805814975933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942499574789419227405029104112160088174785832641531017291830035790703562342027201008601859993017730015876918809805814975933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942499574789419227405029104112160088174785832641531017291830035790703562342027201008601859993017730015876918809805814975933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082P03AtanDown ^ 2)) * q11EdgeS001G001082P03AtanH1)) = q11EdgeS001G001082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P03AtanDown ^ 2) 0 5 q11EdgeS001G001082P03AtanH1 q11EdgeS001G001082P03AtanH0 q11EdgeS001G001082P03AtanH1_exact hBridge33
theorem q11EdgeS001G001082P03AtanP0_exact : (q11EdgeS001G001082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G001082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G001082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_acef011af90dd547 : q11EdgeS001G001082P03AtanP1 = N3.frac (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G001082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P03AtanP1_exact : (q11EdgeS001G001082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G001082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G001082P03AtanP1 = N3.frac (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_acef011af90dd547
  have hBridge2 : q11EdgeS001G001082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082P03AtanDown = N3.frac (45024637909) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45024637909 : Int) * (45024637909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2027218018836559892281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanDown) = N3.frac (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P03AtanDown ^ 2) = (q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanDown) := pow_two q11EdgeS001G001082P03AtanDown
  have hBridge10 : (q11EdgeS001G001082P03AtanDown ^ 2) = N3.frac (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2027218018836559892281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2027218018836559892281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P03AtanP0 * (q11EdgeS001G001082P03AtanDown ^ 2)) = N3.frac (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2027218018836559892281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2027218018836559892281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P03AtanP0 * (q11EdgeS001G001082P03AtanDown ^ 2)) = q11EdgeS001G001082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P03AtanDown ^ 2) 0 q11EdgeS001G001082P03AtanP0 q11EdgeS001G001082P03AtanP1 q11EdgeS001G001082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bfd0d2d53baaee04 : q11EdgeS001G001082P03AtanP2 = N3.frac (4109612895895626898236197091489198323382961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G001082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P03AtanP2_exact : (q11EdgeS001G001082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G001082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G001082P03AtanP2 = N3.frac (4109612895895626898236197091489198323382961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bfd0d2d53baaee04
  have hBridge2 : q11EdgeS001G001082P03AtanP1 = N3.frac (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_acef011af90dd547
  have hBridge3 : q11EdgeS001G001082P03AtanDown = N3.frac (45024637909) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45024637909 : Int) * (45024637909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2027218018836559892281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanDown) = N3.frac (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P03AtanDown ^ 2) = (q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanDown) := pow_two q11EdgeS001G001082P03AtanDown
  have hBridge10 : (q11EdgeS001G001082P03AtanDown ^ 2) = N3.frac (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2027218018836559892281 : Int) * (2027218018836559892281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4109612895895626898236197091489198323382961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P03AtanP1 * (q11EdgeS001G001082P03AtanDown ^ 2)) = N3.frac (4109612895895626898236197091489198323382961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4109612895895626898236197091489198323382961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4109612895895626898236197091489198323382961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P03AtanP1 * (q11EdgeS001G001082P03AtanDown ^ 2)) = q11EdgeS001G001082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P03AtanDown ^ 2) 1 q11EdgeS001G001082P03AtanP1 q11EdgeS001G001082P03AtanP2 q11EdgeS001G001082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e39b84856de6bc9e : q11EdgeS001G001082P03AtanP3 = N3.frac (8331081313002710417016925268673536481288618504675593657670824041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G001082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P03AtanP3_exact : (q11EdgeS001G001082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G001082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G001082P03AtanP3 = N3.frac (8331081313002710417016925268673536481288618504675593657670824041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e39b84856de6bc9e
  have hBridge2 : q11EdgeS001G001082P03AtanP2 = N3.frac (4109612895895626898236197091489198323382961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bfd0d2d53baaee04
  have hBridge3 : q11EdgeS001G001082P03AtanDown = N3.frac (45024637909) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45024637909 : Int) * (45024637909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2027218018836559892281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanDown) = N3.frac (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P03AtanDown ^ 2) = (q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanDown) := pow_two q11EdgeS001G001082P03AtanDown
  have hBridge10 : (q11EdgeS001G001082P03AtanDown ^ 2) = N3.frac (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4109612895895626898236197091489198323382961 : Int) * (2027218018836559892281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (8331081313002710417016925268673536481288618504675593657670824041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P03AtanP2 * (q11EdgeS001G001082P03AtanDown ^ 2)) = N3.frac (8331081313002710417016925268673536481288618504675593657670824041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8331081313002710417016925268673536481288618504675593657670824041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (8331081313002710417016925268673536481288618504675593657670824041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P03AtanP2 * (q11EdgeS001G001082P03AtanDown ^ 2)) = q11EdgeS001G001082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P03AtanDown ^ 2) 2 q11EdgeS001G001082P03AtanP2 q11EdgeS001G001082P03AtanP3 q11EdgeS001G001082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4750eb908d4edf42 : q11EdgeS001G001082P03AtanP4 = N3.frac (16888918154111640726002804186735199706763967953548711176019536333933602087095465127521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G001082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P03AtanP4_exact : (q11EdgeS001G001082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G001082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G001082P03AtanP4 = N3.frac (16888918154111640726002804186735199706763967953548711176019536333933602087095465127521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4750eb908d4edf42
  have hBridge2 : q11EdgeS001G001082P03AtanP3 = N3.frac (8331081313002710417016925268673536481288618504675593657670824041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e39b84856de6bc9e
  have hBridge3 : q11EdgeS001G001082P03AtanDown = N3.frac (45024637909) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45024637909 : Int) * (45024637909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2027218018836559892281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanDown) = N3.frac (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P03AtanDown ^ 2) = (q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanDown) := pow_two q11EdgeS001G001082P03AtanDown
  have hBridge10 : (q11EdgeS001G001082P03AtanDown ^ 2) = N3.frac (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8331081313002710417016925268673536481288618504675593657670824041 : Int) * (2027218018836559892281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (16888918154111640726002804186735199706763967953548711176019536333933602087095465127521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P03AtanP3 * (q11EdgeS001G001082P03AtanDown ^ 2)) = N3.frac (16888918154111640726002804186735199706763967953548711176019536333933602087095465127521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16888918154111640726002804186735199706763967953548711176019536333933602087095465127521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (16888918154111640726002804186735199706763967953548711176019536333933602087095465127521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P03AtanP3 * (q11EdgeS001G001082P03AtanDown ^ 2)) = q11EdgeS001G001082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P03AtanDown ^ 2) 3 q11EdgeS001G001082P03AtanP3 q11EdgeS001G001082P03AtanP4 q11EdgeS001G001082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b30efcd0bb8b6535 : q11EdgeS001G001082P03AtanP5 = N3.frac (34237519200671010415041745288868511946539366784370022155017619409253147112469391999588137960620559688565401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G001082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P03AtanP5_exact : (q11EdgeS001G001082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G001082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G001082P03AtanP5 = N3.frac (34237519200671010415041745288868511946539366784370022155017619409253147112469391999588137960620559688565401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b30efcd0bb8b6535
  have hBridge2 : q11EdgeS001G001082P03AtanP4 = N3.frac (16888918154111640726002804186735199706763967953548711176019536333933602087095465127521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4750eb908d4edf42
  have hBridge3 : q11EdgeS001G001082P03AtanDown = N3.frac (45024637909) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45024637909 : Int) * (45024637909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2027218018836559892281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanDown) = N3.frac (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P03AtanDown ^ 2) = (q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanDown) := pow_two q11EdgeS001G001082P03AtanDown
  have hBridge10 : (q11EdgeS001G001082P03AtanDown ^ 2) = N3.frac (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16888918154111640726002804186735199706763967953548711176019536333933602087095465127521 : Int) * (2027218018836559892281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (34237519200671010415041745288868511946539366784370022155017619409253147112469391999588137960620559688565401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P03AtanP4 * (q11EdgeS001G001082P03AtanDown ^ 2)) = N3.frac (34237519200671010415041745288868511946539366784370022155017619409253147112469391999588137960620559688565401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34237519200671010415041745288868511946539366784370022155017619409253147112469391999588137960620559688565401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (34237519200671010415041745288868511946539366784370022155017619409253147112469391999588137960620559688565401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P03AtanP4 * (q11EdgeS001G001082P03AtanDown ^ 2)) = q11EdgeS001G001082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P03AtanDown ^ 2) 4 q11EdgeS001G001082P03AtanP4 q11EdgeS001G001082P03AtanP5 q11EdgeS001G001082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fcb383ca6b6bf22e : q11EdgeS001G001082P03AtanP6 = N3.frac (69406915843862965378120293967487613791846938673955363999569442262351618926264491538137762615924788950606351911575420767983569681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G001082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P03AtanP6_exact : (q11EdgeS001G001082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G001082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G001082P03AtanP6 = N3.frac (69406915843862965378120293967487613791846938673955363999569442262351618926264491538137762615924788950606351911575420767983569681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fcb383ca6b6bf22e
  have hBridge2 : q11EdgeS001G001082P03AtanP5 = N3.frac (34237519200671010415041745288868511946539366784370022155017619409253147112469391999588137960620559688565401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b30efcd0bb8b6535
  have hBridge3 : q11EdgeS001G001082P03AtanDown = N3.frac (45024637909) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45024637909 : Int) * (45024637909 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2027218018836559892281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanDown) = N3.frac (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P03AtanDown ^ 2) = (q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanDown) := pow_two q11EdgeS001G001082P03AtanDown
  have hBridge10 : (q11EdgeS001G001082P03AtanDown ^ 2) = N3.frac (2027218018836559892281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34237519200671010415041745288868511946539366784370022155017619409253147112469391999588137960620559688565401 : Int) * (2027218018836559892281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (69406915843862965378120293967487613791846938673955363999569442262351618926264491538137762615924788950606351911575420767983569681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P03AtanP5 * (q11EdgeS001G001082P03AtanDown ^ 2)) = N3.frac (69406915843862965378120293967487613791846938673955363999569442262351618926264491538137762615924788950606351911575420767983569681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69406915843862965378120293967487613791846938673955363999569442262351618926264491538137762615924788950606351911575420767983569681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (69406915843862965378120293967487613791846938673955363999569442262351618926264491538137762615924788950606351911575420767983569681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P03AtanP5 * (q11EdgeS001G001082P03AtanDown ^ 2)) = q11EdgeS001G001082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P03AtanDown ^ 2) 5 q11EdgeS001G001082P03AtanP5 q11EdgeS001G001082P03AtanP6 q11EdgeS001G001082P03AtanP5_exact hBridge19
def q11EdgeS001G001082P03AtanSeries : QI := ⟨((6327791524848018331313960051830448941097691915457198780208620596067729917125137503136393129658553740160128001329147824080367400498337006487434152950736682054451 : Rat) / (45045 * 2 ^ 520)), ((6327791524988637516419341213848063796350270774729858511427940588862814931630195989572331007232292931750348272944015327763316071868467669903765643654047287643341 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G001082P03AtanShifted : QI := ⟨((6327791524848018331313960051830448941097691915457198780208620596067729917125137503136393129658553740160128001329147824080367400498337006487434152950736682054451 : Rat) / (45045 * 2 ^ 520)), ((6327791524988637516419341213848063796350270774729858511427940588862814931630195989572331007232292931750348272944015327763316071868467669903765643654047287643341 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G001082P03AtanPositive : QI := ⟨((4511581550553003364029197965726429304645196888890933603519619976441723768597289680696199129007745320567600023689865736684411793259250121056217704857033427220509480131731936807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4511581550555685462148522519950807378180753265596279007665796777656561281470376467018477530560214721617402270148851171307278031895967036216244958781916863349893206113652812249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G001082P03AtanValue : QI := ⟨((1682109329881 : Rat) / 1099511627776), ((1682109329883 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f6be83ae55d10238 : q11EdgeS001G001082P03AtanSeries.lo = N3.frac (6327791524848018331313960051830448941097691915457198780208620596067729917125137503136393129658553740160128001329147824080367400498337006487434152950736682054451) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_95cd361e6a1d7227 : q11EdgeS001G001082P03AtanSeries.hi = N3.frac (6327791524988637516419341213848063796350270774729858511427940588862814931630195989572331007232292931750348272944015327763316071868467669903765643654047287643341) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P03AtanSeries_exact : atser q11EdgeS001G001082P03AtanRatio = q11EdgeS001G001082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G001082P03AtanRatio q11EdgeS001G001082P03AtanDown q11EdgeS001G001082P03AtanUp q11EdgeS001G001082P03AtanH0 q11EdgeS001G001082P03AtanP6 q11EdgeS001G001082P03AtanSeries
    q11EdgeS001G001082P03AtanDown_exact q11EdgeS001G001082P03AtanUp_exact q11EdgeS001G001082P03AtanH0_exact q11EdgeS001G001082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P03AtanDown = N3.frac (45024637909) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G001082P03AtanUp = N3.frac (22512318955) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G001082P03AtanH0 = N3.frac (8942499574789419227405029104112160088174785832641531017291830035790703562342027201008601859993017730015876918809805814975933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_11d271b5ae179a70
  have hBridge7 : q11EdgeS001G001082P03AtanP6 = N3.frac (69406915843862965378120293967487613791846938673955363999569442262351618926264491538137762615924788950606351911575420767983569681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fcb383ca6b6bf22e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (45024637909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45024637909 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G001082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (45024637909 : Int) * (8942499574789419227405029104112160088174785832641531017291830035790703562342027201008601859993017730015876918809805814975933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (402632805356280065638313965098256670893911244818308007048957065145446938402806182738441058340529536562181979090522098057894032874444097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanH0) = N3.frac (402632805356280065638313965098256670893911244818308007048957065145446938402806182738441058340529536562181979090522098057894032874444097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (45024637909 : Int) * (69406915843862965378120293967487613791846938673955363999569442262351618926264491538137762615924788950606351911575420767983569681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3125021254250365195964869506930766829420342910144968872908908169763463424995010101468647225941410259678295080814113305822778924948295637029 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanP6) = N3.frac (3125021254250365195964869506930766829420342910144968872908908169763463424995010101468647225941410259678295080814113305822778924948295637029) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3125021254250365195964869506930766829420342910144968872908908169763463424995010101468647225941410259678295080814113305822778924948295637029 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3125021254250365195964869506930766829420342910144968872908908169763463424995010101468647225941410259678295080814113305822778924948295637029 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanP6) / (13 : Rat)) = N3.frac (3125021254250365195964869506930766829420342910144968872908908169763463424995010101468647225941410259678295080814113305822778924948295637029) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((402632805356280065638313965098256670893911244818308007048957065145446938402806182738441058340529536562181979090522098057894032874444097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3125021254250365195964869506930766829420342910144968872908908169763463424995010101468647225941410259678295080814113305822778924948295637029 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6327791524848018331313960051830448941097691915457198780208620596067729917125137503136393129658553740160128001329147824080367400498337006487434152950736682054451 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanH0) - ((q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanP6) / (13 : Rat))) = N3.frac (6327791524848018331313960051830448941097691915457198780208620596067729917125137503136393129658553740160128001329147824080367400498337006487434152950736682054451) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((402632805356280065638313965098256670893911244818308007048957065145446938402806182738441058340529536562181979090522098057894032874444097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3125021254250365195964869506930766829420342910144968872908908169763463424995010101468647225941410259678295080814113305822778924948295637029 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6327791524848018352970357343785479749134237598487412908091596963372364206383871119597194664873973743337853277103120923650952310540142215839292102842425446665421 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanH0) + ((q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanP6) / (13 : Rat))) = N3.frac (6327791524848018352970357343785479749134237598487412908091596963372364206383871119597194664873973743337853277103120923650952310540142215839292102842425446665421) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((22512318955 : Int) * 1099511627776 - (45024637909 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G001082P03AtanUp - q11EdgeS001G001082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6327791524848018352970357343785479749134237598487412908091596963372364206383871119597194664873973743337853277103120923650952310540142215839292102842425446665421 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6327791524988637516419341213848063796350270774729858511427940588862814931630195989572331007232292931750348272944015327763316071868467669903765643654047287643341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanH0) + ((q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G001082P03AtanUp - q11EdgeS001G001082P03AtanDown)) = N3.frac (6327791524988637516419341213848063796350270774729858511427940588862814931630195989572331007232292931750348272944015327763316071868467669903765643654047287643341) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G001082P03AtanSeries.lo = N3.frac (6327791524848018331313960051830448941097691915457198780208620596067729917125137503136393129658553740160128001329147824080367400498337006487434152950736682054451) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6be83ae55d10238
  have hBridge52 : q11EdgeS001G001082P03AtanSeries.hi = N3.frac (6327791524988637516419341213848063796350270774729858511427940588862814931630195989572331007232292931750348272944015327763316071868467669903765643654047287643341) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95cd361e6a1d7227
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6327791524848018331313960051830448941097691915457198780208620596067729917125137503136393129658553740160128001329147824080367400498337006487434152950736682054451 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6327791524848018331313960051830448941097691915457198780208620596067729917125137503136393129658553740160128001329147824080367400498337006487434152950736682054451 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanH0) - ((q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanP6) / (13 : Rat))) = q11EdgeS001G001082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6327791524988637516419341213848063796350270774729858511427940588862814931630195989572331007232292931750348272944015327763316071868467669903765643654047287643341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6327791524988637516419341213848063796350270774729858511427940588862814931630195989572331007232292931750348272944015327763316071868467669903765643654047287643341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanH0) + ((q11EdgeS001G001082P03AtanDown * q11EdgeS001G001082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G001082P03AtanUp - q11EdgeS001G001082P03AtanDown)) = q11EdgeS001G001082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_718fea36d16e81d4 : q11EdgeS001G001082P03AtanShifted.lo = N3.frac (6327791524848018331313960051830448941097691915457198780208620596067729917125137503136393129658553740160128001329147824080367400498337006487434152950736682054451) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_51ac6e363088d59f : q11EdgeS001G001082P03AtanShifted.hi = N3.frac (6327791524988637516419341213848063796350270774729858511427940588862814931630195989572331007232292931750348272944015327763316071868467669903765643654047287643341) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P03AtanShifted_exact : atanS q11EdgeS001G001082P03AtanReduced = q11EdgeS001G001082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G001082P03AtanReduced q11EdgeS001G001082P03AtanRatio q11EdgeS001G001082P03AtanIndex q11EdgeS001G001082P03AtanSeries q11EdgeS001G001082P03AtanShifted
    q11EdgeS001G001082P03AtanIndex_exact q11EdgeS001G001082P03AtanRatio_exact q11EdgeS001G001082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P03AtanSeries.lo = N3.frac (6327791524848018331313960051830448941097691915457198780208620596067729917125137503136393129658553740160128001329147824080367400498337006487434152950736682054451) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f6be83ae55d10238
  have hBridge5 : q11EdgeS001G001082P03AtanSeries.hi = N3.frac (6327791524988637516419341213848063796350270774729858511427940588862814931630195989572331007232292931750348272944015327763316071868467669903765643654047287643341) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95cd361e6a1d7227
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6327791524848018331313960051830448941097691915457198780208620596067729917125137503136393129658553740160128001329147824080367400498337006487434152950736682054451 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6327791524848018331313960051830448941097691915457198780208620596067729917125137503136393129658553740160128001329147824080367400498337006487434152950736682054451 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G001082P03AtanSeries.lo) = N3.frac (6327791524848018331313960051830448941097691915457198780208620596067729917125137503136393129658553740160128001329147824080367400498337006487434152950736682054451) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6327791524988637516419341213848063796350270774729858511427940588862814931630195989572331007232292931750348272944015327763316071868467669903765643654047287643341 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6327791524988637516419341213848063796350270774729858511427940588862814931630195989572331007232292931750348272944015327763316071868467669903765643654047287643341 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G001082P03AtanSeries.hi) = N3.frac (6327791524988637516419341213848063796350270774729858511427940588862814931630195989572331007232292931750348272944015327763316071868467669903765643654047287643341) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G001082P03AtanShifted.lo = N3.frac (6327791524848018331313960051830448941097691915457198780208620596067729917125137503136393129658553740160128001329147824080367400498337006487434152950736682054451) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_718fea36d16e81d4
  have hBridge17 : q11EdgeS001G001082P03AtanShifted.hi = N3.frac (6327791524988637516419341213848063796350270774729858511427940588862814931630195989572331007232292931750348272944015327763316071868467669903765643654047287643341) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51ac6e363088d59f
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6327791524848018331313960051830448941097691915457198780208620596067729917125137503136393129658553740160128001329147824080367400498337006487434152950736682054451 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6327791524848018331313960051830448941097691915457198780208620596067729917125137503136393129658553740160128001329147824080367400498337006487434152950736682054451 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G001082P03AtanSeries.lo) = q11EdgeS001G001082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6327791524988637516419341213848063796350270774729858511427940588862814931630195989572331007232292931750348272944015327763316071868467669903765643654047287643341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6327791524988637516419341213848063796350270774729858511427940588862814931630195989572331007232292931750348272944015327763316071868467669903765643654047287643341 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G001082P03AtanSeries.hi) = q11EdgeS001G001082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G001082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a62e82bfbb34bd3c : q11EdgeS001G001082P03AtanPositive.lo = N3.frac (4511581550553003364029197965726429304645196888890933603519619976441723768597289680696199129007745320567600023689865736684411793259250121056217704857033427220509480131731936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0cb327e2ad93c2b5 : q11EdgeS001G001082P03AtanPositive.hi = N3.frac (4511581550555685462148522519950807378180753265596279007665796777656561281470376467018477530560214721617402270148851171307278031895967036216244958781916863349893206113652812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P03AtanPositive_exact : atanP q11EdgeS001G001082P03AtanMagnitude = q11EdgeS001G001082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G001082P03AtanMagnitude q11EdgeS001G001082P03AtanReduced q11EdgeS001G001082P03AtanShifted q11EdgeS001G001082P03AtanPositive
    q11EdgeS001G001082P03AtanReduced_exact q11EdgeS001G001082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P03AtanMagnitude = N3.frac (89030703559773201471) (3645777897500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3645777897500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3645777897499999999 rfl
  have hInt7 : (1 : Int) * 3645777897500000000 < (89030703559773201471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85384925662273201470 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G001082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G001082P03AtanShifted.lo = N3.frac (6327791524848018331313960051830448941097691915457198780208620596067729917125137503136393129658553740160128001329147824080367400498337006487434152950736682054451) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_718fea36d16e81d4
  have hBridge24 : q11EdgeS001G001082P03AtanShifted.hi = N3.frac (6327791524988637516419341213848063796350270774729858511427940588862814931630195989572331007232292931750348272944015327763316071868467669903765643654047287643341) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51ac6e363088d59f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6327791524988637516419341213848063796350270774729858511427940588862814931630195989572331007232292931750348272944015327763316071868467669903765643654047287643341 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4511581550553003364029197965726429304645196888890933603519619976441723768597289680696199129007745320567600023689865736684411793259250121056217704857033427220509480131731936807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082P03AtanShifted.hi) = N3.frac (4511581550553003364029197965726429304645196888890933603519619976441723768597289680696199129007745320567600023689865736684411793259250121056217704857033427220509480131731936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6327791524848018331313960051830448941097691915457198780208620596067729917125137503136393129658553740160128001329147824080367400498337006487434152950736682054451 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4511581550555685462148522519950807378180753265596279007665796777656561281470376467018477530560214721617402270148851171307278031895967036216244958781916863349893206113652812249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082P03AtanShifted.lo) = N3.frac (4511581550555685462148522519950807378180753265596279007665796777656561281470376467018477530560214721617402270148851171307278031895967036216244958781916863349893206113652812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G001082P03AtanPositive.lo = N3.frac (4511581550553003364029197965726429304645196888890933603519619976441723768597289680696199129007745320567600023689865736684411793259250121056217704857033427220509480131731936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a62e82bfbb34bd3c
  have hBridge46 : q11EdgeS001G001082P03AtanPositive.hi = N3.frac (4511581550555685462148522519950807378180753265596279007665796777656561281470376467018477530560214721617402270148851171307278031895967036216244958781916863349893206113652812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0cb327e2ad93c2b5
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4511581550553003364029197965726429304645196888890933603519619976441723768597289680696199129007745320567600023689865736684411793259250121056217704857033427220509480131731936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4511581550553003364029197965726429304645196888890933603519619976441723768597289680696199129007745320567600023689865736684411793259250121056217704857033427220509480131731936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082P03AtanShifted.hi) = q11EdgeS001G001082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4511581550555685462148522519950807378180753265596279007665796777656561281470376467018477530560214721617402270148851171307278031895967036216244958781916863349893206113652812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4511581550555685462148522519950807378180753265596279007665796777656561281470376467018477530560214721617402270148851171307278031895967036216244958781916863349893206113652812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082P03AtanShifted.lo) = q11EdgeS001G001082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G001082P03AtanValue_exact : atanI q11EdgeS001G001082P03AtanArgument = q11EdgeS001G001082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G001082P03AtanArgument q11EdgeS001G001082P03AtanMagnitude q11EdgeS001G001082P03AtanPositive q11EdgeS001G001082P03AtanValue
    q11EdgeS001G001082P03AtanMagnitude_exact q11EdgeS001G001082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P03AtanArgument = N3.frac (89030703559773201471) (3645777897500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3645777897500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3645777897499999999 rfl
  have hInt7 : (0 : Int) * 3645777897500000000 ≤ (89030703559773201471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89030703559773201471 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G001082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082P03AtanPositive.lo = N3.frac (4511581550553003364029197965726429304645196888890933603519619976441723768597289680696199129007745320567600023689865736684411793259250121056217704857033427220509480131731936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a62e82bfbb34bd3c
  have hBridge10 : q11EdgeS001G001082P03AtanPositive.hi = N3.frac (4511581550555685462148522519950807378180753265596279007665796777656561281470376467018477530560214721617402270148851171307278031895967036216244958781916863349893206113652812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0cb327e2ad93c2b5
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1682109329881 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4511581550553003364029197965726429304645196888890933603519619976441723768597289680696199129007745320567600023689865736684411793259250121056217704857033427220509480131731936807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 759931772082011225202611960161610898462809484875056537862069071538421452205188739247168852471472191443368213616516213798333173249228569436534484891125561280112748749737951232 rfl
  have hInt13 : (4511581550553003364029197965726429304645196888890933603519619976441723768597289680696199129007745320567600023689865736684411793259250121056217704857033427220509480131731936807 : Int) * 1099511627776 < ((1682109329881 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2189065826571622985492270637710373177769163334405140530983428121979385484975782567247169173704934863733865600114002654173870653172959581165209185614143277119887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G001082P03AtanPositive.lo) = N3.frac (1682109329881) 1099511627776 := root129_rdn_cert (1682109329881 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1682109329883 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4511581550555685462148522519950807378180753265596279007665796777656561281470376467018477530560214721617402270148851171307278031895967036216244958781916863349893206113652812249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 759932242461865911399242136612245987341809898678293619831339940455621445949235256755827446994896383286741643548484059997207854941897910306662504064686220985878453218101428223 rfl
  have hInt17 : (4511581550555685462148522519950807378180753265596279007665796777656561281470376467018477530560214721617402270148851171307278031895967036216244958781916863349893206113652812249 : Int) * 1099511627776 ≤ (1682109329883 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2189065356191768299295640461259738088890162920601903449014157253062185491231736049738510579181510671890492170182034807974995971480290240295081166440582617414121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G001082P03AtanPositive.hi) = N3.frac (1682109329883) 1099511627776 := root129_rup_cert (1682109329883 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G001082P03AtanValue.lo = N3.frac (1682109329881) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G001082P03AtanValue.hi = N3.frac (1682109329883) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1682109329881 : Int) * 1099511627776 = (1682109329881 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G001082P03AtanPositive.lo) = q11EdgeS001G001082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1682109329883 : Int) * 1099511627776 = (1682109329883 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G001082P03AtanPositive.hi) = q11EdgeS001G001082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G001082P03 : EV := ⟨⟨((-352605205169 : Rat) / 549755813888), ((-176302602583 : Rat) / 274877906944)⟩, ⟨((317089641409 : Rat) / 549755813888), ((634179282821 : Rat) / 1099511627776)⟩, ⟨((1682109329881 : Rat) / 1099511627776), ((1682109329883 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G001082P03AtU_exact : edge q11EdgeS001G001082P03U q11EdgeS001G001082Y = q11EdgeS001G001082P03 := by
  refine q11Edge082_exact q11EdgeS001G001082P03U q11EdgeS001G001082Y q11EdgeS001G001082P03LogArgument q11EdgeS001G001082P03AtanArgument q11EdgeS001G001082P03LogValue q11EdgeS001G001082P03AtanValue q11EdgeS001G001082P03
    q11EdgeS001G001082P03LogArgument_exact q11EdgeS001G001082P03AtanArgument_exact q11EdgeS001G001082P03LogValue_exact q11EdgeS001G001082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P03U = N3.frac (89030703559773201471) (50050692002356551250) := rfl
  have hBridge5 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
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
  have hInt17 : 0 < (50050692002356551250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50050692002356551249 rfl
  have hInt18 : (0 : Int) * 50050692002356551250 ≤ (89030703559773201471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89030703559773201471 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G001082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40040553601885241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40040553601885240 rfl
  have hInt22 : (0 : Int) * 40040553601885241 ≤ (2916622318000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2916622318000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G001082P03LogValue.lo = N3.frac (317089641409) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G001082P03LogValue.hi = N3.frac (634179282821) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (317089641409 : Int) * (549755813888 : Int) = (317089641409 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P03LogValue.lo) = N3.frac (317089641409) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (634179282821 : Int) * (1099511627776 : Int) = (634179282821 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P03LogValue.hi) = N3.frac (634179282821) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G001082P03AtanValue.lo = N3.frac (1682109329881) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G001082P03AtanValue.hi = N3.frac (1682109329883) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((317089641409 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-232666172479 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P03LogValue.lo) - (1 : Rat)) = N3.frac (-232666172479) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50050692002356551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27515658917413138246412533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (89030703559773201471 : Int) * (-232666172479 : Int) * (27515658917413138246412533760000 : Int) = (-20714433030364910979573702516609 : Int) * 50050692002356551250 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P03LogValue.lo) - (1 : Rat))) = N3.frac (-20714433030364910979573702516609) (27515658917413138246412533760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2916622318000000 : Int) * (1682109329881 : Int) * (343945736467664228080156672 : Int) = (38328731350366788157484375 : Int) * 40040553601885241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G001082Y * q11EdgeS001G001082P03AtanValue.lo) = N3.frac (38328731350366788157484375) (343945736467664228080156672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27515658917413138246412533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27515658917413138246412533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-20714433030364910979573702516609 : Int) * 343945736467664228080156672 + (38328731350366788157484375 : Int) * 27515658917413138246412533760000) * (27515658917413138246412533760000 : Int) = (-17648134522335567926974952516609 : Int) * 27515658917413138246412533760000 * 343945736467664228080156672 := rfl
  have hBridge57 : ((q11EdgeS001G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P03AtanValue.lo)) = N3.frac (-17648134522335567926974952516609) (27515658917413138246412533760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((634179282821 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-465332344955 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P03LogValue.hi) - (1 : Rat)) = N3.frac (-465332344955) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50050692002356551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (14238374601507445405646848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (89030703559773201471 : Int) * (-465332344955 : Int) * (14238374601507445405646848000 : Int) = (-10718982163121016778387602957 : Int) * 50050692002356551250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P03LogValue.hi) - (1 : Rat))) = N3.frac (-10718982163121016778387602957) (14238374601507445405646848000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2916622318000000 : Int) * (1682109329883 : Int) * (343945736467664228080156672 : Int) = (38328731350412360381203125 : Int) * 40040553601885241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G001082Y * q11EdgeS001G001082P03AtanValue.hi) = N3.frac (38328731350412360381203125) (343945736467664228080156672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (14238374601507445405646848000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11006263566965255298565013504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10718982163121016778387602957 : Int) * 343945736467664228080156672 + (38328731350412360381203125 : Int) * 14238374601507445405646848000) * (11006263566965255298565013504000 : Int) = (-7059253808879350437495117085761 : Int) * 14238374601507445405646848000 * 343945736467664228080156672 := rfl
  have hBridge77 : ((q11EdgeS001G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P03AtanValue.hi)) = N3.frac (-7059253808879350437495117085761) (11006263566965255298565013504000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27515658917413138246412533760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-705210410338 : Int) * 27515658917413138246412533760000 ≤ (-17648134522335567926974952516609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6367555535256748198808745148416 rfl
  have hInt80 : (-17648134522335567926974952516609 : Int) * 1099511627776 < ((-705210410338 : Int)+1) * 27515658917413138246412533760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21148103382156390047603788611583 rfl
  have hBridge81 : (rdn ((q11EdgeS001G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P03AtanValue.lo))) = N3.frac (-705210410338) 1099511627776 := root129_rdn_cert (-705210410338 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11006263566965255298565013504000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-705210410332 : Int)-1) * 11006263566965255298565013504000 < (-7059253808879350437495117085761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7853310731341668216739635134463 rfl
  have hInt84 : (-7059253808879350437495117085761 : Int) * 1099511627776 ≤ (-705210410332 : Int) * 11006263566965255298565013504000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3152952835623587081825378369536 rfl
  have hBridge85 : (rup ((q11EdgeS001G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P03AtanValue.hi))) = N3.frac (-705210410332) 1099511627776 := root129_rup_cert (-705210410332 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G001082P03.g.lo = N3.frac (-352605205169) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-705210410338 : Int) * 549755813888 = (-352605205169 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P03AtanValue.lo))) = q11EdgeS001G001082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G001082P03.g.hi = N3.frac (-176302602583) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-705210410332 : Int) * 274877906944 = (-176302602583 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G001082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P03AtanValue.hi))) = q11EdgeS001G001082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G001082P03.l.lo = N3.frac (317089641409) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (317089641409 : Int) * 549755813888 = (317089641409 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P03LogValue.lo) = q11EdgeS001G001082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G001082P03.l.hi = N3.frac (634179282821) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (634179282821 : Int) * 1099511627776 = (634179282821 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P03LogValue.hi) = q11EdgeS001G001082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G001082P03.a.lo = N3.frac (1682109329881) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1682109329881 : Int) * 1099511627776 = (1682109329881 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G001082P03AtanValue.lo = q11EdgeS001G001082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G001082P03.a.hi = N3.frac (1682109329883) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1682109329883 : Int) * 1099511627776 = (1682109329883 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G001082P03AtanValue.hi = q11EdgeS001G001082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G001082P03_exact : edge (q11EdgeS001G001082X - pinnedEdge 3) q11EdgeS001G001082Y = q11EdgeS001G001082P03 := by
  rw [q11EdgeS001G001082P03U_exact]
  exact q11EdgeS001G001082P03AtU_exact

end Li2Lean.P0.Q11Data
end
