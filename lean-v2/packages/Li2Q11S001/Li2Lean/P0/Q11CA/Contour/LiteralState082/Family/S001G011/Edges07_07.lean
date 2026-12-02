/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G011.Coordinates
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
def q11EdgeS001G011082P07U : Rat := ((799630185830821487363 : Rat) / 625976171713596700625)
def q11EdgeS001G011082P07LogArgument : Rat := ((642607897893879391066592610674067568693769 : Rat) / 391846167553210302100161864892885875390625)
def q11EdgeS001G011082P07AtanArgument : Rat := ((799630185830821487363 : Rat) / 56563802931250000000)
theorem q11EdgeS001G011082P07U_exact : q11EdgeS001G011082X - pinnedEdge 7 = q11EdgeS001G011082P07U := by
  have hBridge1 : q11EdgeS001G011082X = N3.frac (12030827032068942204529) (5007809373708773605000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5007809373708773605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625976171713596700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030827032068942204529 : Int) * 32 - (36 : Int) * 5007809373708773605000) * (625976171713596700625 : Int) = (799630185830821487363 : Int) * 5007809373708773605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G011082X - pinnedEdge 7) = N3.frac (799630185830821487363) (625976171713596700625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G011082P07U = N3.frac (799630185830821487363) (625976171713596700625) := rfl
  have hInt9 : (625976171713596700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625976171713596700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (799630185830821487363 : Int) * 625976171713596700625 = (799630185830821487363 : Int) * 625976171713596700625 := rfl
  have hBridge12 : (q11EdgeS001G011082X - pinnedEdge 7) = q11EdgeS001G011082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G011082P07LogArgument_exact : q11EdgeS001G011082P07U ^ 2 + q11EdgeS001G011082Y ^ 2 = q11EdgeS001G011082P07LogArgument := by
  have hBridge1 : q11EdgeS001G011082P07U = N3.frac (799630185830821487363) (625976171713596700625) := rfl
  have hInt2 : (625976171713596700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625976171713596700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (391846167553210302100161864892885875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (799630185830821487363 : Int) * (799630185830821487363 : Int) * (391846167553210302100161864892885875390625 : Int) = (639408434091834104974366048174067568693769 : Int) * 625976171713596700625 * 625976171713596700625 := rfl
  have hBridge6 : (q11EdgeS001G011082P07U * q11EdgeS001G011082P07U) = N3.frac (639408434091834104974366048174067568693769) (391846167553210302100161864892885875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P07U ^ 2) = (q11EdgeS001G011082P07U * q11EdgeS001G011082P07U) := pow_two q11EdgeS001G011082P07U
  have hBridge8 : (q11EdgeS001G011082P07U ^ 2) = N3.frac (639408434091834104974366048174067568693769) (391846167553210302100161864892885875390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
  have hInt10 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1003126188936218373376414374125787841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (90502084690000000 : Int) * (90502084690000000 : Int) * (1003126188936218373376414374125787841 : Int) = (8190627333235932396100000000000000 : Int) * 1001561874741754721 * 1001561874741754721 := rfl
  have hBridge14 : (q11EdgeS001G011082Y * q11EdgeS001G011082Y) = N3.frac (8190627333235932396100000000000000) (1003126188936218373376414374125787841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G011082Y ^ 2) = (q11EdgeS001G011082Y * q11EdgeS001G011082Y) := pow_two q11EdgeS001G011082Y
  have hBridge16 : (q11EdgeS001G011082Y ^ 2) = N3.frac (8190627333235932396100000000000000) (1003126188936218373376414374125787841) := hBridge15.trans hBridge14
  have hInt17 : (391846167553210302100161864892885875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003126188936218373376414374125787841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391846167553210302100161864892885875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((639408434091834104974366048174067568693769 : Int) * 1003126188936218373376414374125787841 + (8190627333235932396100000000000000 : Int) * 391846167553210302100161864892885875390625) * (391846167553210302100161864892885875390625 : Int) = (642607897893879391066592610674067568693769 : Int) * 391846167553210302100161864892885875390625 * 1003126188936218373376414374125787841 := rfl
  have hBridge21 : ((q11EdgeS001G011082P07U ^ 2) + (q11EdgeS001G011082Y ^ 2)) = N3.frac (642607897893879391066592610674067568693769) (391846167553210302100161864892885875390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G011082P07LogArgument = N3.frac (642607897893879391066592610674067568693769) (391846167553210302100161864892885875390625) := rfl
  have hInt23 : (391846167553210302100161864892885875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (391846167553210302100161864892885875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (642607897893879391066592610674067568693769 : Int) * 391846167553210302100161864892885875390625 = (642607897893879391066592610674067568693769 : Int) * 391846167553210302100161864892885875390625 := rfl
  have hBridge26 : ((q11EdgeS001G011082P07U ^ 2) + (q11EdgeS001G011082Y ^ 2)) = q11EdgeS001G011082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G011082P07AtanArgument_exact : q11EdgeS001G011082P07U / q11EdgeS001G011082Y = q11EdgeS001G011082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G011082P07U = N3.frac (799630185830821487363) (625976171713596700625) := rfl
  have hBridge2 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
  have hInt3 : (625976171713596700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56563802931250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (90502084690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (799630185830821487363 : Int) * 1001561874741754721 * (56563802931250000000 : Int) = (799630185830821487363 : Int) * 625976171713596700625 * (90502084690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G011082P07U / q11EdgeS001G011082Y) = N3.frac (799630185830821487363) (56563802931250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G011082P07AtanArgument = N3.frac (799630185830821487363) (56563802931250000000) := rfl
  have hInt10 : (56563802931250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (56563802931250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (799630185830821487363 : Int) * 56563802931250000000 = (799630185830821487363 : Int) * 56563802931250000000 := rfl
  have hBridge13 : (q11EdgeS001G011082P07U / q11EdgeS001G011082Y) = q11EdgeS001G011082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G011082P07LogK : Int := 1
def q11EdgeS001G011082P07LogDown : Rat := ((901571731895 : Rat) / 1099511627776)
def q11EdgeS001G011082P07LogUp : Rat := ((112696466487 : Rat) / 137438953472)
def q11EdgeS001G011082P07LogY : Rat := ((-197939895881 : Rat) / 2001083359671)
theorem q11EdgeS001G011082P07LogK_exact : logRed q11EdgeS001G011082P07LogArgument = q11EdgeS001G011082P07LogK := by
  have hBridge1 : q11EdgeS001G011082P07LogArgument = N3.frac (642607897893879391066592610674067568693769) (391846167553210302100161864892885875390625) := rfl
  have hInt2 : (391846167553210302100161864892885875390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (113423636019976070384511218138471652515954 : Int) * 642607897893879391066592610674067568693769 + (-186009026882672590550284370959643375391585 : Int) * 391846167553210302100161864892885875390625 = 1 := rfl
  have hBridge4 : q11EdgeS001G011082P07LogArgument.num = (642607897893879391066592610674067568693769 : Int) ∧ q11EdgeS001G011082P07LogArgument.den = (391846167553210302100161864892885875390625 : Nat) := N3.canonical hInt2 (113423636019976070384511218138471652515954) (-186009026882672590550284370959643375391585) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 642607897893879391066592610674067568693769 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (642607897893879391066592610674067568693769 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 642607897893879391066592610674067568693769 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 391846167553210302100161864892885875390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (391846167553210302100161864892885875390625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 391846167553210302100161864892885875390625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (391846167553210302100161864892885875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391846167553210302100161864892885875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (642607897893879391066592610674067568693769 : Int) * 1 * (391846167553210302100161864892885875390625 : Int) = (642607897893879391066592610674067568693769 : Int) * 391846167553210302100161864892885875390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G011082P07LogArgument / pow2z (0 : Int)) = N3.frac (642607897893879391066592610674067568693769) (391846167553210302100161864892885875390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (391846167553210302100161864892885875390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391846167553210302100161864892885875390624 rfl
  have hInt41 : (4 : Int) * 391846167553210302100161864892885875390625 < (642607897893879391066592610674067568693769 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360439023468796964799130372450659204518806 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G011082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G011082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G011082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 642607897893879391066592610674067568693769 : Int) - (Nat.log2 391846167553210302100161864892885875390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G011082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G011082P07LogDown_exact : rdn (q11EdgeS001G011082P07LogArgument / pow2z q11EdgeS001G011082P07LogK) = q11EdgeS001G011082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G011082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G011082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G011082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P07LogArgument = N3.frac (642607897893879391066592610674067568693769) (391846167553210302100161864892885875390625) := rfl
  have hInt10 : (391846167553210302100161864892885875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (783692335106420604200323729785771750781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (642607897893879391066592610674067568693769 : Int) * 1 * (783692335106420604200323729785771750781250 : Int) = (642607897893879391066592610674067568693769 : Int) * 391846167553210302100161864892885875390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P07LogArgument / pow2z q11EdgeS001G011082P07LogK) = N3.frac (642607897893879391066592610674067568693769) (783692335106420604200323729785771750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (783692335106420604200323729785771750781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (901571731895 : Int) * 783692335106420604200323729785771750781250 ≤ (642607897893879391066592610674067568693769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280598115850737593473230364478769465558994 rfl
  have hInt18 : (642607897893879391066592610674067568693769 : Int) * 1099511627776 < ((901571731895 : Int)+1) * 783692335106420604200323729785771750781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 503094219255683010727093365307002285222255 rfl
  have hBridge19 : (rdn (q11EdgeS001G011082P07LogArgument / pow2z q11EdgeS001G011082P07LogK)) = N3.frac (901571731895) 1099511627776 := root129_rdn_cert (901571731895 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G011082P07LogDown = N3.frac (901571731895) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901571731895 : Int) * 1099511627776 = (901571731895 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G011082P07LogArgument / pow2z q11EdgeS001G011082P07LogK)) = q11EdgeS001G011082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G011082P07LogUp_exact : rup (q11EdgeS001G011082P07LogArgument / pow2z q11EdgeS001G011082P07LogK) = q11EdgeS001G011082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G011082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G011082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G011082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P07LogArgument = N3.frac (642607897893879391066592610674067568693769) (391846167553210302100161864892885875390625) := rfl
  have hInt10 : (391846167553210302100161864892885875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (783692335106420604200323729785771750781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (642607897893879391066592610674067568693769 : Int) * 1 * (783692335106420604200323729785771750781250 : Int) = (642607897893879391066592610674067568693769 : Int) * 391846167553210302100161864892885875390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P07LogArgument / pow2z q11EdgeS001G011082P07LogK) = N3.frac (642607897893879391066592610674067568693769) (783692335106420604200323729785771750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (783692335106420604200323729785771750781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((901571731896 : Int)-1) * 783692335106420604200323729785771750781250 < (642607897893879391066592610674067568693769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280598115850737593473230364478769465558993 rfl
  have hInt18 : (642607897893879391066592610674067568693769 : Int) * 1099511627776 ≤ (901571731896 : Int) * 783692335106420604200323729785771750781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 503094219255683010727093365307002285222256 rfl
  have hBridge19 : (rup (q11EdgeS001G011082P07LogArgument / pow2z q11EdgeS001G011082P07LogK)) = N3.frac (901571731896) 1099511627776 := root129_rup_cert (901571731896 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G011082P07LogUp = N3.frac (112696466487) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901571731896 : Int) * 137438953472 = (112696466487 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G011082P07LogArgument / pow2z q11EdgeS001G011082P07LogK)) = q11EdgeS001G011082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G011082P07LogY_exact : logCoordinate q11EdgeS001G011082P07LogDown = q11EdgeS001G011082P07LogY := by
  have hBridge1 : q11EdgeS001G011082P07LogDown = N3.frac (901571731895) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((901571731895 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-197939895881 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G011082P07LogDown - (1 : Rat)) = N3.frac (-197939895881) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((901571731895 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2001083359671 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G011082P07LogDown + (1 : Rat)) = N3.frac (2001083359671) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-197939895881 : Int) * 1099511627776 * (2001083359671 : Int) = (-197939895881 : Int) * 1099511627776 * (2001083359671 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G011082P07LogDown - (1 : Rat)) / (q11EdgeS001G011082P07LogDown + (1 : Rat))) = N3.frac (-197939895881) (2001083359671) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G011082P07LogDown = ((q11EdgeS001G011082P07LogDown - (1 : Rat)) / (q11EdgeS001G011082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G011082P07LogDown = N3.frac (-197939895881) (2001083359671) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G011082P07LogY = N3.frac (-197939895881) (2001083359671) := rfl
  have hInt23 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-197939895881 : Int) * 2001083359671 = (-197939895881 : Int) * 2001083359671 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G011082P07LogDown = q11EdgeS001G011082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G011082P07LogH0 : Rat := ((56811594769424395599851648829853805855474084016750145453968317860821131556856462970115324998605255734310264619808228033567956 : Rat) / 56625818794696525809259265959368427745625492178144524670073142565632145465142185159266890572310573548086533403889172200646055)
def q11EdgeS001G011082P07LogH1 : Rat := ((4741577721307347140280875156327740112299769073691641167383243171272977443514070610473773719005501341 : Rat) / 14141130618810621113377274719973003033026045237711247054163056487912883883749832278505814383890500855)
def q11EdgeS001G011082P07LogH2 : Rat := ((711265214147619196931341172624452103812034818603347827444848373478019073696 : Rat) / 3531455781739481789370749883618294514353001974984539534273061021029922083655)
def q11EdgeS001G011082P07LogH3 : Rat := ((177734684773379203154082354063463911832636411703191 : Rat) / 1234671567951487638054898809151000561779761620464237)
def q11EdgeS001G011082P07LogH4 : Rat := ((4933366950811819369822900 : Rat) / 44047680735873944241510651)
def q11EdgeS001G011082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G011082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G011082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G011082P07LogP1 : Rat := ((39180202381381120766161 : Rat) / 4004334612352176749228241)
def q11EdgeS001G011082P07LogP2 : Rat := ((1535088258645982846660724765897081147642677921 : Rat) / 16034695687681657637076607911051955347789111954081)
def q11EdgeS001G011082P07LogP3 : Rat := ((60145068647031534978081598686970685585026104949043496469313278631281 : Rat) / 64208286940717850715831816065787172988236399545173446077692018564180401521)
def q11EdgeS001G011082P07LogP4 : Rat := ((2356495961832755929973880033976709658269196174369982471666918264102731232457545684140882241 : Rat) / 257111465796556747515950449454054600600473549776568128257510117962052434249996950518287534252554561)
def q11EdgeS001G011082P07LogP5 : Rat := ((92327988695514738557783486328800401874731560586596282946493953881212053426148792965719751920314247767752398646801 : Rat) / 1029560341721755014713804835624880504465918039602627721274057137556948099366221548350307101314737700874300607343439494557201)
def q11EdgeS001G011082P07LogP6 : Rat := ((3617429282556135757451999781245556504885700432153347834902942873402531201085055883200850968573706091918997481608983896394395296751700961 : Rat) / 4122704111861558493084942603116949691141039509400134258155908015597451329856140068849026483083198121821924975670778832311374870733044216396779113441)
theorem q11EdgeS001G011082P07LogH6_exact : hsum (q11EdgeS001G011082P07LogY ^ 2) 6 0 = q11EdgeS001G011082P07LogH6 := by
  have hBridge1 : q11EdgeS001G011082P07LogY = N3.frac (-197939895881) (2001083359671) := rfl
  have hInt2 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197939895881 : Int) * (-197939895881 : Int) * (4004334612352176749228241 : Int) = (39180202381381120766161 : Int) * 2001083359671 * 2001083359671 := rfl
  have hBridge6 : (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogY) = N3.frac (39180202381381120766161) (4004334612352176749228241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P07LogY ^ 2) = (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogY) := pow_two q11EdgeS001G011082P07LogY
  have hBridge8 : (q11EdgeS001G011082P07LogY ^ 2) = N3.frac (39180202381381120766161) (4004334612352176749228241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G011082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G011082P07LogH5_exact : hsum (q11EdgeS001G011082P07LogY ^ 2) 5 1 = q11EdgeS001G011082P07LogH5 := by
  have hBridge1 : q11EdgeS001G011082P07LogY = N3.frac (-197939895881) (2001083359671) := rfl
  have hInt2 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197939895881 : Int) * (-197939895881 : Int) * (4004334612352176749228241 : Int) = (39180202381381120766161 : Int) * 2001083359671 * 2001083359671 := rfl
  have hBridge6 : (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogY) = N3.frac (39180202381381120766161) (4004334612352176749228241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P07LogY ^ 2) = (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogY) := pow_two q11EdgeS001G011082P07LogY
  have hBridge8 : (q11EdgeS001G011082P07LogY ^ 2) = N3.frac (39180202381381120766161) (4004334612352176749228241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39180202381381120766161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4004334612352176749228241 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G011082P07LogY ^ 2) * q11EdgeS001G011082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G011082P07LogY ^ 2) * q11EdgeS001G011082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G011082P07LogY ^ 2) * q11EdgeS001G011082P07LogH6)) = q11EdgeS001G011082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P07LogY ^ 2) 5 0 q11EdgeS001G011082P07LogH6 q11EdgeS001G011082P07LogH5 q11EdgeS001G011082P07LogH6_exact hBridge32
theorem q11EdgeS001G011082P07LogH4_exact : hsum (q11EdgeS001G011082P07LogY ^ 2) 4 2 = q11EdgeS001G011082P07LogH4 := by
  have hBridge1 : q11EdgeS001G011082P07LogY = N3.frac (-197939895881) (2001083359671) := rfl
  have hInt2 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197939895881 : Int) * (-197939895881 : Int) * (4004334612352176749228241 : Int) = (39180202381381120766161 : Int) * 2001083359671 * 2001083359671 := rfl
  have hBridge6 : (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogY) = N3.frac (39180202381381120766161) (4004334612352176749228241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P07LogY ^ 2) = (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogY) := pow_two q11EdgeS001G011082P07LogY
  have hBridge8 : (q11EdgeS001G011082P07LogY ^ 2) = N3.frac (39180202381381120766161) (4004334612352176749228241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P07LogH4 = N3.frac (4933366950811819369822900) (44047680735873944241510651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44047680735873944241510651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39180202381381120766161 : Int) * (1 : Int) * (44047680735873944241510651 : Int) = (39180202381381120766161 : Int) * 4004334612352176749228241 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G011082P07LogY ^ 2) * q11EdgeS001G011082P07LogH5) = N3.frac (39180202381381120766161) (44047680735873944241510651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44047680735873944241510651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44047680735873944241510651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44047680735873944241510651 + (39180202381381120766161 : Int) * 9) * (44047680735873944241510651 : Int) = (4933366950811819369822900 : Int) * 9 * 44047680735873944241510651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G011082P07LogY ^ 2) * q11EdgeS001G011082P07LogH5)) = N3.frac (4933366950811819369822900) (44047680735873944241510651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44047680735873944241510651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44047680735873944241510651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4933366950811819369822900 : Int) * 44047680735873944241510651 = (4933366950811819369822900 : Int) * 44047680735873944241510651 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G011082P07LogY ^ 2) * q11EdgeS001G011082P07LogH5)) = q11EdgeS001G011082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P07LogY ^ 2) 4 1 q11EdgeS001G011082P07LogH5 q11EdgeS001G011082P07LogH4 q11EdgeS001G011082P07LogH5_exact hBridge32
theorem q11EdgeS001G011082P07LogH3_exact : hsum (q11EdgeS001G011082P07LogY ^ 2) 3 3 = q11EdgeS001G011082P07LogH3 := by
  have hBridge1 : q11EdgeS001G011082P07LogY = N3.frac (-197939895881) (2001083359671) := rfl
  have hInt2 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197939895881 : Int) * (-197939895881 : Int) * (4004334612352176749228241 : Int) = (39180202381381120766161 : Int) * 2001083359671 * 2001083359671 := rfl
  have hBridge6 : (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogY) = N3.frac (39180202381381120766161) (4004334612352176749228241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P07LogY ^ 2) = (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogY) := pow_two q11EdgeS001G011082P07LogY
  have hBridge8 : (q11EdgeS001G011082P07LogY ^ 2) = N3.frac (39180202381381120766161) (4004334612352176749228241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P07LogH3 = N3.frac (177734684773379203154082354063463911832636411703191) (1234671567951487638054898809151000561779761620464237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P07LogH4 = N3.frac (4933366950811819369822900) (44047680735873944241510651) := rfl
  have hInt19 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44047680735873944241510651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176381652564498234007842687021571508825680231494891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39180202381381120766161 : Int) * (4933366950811819369822900 : Int) * (176381652564498234007842687021571508825680231494891 : Int) = (193290315554424163748523863127486143850882886900 : Int) * 4004334612352176749228241 * 44047680735873944241510651 := rfl
  have hBridge23 : ((q11EdgeS001G011082P07LogY ^ 2) * q11EdgeS001G011082P07LogH4) = N3.frac (193290315554424163748523863127486143850882886900) (176381652564498234007842687021571508825680231494891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176381652564498234007842687021571508825680231494891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1234671567951487638054898809151000561779761620464237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 176381652564498234007842687021571508825680231494891 + (193290315554424163748523863127486143850882886900 : Int) * 7) * (1234671567951487638054898809151000561779761620464237 : Int) = (177734684773379203154082354063463911832636411703191 : Int) * 7 * 176381652564498234007842687021571508825680231494891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G011082P07LogY ^ 2) * q11EdgeS001G011082P07LogH4)) = N3.frac (177734684773379203154082354063463911832636411703191) (1234671567951487638054898809151000561779761620464237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1234671567951487638054898809151000561779761620464237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1234671567951487638054898809151000561779761620464237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177734684773379203154082354063463911832636411703191 : Int) * 1234671567951487638054898809151000561779761620464237 = (177734684773379203154082354063463911832636411703191 : Int) * 1234671567951487638054898809151000561779761620464237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G011082P07LogY ^ 2) * q11EdgeS001G011082P07LogH4)) = q11EdgeS001G011082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P07LogY ^ 2) 3 2 q11EdgeS001G011082P07LogH4 q11EdgeS001G011082P07LogH3 q11EdgeS001G011082P07LogH4_exact hBridge32
theorem q11EdgeS001G011082P07LogH2_exact : hsum (q11EdgeS001G011082P07LogY ^ 2) 2 4 = q11EdgeS001G011082P07LogH2 := by
  have hBridge1 : q11EdgeS001G011082P07LogY = N3.frac (-197939895881) (2001083359671) := rfl
  have hInt2 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197939895881 : Int) * (-197939895881 : Int) * (4004334612352176749228241 : Int) = (39180202381381120766161 : Int) * 2001083359671 * 2001083359671 := rfl
  have hBridge6 : (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogY) = N3.frac (39180202381381120766161) (4004334612352176749228241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P07LogY ^ 2) = (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogY) := pow_two q11EdgeS001G011082P07LogY
  have hBridge8 : (q11EdgeS001G011082P07LogY ^ 2) = N3.frac (39180202381381120766161) (4004334612352176749228241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P07LogH2 = N3.frac (711265214147619196931341172624452103812034818603347827444848373478019073696) (3531455781739481789370749883618294514353001974984539534273061021029922083655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P07LogH3 = N3.frac (177734684773379203154082354063463911832636411703191) (1234671567951487638054898809151000561779761620464237) := rfl
  have hInt19 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1234671567951487638054898809151000561779761620464237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (706291156347896357874149976723658902870600394996907906854612204205984416731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39180202381381120766161 : Int) * (177734684773379203154082354063463911832636411703191 : Int) * (706291156347896357874149976723658902870600394996907906854612204205984416731 : Int) = (994811559944567811438239180158640188286884721287984118047233854406931393 : Int) * 4004334612352176749228241 * 1234671567951487638054898809151000561779761620464237 := rfl
  have hBridge23 : ((q11EdgeS001G011082P07LogY ^ 2) * q11EdgeS001G011082P07LogH3) = N3.frac (994811559944567811438239180158640188286884721287984118047233854406931393) (706291156347896357874149976723658902870600394996907906854612204205984416731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (706291156347896357874149976723658902870600394996907906854612204205984416731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3531455781739481789370749883618294514353001974984539534273061021029922083655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 706291156347896357874149976723658902870600394996907906854612204205984416731 + (994811559944567811438239180158640188286884721287984118047233854406931393 : Int) * 5) * (3531455781739481789370749883618294514353001974984539534273061021029922083655 : Int) = (711265214147619196931341172624452103812034818603347827444848373478019073696 : Int) * 5 * 706291156347896357874149976723658902870600394996907906854612204205984416731 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G011082P07LogY ^ 2) * q11EdgeS001G011082P07LogH3)) = N3.frac (711265214147619196931341172624452103812034818603347827444848373478019073696) (3531455781739481789370749883618294514353001974984539534273061021029922083655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3531455781739481789370749883618294514353001974984539534273061021029922083655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3531455781739481789370749883618294514353001974984539534273061021029922083655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (711265214147619196931341172624452103812034818603347827444848373478019073696 : Int) * 3531455781739481789370749883618294514353001974984539534273061021029922083655 = (711265214147619196931341172624452103812034818603347827444848373478019073696 : Int) * 3531455781739481789370749883618294514353001974984539534273061021029922083655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G011082P07LogY ^ 2) * q11EdgeS001G011082P07LogH3)) = q11EdgeS001G011082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P07LogY ^ 2) 2 3 q11EdgeS001G011082P07LogH3 q11EdgeS001G011082P07LogH2 q11EdgeS001G011082P07LogH3_exact hBridge32
theorem q11EdgeS001G011082P07LogH1_exact : hsum (q11EdgeS001G011082P07LogY ^ 2) 1 5 = q11EdgeS001G011082P07LogH1 := by
  have hBridge1 : q11EdgeS001G011082P07LogY = N3.frac (-197939895881) (2001083359671) := rfl
  have hInt2 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197939895881 : Int) * (-197939895881 : Int) * (4004334612352176749228241 : Int) = (39180202381381120766161 : Int) * 2001083359671 * 2001083359671 := rfl
  have hBridge6 : (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogY) = N3.frac (39180202381381120766161) (4004334612352176749228241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P07LogY ^ 2) = (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogY) := pow_two q11EdgeS001G011082P07LogY
  have hBridge8 : (q11EdgeS001G011082P07LogY ^ 2) = N3.frac (39180202381381120766161) (4004334612352176749228241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P07LogH1 = N3.frac (4741577721307347140280875156327740112299769073691641167383243171272977443514070610473773719005501341) (14141130618810621113377274719973003033026045237711247054163056487912883883749832278505814383890500855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P07LogH2 = N3.frac (711265214147619196931341172624452103812034818603347827444848373478019073696) (3531455781739481789370749883618294514353001974984539534273061021029922083655) := rfl
  have hInt19 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3531455781739481789370749883618294514353001974984539534273061021029922083655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14141130618810621113377274719973003033026045237711247054163056487912883883749832278505814383890500855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39180202381381120766161 : Int) * (711265214147619196931341172624452103812034818603347827444848373478019073696 : Int) * (14141130618810621113377274719973003033026045237711247054163056487912883883749832278505814383890500855 : Int) = (27867515037140102488450249670072434624420661121225482662224341968682815597459850971835591042001056 : Int) * 4004334612352176749228241 * 3531455781739481789370749883618294514353001974984539534273061021029922083655 := rfl
  have hBridge23 : ((q11EdgeS001G011082P07LogY ^ 2) * q11EdgeS001G011082P07LogH2) = N3.frac (27867515037140102488450249670072434624420661121225482662224341968682815597459850971835591042001056) (14141130618810621113377274719973003033026045237711247054163056487912883883749832278505814383890500855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14141130618810621113377274719973003033026045237711247054163056487912883883749832278505814383890500855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14141130618810621113377274719973003033026045237711247054163056487912883883749832278505814383890500855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14141130618810621113377274719973003033026045237711247054163056487912883883749832278505814383890500855 + (27867515037140102488450249670072434624420661121225482662224341968682815597459850971835591042001056 : Int) * 3) * (14141130618810621113377274719973003033026045237711247054163056487912883883749832278505814383890500855 : Int) = (4741577721307347140280875156327740112299769073691641167383243171272977443514070610473773719005501341 : Int) * 3 * 14141130618810621113377274719973003033026045237711247054163056487912883883749832278505814383890500855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G011082P07LogY ^ 2) * q11EdgeS001G011082P07LogH2)) = N3.frac (4741577721307347140280875156327740112299769073691641167383243171272977443514070610473773719005501341) (14141130618810621113377274719973003033026045237711247054163056487912883883749832278505814383890500855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14141130618810621113377274719973003033026045237711247054163056487912883883749832278505814383890500855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14141130618810621113377274719973003033026045237711247054163056487912883883749832278505814383890500855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4741577721307347140280875156327740112299769073691641167383243171272977443514070610473773719005501341 : Int) * 14141130618810621113377274719973003033026045237711247054163056487912883883749832278505814383890500855 = (4741577721307347140280875156327740112299769073691641167383243171272977443514070610473773719005501341 : Int) * 14141130618810621113377274719973003033026045237711247054163056487912883883749832278505814383890500855 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G011082P07LogY ^ 2) * q11EdgeS001G011082P07LogH2)) = q11EdgeS001G011082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P07LogY ^ 2) 1 4 q11EdgeS001G011082P07LogH2 q11EdgeS001G011082P07LogH1 q11EdgeS001G011082P07LogH2_exact hBridge32
theorem q11EdgeS001G011082P07LogH0_exact : hsum (q11EdgeS001G011082P07LogY ^ 2) 0 6 = q11EdgeS001G011082P07LogH0 := by
  have hBridge1 : q11EdgeS001G011082P07LogY = N3.frac (-197939895881) (2001083359671) := rfl
  have hInt2 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197939895881 : Int) * (-197939895881 : Int) * (4004334612352176749228241 : Int) = (39180202381381120766161 : Int) * 2001083359671 * 2001083359671 := rfl
  have hBridge6 : (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogY) = N3.frac (39180202381381120766161) (4004334612352176749228241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P07LogY ^ 2) = (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogY) := pow_two q11EdgeS001G011082P07LogY
  have hBridge8 : (q11EdgeS001G011082P07LogY ^ 2) = N3.frac (39180202381381120766161) (4004334612352176749228241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G011082P07LogH0 = N3.frac (56811594769424395599851648829853805855474084016750145453968317860821131556856462970115324998605255734310264619808228033567956) (56625818794696525809259265959368427745625492178144524670073142565632145465142185159266890572310573548086533403889172200646055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G011082P07LogH1 = N3.frac (4741577721307347140280875156327740112299769073691641167383243171272977443514070610473773719005501341) (14141130618810621113377274719973003033026045237711247054163056487912883883749832278505814383890500855) := rfl
  have hInt19 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14141130618810621113377274719973003033026045237711247054163056487912883883749832278505814383890500855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56625818794696525809259265959368427745625492178144524670073142565632145465142185159266890572310573548086533403889172200646055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39180202381381120766161 : Int) * (4741577721307347140280875156327740112299769073691641167383243171272977443514070610473773719005501341 : Int) * (56625818794696525809259265959368427745625492178144524670073142565632145465142185159266890572310573548086533403889172200646055 : Int) = (185775974727869790592382870485378109848591838605620783895175295188986091714277810848434426294682186223731215919055832921901 : Int) * 4004334612352176749228241 * 14141130618810621113377274719973003033026045237711247054163056487912883883749832278505814383890500855 := rfl
  have hBridge23 : ((q11EdgeS001G011082P07LogY ^ 2) * q11EdgeS001G011082P07LogH1) = N3.frac (185775974727869790592382870485378109848591838605620783895175295188986091714277810848434426294682186223731215919055832921901) (56625818794696525809259265959368427745625492178144524670073142565632145465142185159266890572310573548086533403889172200646055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56625818794696525809259265959368427745625492178144524670073142565632145465142185159266890572310573548086533403889172200646055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56625818794696525809259265959368427745625492178144524670073142565632145465142185159266890572310573548086533403889172200646055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56625818794696525809259265959368427745625492178144524670073142565632145465142185159266890572310573548086533403889172200646055 + (185775974727869790592382870485378109848591838605620783895175295188986091714277810848434426294682186223731215919055832921901 : Int) * 1) * (56625818794696525809259265959368427745625492178144524670073142565632145465142185159266890572310573548086533403889172200646055 : Int) = (56811594769424395599851648829853805855474084016750145453968317860821131556856462970115324998605255734310264619808228033567956 : Int) * 1 * 56625818794696525809259265959368427745625492178144524670073142565632145465142185159266890572310573548086533403889172200646055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G011082P07LogY ^ 2) * q11EdgeS001G011082P07LogH1)) = N3.frac (56811594769424395599851648829853805855474084016750145453968317860821131556856462970115324998605255734310264619808228033567956) (56625818794696525809259265959368427745625492178144524670073142565632145465142185159266890572310573548086533403889172200646055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56625818794696525809259265959368427745625492178144524670073142565632145465142185159266890572310573548086533403889172200646055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56625818794696525809259265959368427745625492178144524670073142565632145465142185159266890572310573548086533403889172200646055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56811594769424395599851648829853805855474084016750145453968317860821131556856462970115324998605255734310264619808228033567956 : Int) * 56625818794696525809259265959368427745625492178144524670073142565632145465142185159266890572310573548086533403889172200646055 = (56811594769424395599851648829853805855474084016750145453968317860821131556856462970115324998605255734310264619808228033567956 : Int) * 56625818794696525809259265959368427745625492178144524670073142565632145465142185159266890572310573548086533403889172200646055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G011082P07LogY ^ 2) * q11EdgeS001G011082P07LogH1)) = q11EdgeS001G011082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G011082P07LogY ^ 2) 0 5 q11EdgeS001G011082P07LogH1 q11EdgeS001G011082P07LogH0 q11EdgeS001G011082P07LogH1_exact hBridge32
theorem q11EdgeS001G011082P07LogP0_exact : (q11EdgeS001G011082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G011082P07LogP0 := by
  have hBridge1 : q11EdgeS001G011082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G011082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G011082P07LogP1_exact : (q11EdgeS001G011082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G011082P07LogP1 := by
  have hBridge1 : q11EdgeS001G011082P07LogP1 = N3.frac (39180202381381120766161) (4004334612352176749228241) := rfl
  have hBridge2 : q11EdgeS001G011082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G011082P07LogY = N3.frac (-197939895881) (2001083359671) := rfl
  have hInt4 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197939895881 : Int) * (-197939895881 : Int) * (4004334612352176749228241 : Int) = (39180202381381120766161 : Int) * 2001083359671 * 2001083359671 := rfl
  have hBridge8 : (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogY) = N3.frac (39180202381381120766161) (4004334612352176749228241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P07LogY ^ 2) = (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogY) := pow_two q11EdgeS001G011082P07LogY
  have hBridge10 : (q11EdgeS001G011082P07LogY ^ 2) = N3.frac (39180202381381120766161) (4004334612352176749228241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (39180202381381120766161 : Int) * (4004334612352176749228241 : Int) = (39180202381381120766161 : Int) * 1 * 4004334612352176749228241 := rfl
  have hBridge15 : (q11EdgeS001G011082P07LogP0 * (q11EdgeS001G011082P07LogY ^ 2)) = N3.frac (39180202381381120766161) (4004334612352176749228241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39180202381381120766161 : Int) * 4004334612352176749228241 = (39180202381381120766161 : Int) * 4004334612352176749228241 := rfl
  have hBridge19 : (q11EdgeS001G011082P07LogP0 * (q11EdgeS001G011082P07LogY ^ 2)) = q11EdgeS001G011082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P07LogY ^ 2) 0 q11EdgeS001G011082P07LogP0 q11EdgeS001G011082P07LogP1 q11EdgeS001G011082P07LogP0_exact hBridge19
theorem q11EdgeS001G011082P07LogP2_exact : (q11EdgeS001G011082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G011082P07LogP2 := by
  have hBridge1 : q11EdgeS001G011082P07LogP2 = N3.frac (1535088258645982846660724765897081147642677921) (16034695687681657637076607911051955347789111954081) := rfl
  have hBridge2 : q11EdgeS001G011082P07LogP1 = N3.frac (39180202381381120766161) (4004334612352176749228241) := rfl
  have hBridge3 : q11EdgeS001G011082P07LogY = N3.frac (-197939895881) (2001083359671) := rfl
  have hInt4 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197939895881 : Int) * (-197939895881 : Int) * (4004334612352176749228241 : Int) = (39180202381381120766161 : Int) * 2001083359671 * 2001083359671 := rfl
  have hBridge8 : (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogY) = N3.frac (39180202381381120766161) (4004334612352176749228241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P07LogY ^ 2) = (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogY) := pow_two q11EdgeS001G011082P07LogY
  have hBridge10 : (q11EdgeS001G011082P07LogY ^ 2) = N3.frac (39180202381381120766161) (4004334612352176749228241) := hBridge9.trans hBridge8
  have hInt11 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16034695687681657637076607911051955347789111954081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39180202381381120766161 : Int) * (39180202381381120766161 : Int) * (16034695687681657637076607911051955347789111954081 : Int) = (1535088258645982846660724765897081147642677921 : Int) * 4004334612352176749228241 * 4004334612352176749228241 := rfl
  have hBridge15 : (q11EdgeS001G011082P07LogP1 * (q11EdgeS001G011082P07LogY ^ 2)) = N3.frac (1535088258645982846660724765897081147642677921) (16034695687681657637076607911051955347789111954081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16034695687681657637076607911051955347789111954081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16034695687681657637076607911051955347789111954081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1535088258645982846660724765897081147642677921 : Int) * 16034695687681657637076607911051955347789111954081 = (1535088258645982846660724765897081147642677921 : Int) * 16034695687681657637076607911051955347789111954081 := rfl
  have hBridge19 : (q11EdgeS001G011082P07LogP1 * (q11EdgeS001G011082P07LogY ^ 2)) = q11EdgeS001G011082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P07LogY ^ 2) 1 q11EdgeS001G011082P07LogP1 q11EdgeS001G011082P07LogP2 q11EdgeS001G011082P07LogP1_exact hBridge19
theorem q11EdgeS001G011082P07LogP3_exact : (q11EdgeS001G011082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G011082P07LogP3 := by
  have hBridge1 : q11EdgeS001G011082P07LogP3 = N3.frac (60145068647031534978081598686970685585026104949043496469313278631281) (64208286940717850715831816065787172988236399545173446077692018564180401521) := rfl
  have hBridge2 : q11EdgeS001G011082P07LogP2 = N3.frac (1535088258645982846660724765897081147642677921) (16034695687681657637076607911051955347789111954081) := rfl
  have hBridge3 : q11EdgeS001G011082P07LogY = N3.frac (-197939895881) (2001083359671) := rfl
  have hInt4 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197939895881 : Int) * (-197939895881 : Int) * (4004334612352176749228241 : Int) = (39180202381381120766161 : Int) * 2001083359671 * 2001083359671 := rfl
  have hBridge8 : (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogY) = N3.frac (39180202381381120766161) (4004334612352176749228241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P07LogY ^ 2) = (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogY) := pow_two q11EdgeS001G011082P07LogY
  have hBridge10 : (q11EdgeS001G011082P07LogY ^ 2) = N3.frac (39180202381381120766161) (4004334612352176749228241) := hBridge9.trans hBridge8
  have hInt11 : (16034695687681657637076607911051955347789111954081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64208286940717850715831816065787172988236399545173446077692018564180401521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1535088258645982846660724765897081147642677921 : Int) * (39180202381381120766161 : Int) * (64208286940717850715831816065787172988236399545173446077692018564180401521 : Int) = (60145068647031534978081598686970685585026104949043496469313278631281 : Int) * 16034695687681657637076607911051955347789111954081 * 4004334612352176749228241 := rfl
  have hBridge15 : (q11EdgeS001G011082P07LogP2 * (q11EdgeS001G011082P07LogY ^ 2)) = N3.frac (60145068647031534978081598686970685585026104949043496469313278631281) (64208286940717850715831816065787172988236399545173446077692018564180401521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64208286940717850715831816065787172988236399545173446077692018564180401521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64208286940717850715831816065787172988236399545173446077692018564180401521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60145068647031534978081598686970685585026104949043496469313278631281 : Int) * 64208286940717850715831816065787172988236399545173446077692018564180401521 = (60145068647031534978081598686970685585026104949043496469313278631281 : Int) * 64208286940717850715831816065787172988236399545173446077692018564180401521 := rfl
  have hBridge19 : (q11EdgeS001G011082P07LogP2 * (q11EdgeS001G011082P07LogY ^ 2)) = q11EdgeS001G011082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P07LogY ^ 2) 2 q11EdgeS001G011082P07LogP2 q11EdgeS001G011082P07LogP3 q11EdgeS001G011082P07LogP2_exact hBridge19
theorem q11EdgeS001G011082P07LogP4_exact : (q11EdgeS001G011082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G011082P07LogP4 := by
  have hBridge1 : q11EdgeS001G011082P07LogP4 = N3.frac (2356495961832755929973880033976709658269196174369982471666918264102731232457545684140882241) (257111465796556747515950449454054600600473549776568128257510117962052434249996950518287534252554561) := rfl
  have hBridge2 : q11EdgeS001G011082P07LogP3 = N3.frac (60145068647031534978081598686970685585026104949043496469313278631281) (64208286940717850715831816065787172988236399545173446077692018564180401521) := rfl
  have hBridge3 : q11EdgeS001G011082P07LogY = N3.frac (-197939895881) (2001083359671) := rfl
  have hInt4 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197939895881 : Int) * (-197939895881 : Int) * (4004334612352176749228241 : Int) = (39180202381381120766161 : Int) * 2001083359671 * 2001083359671 := rfl
  have hBridge8 : (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogY) = N3.frac (39180202381381120766161) (4004334612352176749228241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P07LogY ^ 2) = (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogY) := pow_two q11EdgeS001G011082P07LogY
  have hBridge10 : (q11EdgeS001G011082P07LogY ^ 2) = N3.frac (39180202381381120766161) (4004334612352176749228241) := hBridge9.trans hBridge8
  have hInt11 : (64208286940717850715831816065787172988236399545173446077692018564180401521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (257111465796556747515950449454054600600473549776568128257510117962052434249996950518287534252554561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60145068647031534978081598686970685585026104949043496469313278631281 : Int) * (39180202381381120766161 : Int) * (257111465796556747515950449454054600600473549776568128257510117962052434249996950518287534252554561 : Int) = (2356495961832755929973880033976709658269196174369982471666918264102731232457545684140882241 : Int) * 64208286940717850715831816065787172988236399545173446077692018564180401521 * 4004334612352176749228241 := rfl
  have hBridge15 : (q11EdgeS001G011082P07LogP3 * (q11EdgeS001G011082P07LogY ^ 2)) = N3.frac (2356495961832755929973880033976709658269196174369982471666918264102731232457545684140882241) (257111465796556747515950449454054600600473549776568128257510117962052434249996950518287534252554561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (257111465796556747515950449454054600600473549776568128257510117962052434249996950518287534252554561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (257111465796556747515950449454054600600473549776568128257510117962052434249996950518287534252554561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2356495961832755929973880033976709658269196174369982471666918264102731232457545684140882241 : Int) * 257111465796556747515950449454054600600473549776568128257510117962052434249996950518287534252554561 = (2356495961832755929973880033976709658269196174369982471666918264102731232457545684140882241 : Int) * 257111465796556747515950449454054600600473549776568128257510117962052434249996950518287534252554561 := rfl
  have hBridge19 : (q11EdgeS001G011082P07LogP3 * (q11EdgeS001G011082P07LogY ^ 2)) = q11EdgeS001G011082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P07LogY ^ 2) 3 q11EdgeS001G011082P07LogP3 q11EdgeS001G011082P07LogP4 q11EdgeS001G011082P07LogP3_exact hBridge19
theorem q11EdgeS001G011082P07LogP5_exact : (q11EdgeS001G011082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G011082P07LogP5 := by
  have hBridge1 : q11EdgeS001G011082P07LogP5 = N3.frac (92327988695514738557783486328800401874731560586596282946493953881212053426148792965719751920314247767752398646801) (1029560341721755014713804835624880504465918039602627721274057137556948099366221548350307101314737700874300607343439494557201) := rfl
  have hBridge2 : q11EdgeS001G011082P07LogP4 = N3.frac (2356495961832755929973880033976709658269196174369982471666918264102731232457545684140882241) (257111465796556747515950449454054600600473549776568128257510117962052434249996950518287534252554561) := rfl
  have hBridge3 : q11EdgeS001G011082P07LogY = N3.frac (-197939895881) (2001083359671) := rfl
  have hInt4 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197939895881 : Int) * (-197939895881 : Int) * (4004334612352176749228241 : Int) = (39180202381381120766161 : Int) * 2001083359671 * 2001083359671 := rfl
  have hBridge8 : (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogY) = N3.frac (39180202381381120766161) (4004334612352176749228241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P07LogY ^ 2) = (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogY) := pow_two q11EdgeS001G011082P07LogY
  have hBridge10 : (q11EdgeS001G011082P07LogY ^ 2) = N3.frac (39180202381381120766161) (4004334612352176749228241) := hBridge9.trans hBridge8
  have hInt11 : (257111465796556747515950449454054600600473549776568128257510117962052434249996950518287534252554561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1029560341721755014713804835624880504465918039602627721274057137556948099366221548350307101314737700874300607343439494557201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2356495961832755929973880033976709658269196174369982471666918264102731232457545684140882241 : Int) * (39180202381381120766161 : Int) * (1029560341721755014713804835624880504465918039602627721274057137556948099366221548350307101314737700874300607343439494557201 : Int) = (92327988695514738557783486328800401874731560586596282946493953881212053426148792965719751920314247767752398646801 : Int) * 257111465796556747515950449454054600600473549776568128257510117962052434249996950518287534252554561 * 4004334612352176749228241 := rfl
  have hBridge15 : (q11EdgeS001G011082P07LogP4 * (q11EdgeS001G011082P07LogY ^ 2)) = N3.frac (92327988695514738557783486328800401874731560586596282946493953881212053426148792965719751920314247767752398646801) (1029560341721755014713804835624880504465918039602627721274057137556948099366221548350307101314737700874300607343439494557201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1029560341721755014713804835624880504465918039602627721274057137556948099366221548350307101314737700874300607343439494557201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1029560341721755014713804835624880504465918039602627721274057137556948099366221548350307101314737700874300607343439494557201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92327988695514738557783486328800401874731560586596282946493953881212053426148792965719751920314247767752398646801 : Int) * 1029560341721755014713804835624880504465918039602627721274057137556948099366221548350307101314737700874300607343439494557201 = (92327988695514738557783486328800401874731560586596282946493953881212053426148792965719751920314247767752398646801 : Int) * 1029560341721755014713804835624880504465918039602627721274057137556948099366221548350307101314737700874300607343439494557201 := rfl
  have hBridge19 : (q11EdgeS001G011082P07LogP4 * (q11EdgeS001G011082P07LogY ^ 2)) = q11EdgeS001G011082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P07LogY ^ 2) 4 q11EdgeS001G011082P07LogP4 q11EdgeS001G011082P07LogP5 q11EdgeS001G011082P07LogP4_exact hBridge19
theorem q11EdgeS001G011082P07LogP6_exact : (q11EdgeS001G011082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G011082P07LogP6 := by
  have hBridge1 : q11EdgeS001G011082P07LogP6 = N3.frac (3617429282556135757451999781245556504885700432153347834902942873402531201085055883200850968573706091918997481608983896394395296751700961) (4122704111861558493084942603116949691141039509400134258155908015597451329856140068849026483083198121821924975670778832311374870733044216396779113441) := rfl
  have hBridge2 : q11EdgeS001G011082P07LogP5 = N3.frac (92327988695514738557783486328800401874731560586596282946493953881212053426148792965719751920314247767752398646801) (1029560341721755014713804835624880504465918039602627721274057137556948099366221548350307101314737700874300607343439494557201) := rfl
  have hBridge3 : q11EdgeS001G011082P07LogY = N3.frac (-197939895881) (2001083359671) := rfl
  have hInt4 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197939895881 : Int) * (-197939895881 : Int) * (4004334612352176749228241 : Int) = (39180202381381120766161 : Int) * 2001083359671 * 2001083359671 := rfl
  have hBridge8 : (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogY) = N3.frac (39180202381381120766161) (4004334612352176749228241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P07LogY ^ 2) = (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogY) := pow_two q11EdgeS001G011082P07LogY
  have hBridge10 : (q11EdgeS001G011082P07LogY ^ 2) = N3.frac (39180202381381120766161) (4004334612352176749228241) := hBridge9.trans hBridge8
  have hInt11 : (1029560341721755014713804835624880504465918039602627721274057137556948099366221548350307101314737700874300607343439494557201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4122704111861558493084942603116949691141039509400134258155908015597451329856140068849026483083198121821924975670778832311374870733044216396779113441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92327988695514738557783486328800401874731560586596282946493953881212053426148792965719751920314247767752398646801 : Int) * (39180202381381120766161 : Int) * (4122704111861558493084942603116949691141039509400134258155908015597451329856140068849026483083198121821924975670778832311374870733044216396779113441 : Int) = (3617429282556135757451999781245556504885700432153347834902942873402531201085055883200850968573706091918997481608983896394395296751700961 : Int) * 1029560341721755014713804835624880504465918039602627721274057137556948099366221548350307101314737700874300607343439494557201 * 4004334612352176749228241 := rfl
  have hBridge15 : (q11EdgeS001G011082P07LogP5 * (q11EdgeS001G011082P07LogY ^ 2)) = N3.frac (3617429282556135757451999781245556504885700432153347834902942873402531201085055883200850968573706091918997481608983896394395296751700961) (4122704111861558493084942603116949691141039509400134258155908015597451329856140068849026483083198121821924975670778832311374870733044216396779113441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4122704111861558493084942603116949691141039509400134258155908015597451329856140068849026483083198121821924975670778832311374870733044216396779113441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4122704111861558493084942603116949691141039509400134258155908015597451329856140068849026483083198121821924975670778832311374870733044216396779113441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3617429282556135757451999781245556504885700432153347834902942873402531201085055883200850968573706091918997481608983896394395296751700961 : Int) * 4122704111861558493084942603116949691141039509400134258155908015597451329856140068849026483083198121821924975670778832311374870733044216396779113441 = (3617429282556135757451999781245556504885700432153347834902942873402531201085055883200850968573706091918997481608983896394395296751700961 : Int) * 4122704111861558493084942603116949691141039509400134258155908015597451329856140068849026483083198121821924975670778832311374870733044216396779113441 := rfl
  have hBridge19 : (q11EdgeS001G011082P07LogP5 * (q11EdgeS001G011082P07LogY ^ 2)) = q11EdgeS001G011082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P07LogY ^ 2) 5 q11EdgeS001G011082P07LogP5 q11EdgeS001G011082P07LogP6 q11EdgeS001G011082P07LogP5_exact hBridge19
def q11EdgeS001G011082P07LogPositive : QI := ⟨((67986295455 : Rat) / 137438953472), ((271945181821 : Rat) / 549755813888)⟩
theorem q11EdgeS001G011082P07LogPositive_exact : logPos q11EdgeS001G011082P07LogArgument q11EdgeS001G011082P07LogK = q11EdgeS001G011082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G011082P07LogArgument q11EdgeS001G011082P07LogK q11EdgeS001G011082P07LogDown q11EdgeS001G011082P07LogUp q11EdgeS001G011082P07LogY q11EdgeS001G011082P07LogH0 q11EdgeS001G011082P07LogP6 q11EdgeS001G011082P07LogPositive
    q11EdgeS001G011082P07LogDown_exact q11EdgeS001G011082P07LogUp_exact q11EdgeS001G011082P07LogY_exact q11EdgeS001G011082P07LogH0_exact q11EdgeS001G011082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P07LogDown = N3.frac (901571731895) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G011082P07LogUp = N3.frac (112696466487) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G011082P07LogY = N3.frac (-197939895881) (2001083359671) := rfl
  have hBridge7 : q11EdgeS001G011082P07LogH0 = N3.frac (56811594769424395599851648829853805855474084016750145453968317860821131556856462970115324998605255734310264619808228033567956) (56625818794696525809259265959368427745625492178144524670073142565632145465142185159266890572310573548086533403889172200646055) := rfl
  have hBridge8 : q11EdgeS001G011082P07LogP6 = N3.frac (3617429282556135757451999781245556504885700432153347834902942873402531201085055883200850968573706091918997481608983896394395296751700961) (4122704111861558493084942603116949691141039509400134258155908015597451329856140068849026483083198121821924975670778832311374870733044216396779113441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (901571731895 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 901571731894 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G011082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2001083359671 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2001083359670 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-197939895881 : Int) * 1 < (0 : Int) * 2001083359671 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197939895880 rfl
  have hBridge16 : q11EdgeS001G011082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G011082P07LogY) = N3.frac (197939895881) (2001083359671) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-197939895881) (2001083359671))
  have hInt18 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (56625818794696525809259265959368427745625492178144524670073142565632145465142185159266890572310573548086533403889172200646055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113312983717812579663264094045860298370501272461184377065783306954540130267302510898216145605792758480841943137286312285007864256132247905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-197939895881 : Int) * (56811594769424395599851648829853805855474084016750145453968317860821131556856462970115324998605255734310264619808228033567956 : Int) * (113312983717812579663264094045860298370501272461184377065783306954540130267302510898216145605792758480841943137286312285007864256132247905 : Int) = (-11245281153493429067335989908427437815484128324169370051150094315643647429528771711966559444786400790268751978194398707151546583577989236 : Int) * 2001083359671 * 56625818794696525809259265959368427745625492178144524670073142565632145465142185159266890572310573548086533403889172200646055 := rfl
  have hBridge22 : (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogH0) = N3.frac (-11245281153493429067335989908427437815484128324169370051150094315643647429528771711966559444786400790268751978194398707151546583577989236) (113312983717812579663264094045860298370501272461184377065783306954540130267302510898216145605792758480841943137286312285007864256132247905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (113312983717812579663264094045860298370501272461184377065783306954540130267302510898216145605792758480841943137286312285007864256132247905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (113312983717812579663264094045860298370501272461184377065783306954540130267302510898216145605792758480841943137286312285007864256132247905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11245281153493429067335989908427437815484128324169370051150094315643647429528771711966559444786400790268751978194398707151546583577989236 : Int) * (113312983717812579663264094045860298370501272461184377065783306954540130267302510898216145605792758480841943137286312285007864256132247905 : Int) = (-22490562306986858134671979816854875630968256648338740102300188631287294859057543423933118889572801580537503956388797414303093167155978472 : Int) * 1 * 113312983717812579663264094045860298370501272461184377065783306954540130267302510898216145605792758480841943137286312285007864256132247905 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogH0)) = N3.frac (-22490562306986858134671979816854875630968256648338740102300188631287294859057543423933118889572801580537503956388797414303093167155978472) (113312983717812579663264094045860298370501272461184377065783306954540130267302510898216145605792758480841943137286312285007864256132247905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4122704111861558493084942603116949691141039509400134258155908015597451329856140068849026483083198121821924975670778832311374870733044216396779113441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8249874595093373671376500965427466044473997126977770247169087644769386577453431598080371164845779544226734769903787042582836356715603451104662294307797113437911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197939895881 : Int) * (3617429282556135757451999781245556504885700432153347834902942873402531201085055883200850968573706091918997481608983896394395296751700961 : Int) * (8249874595093373671376500965427466044473997126977770247169087644769386577453431598080371164845779544226734769903787042582836356715603451104662294307797113437911 : Int) = (716033575546042041367749906554980231070977811346190375066265290101787990144629835745842937730077386908741776995583484806512296350987785729987641641 : Int) * 2001083359671 * 4122704111861558493084942603116949691141039509400134258155908015597451329856140068849026483083198121821924975670778832311374870733044216396779113441 := rfl
  have hBridge32 : ((-q11EdgeS001G011082P07LogY) * q11EdgeS001G011082P07LogP6) = N3.frac (716033575546042041367749906554980231070977811346190375066265290101787990144629835745842937730077386908741776995583484806512296350987785729987641641) (8249874595093373671376500965427466044473997126977770247169087644769386577453431598080371164845779544226734769903787042582836356715603451104662294307797113437911) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2001083359671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-197939895881 : Int) * (-197939895881 : Int) * (4004334612352176749228241 : Int) = (39180202381381120766161 : Int) * 2001083359671 * 2001083359671 := rfl
  have hBridge37 : (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogY) = N3.frac (39180202381381120766161) (4004334612352176749228241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G011082P07LogY ^ 2) = (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogY) := pow_two q11EdgeS001G011082P07LogY
  have hBridge39 : (q11EdgeS001G011082P07LogY ^ 2) = N3.frac (39180202381381120766161) (4004334612352176749228241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4004334612352176749228241 - (39180202381381120766161 : Int) * 1) * (4004334612352176749228241 : Int) = (3965154409970795628462080 : Int) * 1 * 4004334612352176749228241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G011082P07LogY ^ 2)) = N3.frac (3965154409970795628462080) (4004334612352176749228241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8249874595093373671376500965427466044473997126977770247169087644769386577453431598080371164845779544226734769903787042582836356715603451104662294307797113437911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4004334612352176749228241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8169154129011518387794593807530162578213667595875360004165545155375002542513374605753344587474924793082642015122256571777807243459670396613070100299268153671680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3965154409970795628462080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (716033575546042041367749906554980231070977811346190375066265290101787990144629835745842937730077386908741776995583484806512296350987785729987641641 : Int) * 4004334612352176749228241 * (8169154129011518387794593807530162578213667595875360004165545155375002542513374605753344587474924793082642015122256571777807243459670396613070100299268153671680 : Int) = (716033575546042041367749906554980231070977811346190375066265290101787990144629835745842937730077386908741776995583484806512296350987785729987641641 : Int) * 8249874595093373671376500965427466044473997126977770247169087644769386577453431598080371164845779544226734769903787042582836356715603451104662294307797113437911 * (3965154409970795628462080 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G011082P07LogY) * q11EdgeS001G011082P07LogP6) / ((1 : Rat) - (q11EdgeS001G011082P07LogY ^ 2))) = N3.frac (716033575546042041367749906554980231070977811346190375066265290101787990144629835745842937730077386908741776995583484806512296350987785729987641641) (8169154129011518387794593807530162578213667595875360004165545155375002542513374605753344587474924793082642015122256571777807243459670396613070100299268153671680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8169154129011518387794593807530162578213667595875360004165545155375002542513374605753344587474924793082642015122256571777807243459670396613070100299268153671680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4084577064505759193897296903765081289106833797937680002082772577687501271256687302876672293737462396541321007561128285888903621729835198306535050149634076835840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (716033575546042041367749906554980231070977811346190375066265290101787990144629835745842937730077386908741776995583484806512296350987785729987641641 : Int) * (4084577064505759193897296903765081289106833797937680002082772577687501271256687302876672293737462396541321007561128285888903621729835198306535050149634076835840 : Int) = (716033575546042041367749906554980231070977811346190375066265290101787990144629835745842937730077386908741776995583484806512296350987785729987641641 : Int) * 1 * 8169154129011518387794593807530162578213667595875360004165545155375002542513374605753344587474924793082642015122256571777807243459670396613070100299268153671680 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G011082P07LogY) * q11EdgeS001G011082P07LogP6) / ((1 : Rat) - (q11EdgeS001G011082P07LogY ^ 2)))) = N3.frac (716033575546042041367749906554980231070977811346190375066265290101787990144629835745842937730077386908741776995583484806512296350987785729987641641) (4084577064505759193897296903765081289106833797937680002082772577687501271256687302876672293737462396541321007561128285888903621729835198306535050149634076835840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G011082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G011082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G011082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G011082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((112696466487 : Int) * 1099511627776 - (901571731895 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G011082P07LogUp - q11EdgeS001G011082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (901571731895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (901571731895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (901571731895 : Int) = (1 : Int) * 1099511627776 * (901571731895 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G011082P07LogUp - q11EdgeS001G011082P07LogDown) / q11EdgeS001G011082P07LogDown) = N3.frac (1) (901571731895) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (113312983717812579663264094045860298370501272461184377065783306954540130267302510898216145605792758480841943137286312285007864256132247905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4084577064505759193897296903765081289106833797937680002082772577687501271256687302876672293737462396541321007561128285888903621729835198306535050149634076835840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (44930347709563351132870265941415894180175171777314480022910498354562513983823560331643395231112086361954531083172411144777939839028187181371885551645974845194240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-22490562306986858134671979816854875630968256648338740102300188631287294859057543423933118889572801580537503956388797414303093167155978472 : Int) * 4084577064505759193897296903765081289106833797937680002082772577687501271256687302876672293737462396541321007561128285888903621729835198306535050149634076835840 - (716033575546042041367749906554980231070977811346190375066265290101787990144629835745842937730077386908741776995583484806512296350987785729987641641 : Int) * 113312983717812579663264094045860298370501272461184377065783306954540130267302510898216145605792758480841943137286312285007864256132247905) * (44930347709563351132870265941415894180175171777314480022910498354562513983823560331643395231112086361954531083172411144777939839028187181371885551645974845194240 : Int) = (-8917855231435065530033905592551985573817767002042175129393577932054344263128612959489844433289055308443326705368104426623094074356630140431136208978945358892227 : Int) * 113312983717812579663264094045860298370501272461184377065783306954540130267302510898216145605792758480841943137286312285007864256132247905 * 4084577064505759193897296903765081289106833797937680002082772577687501271256687302876672293737462396541321007561128285888903621729835198306535050149634076835840 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082P07LogY) * q11EdgeS001G011082P07LogP6) / ((1 : Rat) - (q11EdgeS001G011082P07LogY ^ 2))))) = N3.frac (-8917855231435065530033905592551985573817767002042175129393577932054344263128612959489844433289055308443326705368104426623094074356630140431136208978945358892227) (44930347709563351132870265941415894180175171777314480022910498354562513983823560331643395231112086361954531083172411144777939839028187181371885551645974845194240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G011082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (44930347709563351132870265941415894180175171777314480022910498354562513983823560331643395231112086361954531083172411144777939839028187181371885551645974845194240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4284891863781294930731798738614644449250714471560905458727884135681392095930439026989306948767861019320920093838921656110567077544039457452000193752858624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8917855231435065530033905592551985573817767002042175129393577932054344263128612959489844433289055308443326705368104426623094074356630140431136208978945358892227 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 44930347709563351132870265941415894180175171777314480022910498354562513983823560331643395231112086361954531083172411144777939839028187181371885551645974845194240) * (4284891863781294930731798738614644449250714471560905458727884135681392095930439026989306948767861019320920093838921656110567077544039457452000193752858624000000000000000000000 : Int) = (2119587765219380167914368863167662165282656181642423704124703572516287487841837860898028617803417558293475649462533338206522614640811391045511649731166841236707127244766940333 : Int) * 44930347709563351132870265941415894180175171777314480022910498354562513983823560331643395231112086361954531083172411144777939839028187181371885551645974845194240 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082P07LogY) * q11EdgeS001G011082P07LogP6) / ((1 : Rat) - (q11EdgeS001G011082P07LogY ^ 2))))) + ((q11EdgeS001G011082P07LogK : Rat) * L2.lo)) = N3.frac (2119587765219380167914368863167662165282656181642423704124703572516287487841837860898028617803417558293475649462533338206522614640811391045511649731166841236707127244766940333) (4284891863781294930731798738614644449250714471560905458727884135681392095930439026989306948767861019320920093838921656110567077544039457452000193752858624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (113312983717812579663264094045860298370501272461184377065783306954540130267302510898216145605792758480841943137286312285007864256132247905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4084577064505759193897296903765081289106833797937680002082772577687501271256687302876672293737462396541321007561128285888903621729835198306535050149634076835840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2995356513970890075524684396094392945345011451820965334860699890304167598921570688776226348740805757463635405544827409651862655935212478758125703443064989679616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-22490562306986858134671979816854875630968256648338740102300188631287294859057543423933118889572801580537503956388797414303093167155978472 : Int) * 4084577064505759193897296903765081289106833797937680002082772577687501271256687302876672293737462396541321007561128285888903621729835198306535050149634076835840 + (716033575546042041367749906554980231070977811346190375066265290101787990144629835745842937730077386908741776995583484806512296350987785729987641641 : Int) * 113312983717812579663264094045860298370501272461184377065783306954540130267302510898216145605792758480841943137286312285007864256132247905) * (2995356513970890075524684396094392945345011451820965334860699890304167598921570688776226348740805757463635405544827409651862655935212478758125703443064989679616 : Int) = (-594523682094620852758126177842793005058237162463907574502930782920192428449758241580444171793509784254217666857074140501946082512725791327427631846192375385075 : Int) * 113312983717812579663264094045860298370501272461184377065783306954540130267302510898216145605792758480841943137286312285007864256132247905 * 4084577064505759193897296903765081289106833797937680002082772577687501271256687302876672293737462396541321007561128285888903621729835198306535050149634076835840 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082P07LogY) * q11EdgeS001G011082P07LogP6) / ((1 : Rat) - (q11EdgeS001G011082P07LogY ^ 2))))) = N3.frac (-594523682094620852758126177842793005058237162463907574502930782920192428449758241580444171793509784254217666857074140501946082512725791327427631846192375385075) (2995356513970890075524684396094392945345011451820965334860699890304167598921570688776226348740805757463635405544827409651862655935212478758125703443064989679616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2995356513970890075524684396094392945345011451820965334860699890304167598921570688776226348740805757463635405544827409651862655935212478758125703443064989679616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (901571731895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (14976782569854450377623421980471964726725057259104826674303499451520837994607853443881131743704028787318177027724137048259313279676062393790628517215324948398080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-594523682094620852758126177842793005058237162463907574502930782920192428449758241580444171793509784254217666857074140501946082512725791327427631846192375385075 : Int) * 901571731895 + (1 : Int) * 2995356513970890075524684396094392945345011451820965334860699890304167598921570688776226348740805757463635405544827409651862655935212478758125703443064989679616) * (14976782569854450377623421980471964726725057259104826674303499451520837994607853443881131743704028787318177027724137048259313279676062393790628517215324948398080 : Int) = (-2972618410456492404700533890052412334892020771485452153258003765773700813387181250587058609668040972723127024219746202001750078502315188254575330526434874817471 : Int) * 2995356513970890075524684396094392945345011451820965334860699890304167598921570688776226348740805757463635405544827409651862655935212478758125703443064989679616 * 901571731895 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082P07LogY) * q11EdgeS001G011082P07LogP6) / ((1 : Rat) - (q11EdgeS001G011082P07LogY ^ 2))))) + ((q11EdgeS001G011082P07LogUp - q11EdgeS001G011082P07LogDown) / q11EdgeS001G011082P07LogDown)) = N3.frac (-2972618410456492404700533890052412334892020771485452153258003765773700813387181250587058609668040972723127024219746202001750078502315188254575330526434874817471) (14976782569854450377623421980471964726725057259104826674303499451520837994607853443881131743704028787318177027724137048259313279676062393790628517215324948398080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G011082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14976782569854450377623421980471964726725057259104826674303499451520837994607853443881131743704028787318177027724137048259313279676062393790628517215324948398080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1428297287927098310243932912871548149750238157186968486242628045227130698643479675663102316255953673106973364612973885370189025848013152484000064584286208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2972618410456492404700533890052412334892020771485452153258003765773700813387181250587058609668040972723127024219746202001750078502315188254575330526434874817471 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 14976782569854450377623421980471964726725057259104826674303499451520837994607853443881131743704028787318177027724137048259313279676062393790628517215324948398080) * (1428297287927098310243932912871548149750238157186968486242628045227130698643479675663102316255953673106973364612973885370189025848013152484000064584286208000000000000000000000 : Int) = (706529255075211719051583821638528733142498011167720010870691729833569303878224991937425730313845305336538450051887241471997100246076311702142473650733596127427419412286547569 : Int) * 14976782569854450377623421980471964726725057259104826674303499451520837994607853443881131743704028787318177027724137048259313279676062393790628517215324948398080 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082P07LogY) * q11EdgeS001G011082P07LogP6) / ((1 : Rat) - (q11EdgeS001G011082P07LogY ^ 2))))) + ((q11EdgeS001G011082P07LogUp - q11EdgeS001G011082P07LogDown) / q11EdgeS001G011082P07LogDown)) + ((q11EdgeS001G011082P07LogK : Rat) * L2.hi)) = N3.frac (706529255075211719051583821638528733142498011167720010870691729833569303878224991937425730313845305336538450051887241471997100246076311702142473650733596127427419412286547569) (1428297287927098310243932912871548149750238157186968486242628045227130698643479675663102316255953673106973364612973885370189025848013152484000064584286208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4284891863781294930731798738614644449250714471560905458727884135681392095930439026989306948767861019320920093838921656110567077544039457452000193752858624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (543890363640 : Int) * 4284891863781294930731798738614644449250714471560905458727884135681392095930439026989306948767861019320920093838921656110567077544039457452000193752858624000000000000000000000 ≤ (2119587765219380167914368863167662165282656181642423704124703572516287487841837860898028617803417558293475649462533338206522614640811391045511649731166841236707127244766940333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 368960859493288464754559622103433951538707744870315947326265792332709137395375953536233351642484363734787088673456632234403501776691269093673111137983039074456543287897489408 rfl
  have hInt115 : (2119587765219380167914368863167662165282656181642423704124703572516287487841837860898028617803417558293475649462533338206522614640811391045511649731166841236707127244766940333 : Int) * 1099511627776 < ((543890363640 : Int)+1) * 4284891863781294930731798738614644449250714471560905458727884135681392095930439026989306948767861019320920093838921656110567077544039457452000193752858624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3915931004288006465977239116511210497712006726690589511401618343348682958535063073453073597125376655586133005165465023876163575767348188358327082614875584925543456712102510591 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082P07LogY) * q11EdgeS001G011082P07LogP6) / ((1 : Rat) - (q11EdgeS001G011082P07LogY ^ 2))))) + ((q11EdgeS001G011082P07LogK : Rat) * L2.lo))) = N3.frac (543890363640) 1099511627776 := root129_rdn_cert (543890363640 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1428297287927098310243932912871548149750238157186968486242628045227130698643479675663102316255953673106973364612973885370189025848013152484000064584286208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((543890363642 : Int)-1) * 1428297287927098310243932912871548149750238157186968486242628045227130698643479675663102316255953673106973364612973885370189025848013152484000064584286208000000000000000000000 < (706529255075211719051583821638528733142498011167720010870691729833569303878224991937425730313845305336538450051887241471997100246076311702142473650733596127427419412286547569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 987167465708811244970886164957353383088448090132405646319896751017804356685984077841610123031745133510964791253146843731793734863450909370374411056928509298243171738445676543 rfl
  have hInt119 : (706529255075211719051583821638528733142498011167720010870691729833569303878224991937425730313845305336538450051887241471997100246076311702142473650733596127427419412286547569 : Int) * 1099511627776 ≤ (543890363642 : Int) * 1428297287927098310243932912871548149750238157186968486242628045227130698643479675663102316255953673106973364612973885370189025848013152484000064584286208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 441129822218287065273046747914194766661790067054562839922731294209326341957495597821492193224208539596008573359827041638395290984562243113625653527357698701756828261554323456 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082P07LogY) * q11EdgeS001G011082P07LogP6) / ((1 : Rat) - (q11EdgeS001G011082P07LogY ^ 2))))) + ((q11EdgeS001G011082P07LogUp - q11EdgeS001G011082P07LogDown) / q11EdgeS001G011082P07LogDown)) + ((q11EdgeS001G011082P07LogK : Rat) * L2.hi))) = N3.frac (543890363642) 1099511627776 := root129_rup_cert (543890363642 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G011082P07LogPositive.lo = N3.frac (67986295455) (137438953472) := rfl
  have hBridge122 : q11EdgeS001G011082P07LogPositive.hi = N3.frac (271945181821) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (543890363640 : Int) * 137438953472 = (67986295455 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G011082P07LogY) * q11EdgeS001G011082P07LogP6) / ((1 : Rat) - (q11EdgeS001G011082P07LogY ^ 2))))) + ((q11EdgeS001G011082P07LogK : Rat) * L2.lo))) = q11EdgeS001G011082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (543890363642 : Int) * 549755813888 = (271945181821 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G011082P07LogY * q11EdgeS001G011082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G011082P07LogY) * q11EdgeS001G011082P07LogP6) / ((1 : Rat) - (q11EdgeS001G011082P07LogY ^ 2))))) + ((q11EdgeS001G011082P07LogUp - q11EdgeS001G011082P07LogDown) / q11EdgeS001G011082P07LogDown)) + ((q11EdgeS001G011082P07LogK : Rat) * L2.hi))) = q11EdgeS001G011082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G011082P07LogValue : QI := ⟨((67986295455 : Rat) / 137438953472), ((271945181821 : Rat) / 549755813888)⟩
theorem q11EdgeS001G011082P07LogValue_exact : logI q11EdgeS001G011082P07LogArgument = q11EdgeS001G011082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G011082P07LogArgument q11EdgeS001G011082P07LogK q11EdgeS001G011082P07LogPositive q11EdgeS001G011082P07LogValue q11EdgeS001G011082P07LogK_exact q11EdgeS001G011082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P07LogArgument = N3.frac (642607897893879391066592610674067568693769) (391846167553210302100161864892885875390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (391846167553210302100161864892885875390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391846167553210302100161864892885875390624 rfl
  have hInt7 : (0 : Int) * 391846167553210302100161864892885875390625 < (642607897893879391066592610674067568693769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 642607897893879391066592610674067568693768 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G011082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G011082P07LogPositive.lo = N3.frac (67986295455) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G011082P07LogPositive.hi = N3.frac (271945181821) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G011082P07LogValue.lo = N3.frac (67986295455) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G011082P07LogValue.hi = N3.frac (271945181821) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (67986295455 : Int) * 137438953472 = (67986295455 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G011082P07LogPositive.lo = q11EdgeS001G011082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (271945181821 : Int) * 549755813888 = (271945181821 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G011082P07LogPositive.hi = q11EdgeS001G011082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G011082P07AtanMagnitude : Rat := ((799630185830821487363 : Rat) / 56563802931250000000)
def q11EdgeS001G011082P07AtanReduced : Rat := ((56563802931250000000 : Rat) / 799630185830821487363)
def q11EdgeS001G011082P07AtanRatio : Rat := ((56563802931250000000 : Rat) / 799630185830821487363)
def q11EdgeS001G011082P07AtanDown : Rat := ((77776652427 : Rat) / 1099511627776)
def q11EdgeS001G011082P07AtanUp : Rat := ((19444163107 : Rat) / 274877906944)
def q11EdgeS001G011082P07AtanIndex : Nat := 0
theorem q11EdgeS001G011082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G011082P07AtanArgument = q11EdgeS001G011082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G011082P07AtanArgument = N3.frac (799630185830821487363) (56563802931250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (56563802931250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56563802931249999999 rfl
  have hInt5 : (0 : Int) * 56563802931250000000 ≤ (799630185830821487363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799630185830821487363 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G011082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G011082P07AtanMagnitude = N3.frac (799630185830821487363) (56563802931250000000) := rfl
  have hInt8 : (56563802931250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56563802931250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (799630185830821487363 : Int) * 56563802931250000000 = (799630185830821487363 : Int) * 56563802931250000000 := rfl
  have hBridge11 : q11EdgeS001G011082P07AtanArgument = q11EdgeS001G011082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G011082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G011082P07AtanMagnitude = q11EdgeS001G011082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G011082P07AtanMagnitude = N3.frac (799630185830821487363) (56563802931250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (56563802931250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56563802931249999999 rfl
  have hInt5 : (1 : Int) * 56563802931250000000 < (799630185830821487363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 743066382899571487362 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G011082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (56563802931250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (799630185830821487363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (799630185830821487363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 56563802931250000000 * (799630185830821487363 : Int) = (56563802931250000000 : Int) * 1 * (799630185830821487363 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G011082P07AtanMagnitude) = N3.frac (56563802931250000000) (799630185830821487363) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G011082P07AtanReduced = N3.frac (56563802931250000000) (799630185830821487363) := rfl
  have hInt14 : (799630185830821487363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (799630185830821487363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (56563802931250000000 : Int) * 799630185830821487363 = (56563802931250000000 : Int) * 799630185830821487363 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G011082P07AtanMagnitude) = q11EdgeS001G011082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G011082P07AtanIndex_exact : atIdx q11EdgeS001G011082P07AtanReduced = q11EdgeS001G011082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G011082P07AtanReduced = N3.frac (56563802931250000000) (799630185830821487363) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (799630185830821487363 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 799630185830821487362 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (56563802931250000000 : Int) * 8 < (1 : Int) * 799630185830821487363 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 347119762380821487362 rfl
  have hBridge13 : q11EdgeS001G011082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G011082P07AtanIndex]
theorem q11EdgeS001G011082P07AtanRatio_exact : (q11EdgeS001G011082P07AtanReduced - (q11EdgeS001G011082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G011082P07AtanReduced * ((q11EdgeS001G011082P07AtanIndex : Rat) / 4)) = q11EdgeS001G011082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G011082P07AtanReduced = N3.frac (56563802931250000000) (799630185830821487363) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G011082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G011082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G011082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G011082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (799630185830821487363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (799630185830821487363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((56563802931250000000 : Int) * 1 - (0 : Int) * 799630185830821487363) * (799630185830821487363 : Int) = (56563802931250000000 : Int) * 799630185830821487363 * 1 := rfl
  have hBridge16 : (q11EdgeS001G011082P07AtanReduced - ((q11EdgeS001G011082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (56563802931250000000) (799630185830821487363) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (799630185830821487363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56563802931250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 799630185830821487363 * 1 := rfl
  have hBridge22 : (q11EdgeS001G011082P07AtanReduced * ((q11EdgeS001G011082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G011082P07AtanReduced * ((q11EdgeS001G011082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (799630185830821487363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (799630185830821487363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (56563802931250000000 : Int) * 1 * (799630185830821487363 : Int) = (56563802931250000000 : Int) * 799630185830821487363 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G011082P07AtanReduced - ((q11EdgeS001G011082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G011082P07AtanReduced * ((q11EdgeS001G011082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (56563802931250000000) (799630185830821487363) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G011082P07AtanRatio = N3.frac (56563802931250000000) (799630185830821487363) := rfl
  have hInt35 : (799630185830821487363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (799630185830821487363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (56563802931250000000 : Int) * 799630185830821487363 = (56563802931250000000 : Int) * 799630185830821487363 := rfl
  have hBridge38 : ((q11EdgeS001G011082P07AtanReduced - ((q11EdgeS001G011082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G011082P07AtanReduced * ((q11EdgeS001G011082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G011082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G011082P07AtanDown_exact : rdn q11EdgeS001G011082P07AtanRatio = q11EdgeS001G011082P07AtanDown := by
  have hBridge1 : q11EdgeS001G011082P07AtanRatio = N3.frac (56563802931250000000) (799630185830821487363) := rfl
  have hInt2 : 0 < (799630185830821487363 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (77776652427 : Int) * 799630185830821487363 ≤ (56563802931250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 638344671884776219999 rfl
  have hInt4 : (56563802931250000000 : Int) * 1099511627776 < ((77776652427 : Int)+1) * 799630185830821487363 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161285513946045267363 rfl
  have hBridge5 : (rdn q11EdgeS001G011082P07AtanRatio) = N3.frac (77776652427) 1099511627776 := root129_rdn_cert (77776652427 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G011082P07AtanDown = N3.frac (77776652427) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77776652427 : Int) * 1099511627776 = (77776652427 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G011082P07AtanRatio) = q11EdgeS001G011082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G011082P07AtanUp_exact : rup q11EdgeS001G011082P07AtanRatio = q11EdgeS001G011082P07AtanUp := by
  have hBridge1 : q11EdgeS001G011082P07AtanRatio = N3.frac (56563802931250000000) (799630185830821487363) := rfl
  have hInt2 : 0 < (799630185830821487363 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((77776652428 : Int)-1) * 799630185830821487363 < (56563802931250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 638344671884776219998 rfl
  have hInt4 : (56563802931250000000 : Int) * 1099511627776 ≤ (77776652428 : Int) * 799630185830821487363 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161285513946045267364 rfl
  have hBridge5 : (rup q11EdgeS001G011082P07AtanRatio) = N3.frac (77776652428) 1099511627776 := root129_rup_cert (77776652428 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G011082P07AtanUp = N3.frac (19444163107) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77776652428 : Int) * 274877906944 = (19444163107 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G011082P07AtanRatio) = q11EdgeS001G011082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G011082P07AtanH0 : Rat := ((992512964963059286795932037909281236827582204021244945793774586079013363976583049297376538064334319763178249394119128472917 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G011082P07AtanH1 : Rat := ((819894865197362150368167428106005690647980087671923171920771028803334069161964695643654858145113801 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G011082P07AtanH2 : Rat := ((135562857669070296100566024874554130163804312428451637583315584182457229157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G011082P07AtanH3 : Rat := ((16014207012528735235126039244506127685915374221911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G011082P07AtanH4 : Rat := ((13243741146796167636854975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G011082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G011082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G011082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G011082P07AtanP1 : Rat := ((6049207662750364990329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G011082P07AtanP2 : Rat := ((36592913347077733542152533020307440263528241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G011082P07AtanP3 : Rat := ((221358131821502732122573421268920293591368180184531655769383381289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G011082P07AtanP4 : Rat := ((1339041307226739735953292067840908285353239711644224291163744880425673954273213804554081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G011082P07AtanP5 : Rat := ((8100138936415259699555835330685838212879255597650571888730981536212051013059396685974244543246594285722482649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G011082P07AtanP6 : Rat := ((48999422523505780462959769769580314055747175549708629937769055456043411669436197715600376872642627165234170989461193993694755301521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G011082P07AtanH6_exact : hsum (-q11EdgeS001G011082P07AtanDown ^ 2) 6 0 = q11EdgeS001G011082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G011082P07AtanDown = N3.frac (77776652427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77776652427 : Int) * (77776652427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6049207662750364990329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanDown) = N3.frac (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P07AtanDown ^ 2) = (q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanDown) := pow_two q11EdgeS001G011082P07AtanDown
  have hBridge8 : (q11EdgeS001G011082P07AtanDown ^ 2) = N3.frac (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P07AtanDown ^ 2)) = N3.frac (-6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G011082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G011082P07AtanH5_exact : hsum (-q11EdgeS001G011082P07AtanDown ^ 2) 5 1 = q11EdgeS001G011082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G011082P07AtanDown = N3.frac (77776652427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77776652427 : Int) * (77776652427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6049207662750364990329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanDown) = N3.frac (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P07AtanDown ^ 2) = (q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanDown) := pow_two q11EdgeS001G011082P07AtanDown
  have hBridge8 : (q11EdgeS001G011082P07AtanDown ^ 2) = N3.frac (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P07AtanDown ^ 2)) = N3.frac (-6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6049207662750364990329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P07AtanDown ^ 2)) * q11EdgeS001G011082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G011082P07AtanDown ^ 2)) * q11EdgeS001G011082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G011082P07AtanDown ^ 2)) * q11EdgeS001G011082P07AtanH6)) = q11EdgeS001G011082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P07AtanDown ^ 2) 5 0 q11EdgeS001G011082P07AtanH6 q11EdgeS001G011082P07AtanH5 q11EdgeS001G011082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2584e811a6ba9e93 : q11EdgeS001G011082P07AtanH4 = N3.frac (13243741146796167636854975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G011082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P07AtanH4_exact : hsum (-q11EdgeS001G011082P07AtanDown ^ 2) 4 2 = q11EdgeS001G011082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G011082P07AtanDown = N3.frac (77776652427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77776652427 : Int) * (77776652427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6049207662750364990329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanDown) = N3.frac (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P07AtanDown ^ 2) = (q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanDown) := pow_two q11EdgeS001G011082P07AtanDown
  have hBridge8 : (q11EdgeS001G011082P07AtanDown ^ 2) = N3.frac (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P07AtanDown ^ 2)) = N3.frac (-6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P07AtanH4 = N3.frac (13243741146796167636854975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2584e811a6ba9e93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6049207662750364990329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6049207662750364990329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P07AtanDown ^ 2)) * q11EdgeS001G011082P07AtanH5) = N3.frac (-6049207662750364990329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6049207662750364990329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13243741146796167636854975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G011082P07AtanDown ^ 2)) * q11EdgeS001G011082P07AtanH5)) = N3.frac (13243741146796167636854975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13243741146796167636854975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13243741146796167636854975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G011082P07AtanDown ^ 2)) * q11EdgeS001G011082P07AtanH5)) = q11EdgeS001G011082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P07AtanDown ^ 2) 4 1 q11EdgeS001G011082P07AtanH5 q11EdgeS001G011082P07AtanH4 q11EdgeS001G011082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_33fa1b8af4a86218 : q11EdgeS001G011082P07AtanH3 = N3.frac (16014207012528735235126039244506127685915374221911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G011082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P07AtanH3_exact : hsum (-q11EdgeS001G011082P07AtanDown ^ 2) 3 3 = q11EdgeS001G011082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G011082P07AtanDown = N3.frac (77776652427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77776652427 : Int) * (77776652427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6049207662750364990329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanDown) = N3.frac (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P07AtanDown ^ 2) = (q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanDown) := pow_two q11EdgeS001G011082P07AtanDown
  have hBridge8 : (q11EdgeS001G011082P07AtanDown ^ 2) = N3.frac (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P07AtanDown ^ 2)) = N3.frac (-6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P07AtanH3 = N3.frac (16014207012528735235126039244506127685915374221911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_33fa1b8af4a86218
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P07AtanH4 = N3.frac (13243741146796167636854975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2584e811a6ba9e93
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6049207662750364990329 : Int) * (13243741146796167636854975 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-8901571158742409302070559338997932899983392975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P07AtanDown ^ 2)) * q11EdgeS001G011082P07AtanH4) = N3.frac (-8901571158742409302070559338997932899983392975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-8901571158742409302070559338997932899983392975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16014207012528735235126039244506127685915374221911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G011082P07AtanDown ^ 2)) * q11EdgeS001G011082P07AtanH4)) = N3.frac (16014207012528735235126039244506127685915374221911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16014207012528735235126039244506127685915374221911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16014207012528735235126039244506127685915374221911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G011082P07AtanDown ^ 2)) * q11EdgeS001G011082P07AtanH4)) = q11EdgeS001G011082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P07AtanDown ^ 2) 3 2 q11EdgeS001G011082P07AtanH4 q11EdgeS001G011082P07AtanH3 q11EdgeS001G011082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9b15d31c6662fdc0 : q11EdgeS001G011082P07AtanH2 = N3.frac (135562857669070296100566024874554130163804312428451637583315584182457229157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G011082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P07AtanH2_exact : hsum (-q11EdgeS001G011082P07AtanDown ^ 2) 2 4 = q11EdgeS001G011082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G011082P07AtanDown = N3.frac (77776652427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77776652427 : Int) * (77776652427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6049207662750364990329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanDown) = N3.frac (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P07AtanDown ^ 2) = (q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanDown) := pow_two q11EdgeS001G011082P07AtanDown
  have hBridge8 : (q11EdgeS001G011082P07AtanDown ^ 2) = N3.frac (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P07AtanDown ^ 2)) = N3.frac (-6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P07AtanH2 = N3.frac (135562857669070296100566024874554130163804312428451637583315584182457229157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9b15d31c6662fdc0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P07AtanH3 = N3.frac (16014207012528735235126039244506127685915374221911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_33fa1b8af4a86218
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6049207662750364990329 : Int) * (16014207012528735235126039244506127685915374221911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-96873263773059455469576536530119110982389526194204438409618663414898719 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P07AtanDown ^ 2)) * q11EdgeS001G011082P07AtanH3) = N3.frac (-96873263773059455469576536530119110982389526194204438409618663414898719) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-96873263773059455469576536530119110982389526194204438409618663414898719 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135562857669070296100566024874554130163804312428451637583315584182457229157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G011082P07AtanDown ^ 2)) * q11EdgeS001G011082P07AtanH3)) = N3.frac (135562857669070296100566024874554130163804312428451637583315584182457229157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135562857669070296100566024874554130163804312428451637583315584182457229157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135562857669070296100566024874554130163804312428451637583315584182457229157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G011082P07AtanDown ^ 2)) * q11EdgeS001G011082P07AtanH3)) = q11EdgeS001G011082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P07AtanDown ^ 2) 2 3 q11EdgeS001G011082P07AtanH3 q11EdgeS001G011082P07AtanH2 q11EdgeS001G011082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4ac8b50b8b9bc444 : q11EdgeS001G011082P07AtanH1 = N3.frac (819894865197362150368167428106005690647980087671923171920771028803334069161964695643654858145113801) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G011082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P07AtanH1_exact : hsum (-q11EdgeS001G011082P07AtanDown ^ 2) 1 5 = q11EdgeS001G011082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G011082P07AtanDown = N3.frac (77776652427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77776652427 : Int) * (77776652427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6049207662750364990329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanDown) = N3.frac (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P07AtanDown ^ 2) = (q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanDown) := pow_two q11EdgeS001G011082P07AtanDown
  have hBridge8 : (q11EdgeS001G011082P07AtanDown ^ 2) = N3.frac (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P07AtanDown ^ 2)) = N3.frac (-6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P07AtanH1 = N3.frac (819894865197362150368167428106005690647980087671923171920771028803334069161964695643654858145113801) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4ac8b50b8b9bc444
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P07AtanH2 = N3.frac (135562857669070296100566024874554130163804312428451637583315584182457229157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9b15d31c6662fdc0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6049207662750364990329 : Int) * (135562857669070296100566024874554130163804312428451637583315584182457229157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-820047877396077117971976256423957824687051145129381502946663402740175087860638705061848441822653 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P07AtanDown ^ 2)) * q11EdgeS001G011082P07AtanH2) = N3.frac (-820047877396077117971976256423957824687051145129381502946663402740175087860638705061848441822653) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-820047877396077117971976256423957824687051145129381502946663402740175087860638705061848441822653 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819894865197362150368167428106005690647980087671923171920771028803334069161964695643654858145113801 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G011082P07AtanDown ^ 2)) * q11EdgeS001G011082P07AtanH2)) = N3.frac (819894865197362150368167428106005690647980087671923171920771028803334069161964695643654858145113801) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819894865197362150368167428106005690647980087671923171920771028803334069161964695643654858145113801 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819894865197362150368167428106005690647980087671923171920771028803334069161964695643654858145113801 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G011082P07AtanDown ^ 2)) * q11EdgeS001G011082P07AtanH2)) = q11EdgeS001G011082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P07AtanDown ^ 2) 1 4 q11EdgeS001G011082P07AtanH2 q11EdgeS001G011082P07AtanH1 q11EdgeS001G011082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_35728b86dfccced6 : q11EdgeS001G011082P07AtanH0 = N3.frac (992512964963059286795932037909281236827582204021244945793774586079013363976583049297376538064334319763178249394119128472917) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G011082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P07AtanH0_exact : hsum (-q11EdgeS001G011082P07AtanDown ^ 2) 0 6 = q11EdgeS001G011082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G011082P07AtanDown = N3.frac (77776652427) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77776652427 : Int) * (77776652427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6049207662750364990329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanDown) = N3.frac (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G011082P07AtanDown ^ 2) = (q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanDown) := pow_two q11EdgeS001G011082P07AtanDown
  have hBridge8 : (q11EdgeS001G011082P07AtanDown ^ 2) = N3.frac (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G011082P07AtanDown ^ 2)) = N3.frac (-6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G011082P07AtanH0 = N3.frac (992512964963059286795932037909281236827582204021244945793774586079013363976583049297376538064334319763178249394119128472917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_35728b86dfccced6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G011082P07AtanH1 = N3.frac (819894865197362150368167428106005690647980087671923171920771028803334069161964695643654858145113801) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4ac8b50b8b9bc444
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6049207662750364990329 : Int) * (819894865197362150368167428106005690647980087671923171920771028803334069161964695643654858145113801 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1653238100400520221596843311878334789354526218006106646029266189135970499900810635036922948518745339644471815388656476843 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G011082P07AtanDown ^ 2)) * q11EdgeS001G011082P07AtanH1) = N3.frac (-1653238100400520221596843311878334789354526218006106646029266189135970499900810635036922948518745339644471815388656476843) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1653238100400520221596843311878334789354526218006106646029266189135970499900810635036922948518745339644471815388656476843 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992512964963059286795932037909281236827582204021244945793774586079013363976583049297376538064334319763178249394119128472917 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G011082P07AtanDown ^ 2)) * q11EdgeS001G011082P07AtanH1)) = N3.frac (992512964963059286795932037909281236827582204021244945793774586079013363976583049297376538064334319763178249394119128472917) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992512964963059286795932037909281236827582204021244945793774586079013363976583049297376538064334319763178249394119128472917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992512964963059286795932037909281236827582204021244945793774586079013363976583049297376538064334319763178249394119128472917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G011082P07AtanDown ^ 2)) * q11EdgeS001G011082P07AtanH1)) = q11EdgeS001G011082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G011082P07AtanDown ^ 2) 0 5 q11EdgeS001G011082P07AtanH1 q11EdgeS001G011082P07AtanH0 q11EdgeS001G011082P07AtanH1_exact hBridge33
theorem q11EdgeS001G011082P07AtanP0_exact : (q11EdgeS001G011082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G011082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G011082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G011082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fdda6cf19e168ed9 : q11EdgeS001G011082P07AtanP1 = N3.frac (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G011082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P07AtanP1_exact : (q11EdgeS001G011082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G011082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G011082P07AtanP1 = N3.frac (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fdda6cf19e168ed9
  have hBridge2 : q11EdgeS001G011082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G011082P07AtanDown = N3.frac (77776652427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77776652427 : Int) * (77776652427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6049207662750364990329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanDown) = N3.frac (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P07AtanDown ^ 2) = (q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanDown) := pow_two q11EdgeS001G011082P07AtanDown
  have hBridge10 : (q11EdgeS001G011082P07AtanDown ^ 2) = N3.frac (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6049207662750364990329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6049207662750364990329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P07AtanP0 * (q11EdgeS001G011082P07AtanDown ^ 2)) = N3.frac (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6049207662750364990329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6049207662750364990329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P07AtanP0 * (q11EdgeS001G011082P07AtanDown ^ 2)) = q11EdgeS001G011082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P07AtanDown ^ 2) 0 q11EdgeS001G011082P07AtanP0 q11EdgeS001G011082P07AtanP1 q11EdgeS001G011082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_059ea0a0d93a42ea : q11EdgeS001G011082P07AtanP2 = N3.frac (36592913347077733542152533020307440263528241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G011082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P07AtanP2_exact : (q11EdgeS001G011082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G011082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G011082P07AtanP2 = N3.frac (36592913347077733542152533020307440263528241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_059ea0a0d93a42ea
  have hBridge2 : q11EdgeS001G011082P07AtanP1 = N3.frac (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fdda6cf19e168ed9
  have hBridge3 : q11EdgeS001G011082P07AtanDown = N3.frac (77776652427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77776652427 : Int) * (77776652427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6049207662750364990329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanDown) = N3.frac (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P07AtanDown ^ 2) = (q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanDown) := pow_two q11EdgeS001G011082P07AtanDown
  have hBridge10 : (q11EdgeS001G011082P07AtanDown ^ 2) = N3.frac (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6049207662750364990329 : Int) * (6049207662750364990329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (36592913347077733542152533020307440263528241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P07AtanP1 * (q11EdgeS001G011082P07AtanDown ^ 2)) = N3.frac (36592913347077733542152533020307440263528241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36592913347077733542152533020307440263528241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (36592913347077733542152533020307440263528241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P07AtanP1 * (q11EdgeS001G011082P07AtanDown ^ 2)) = q11EdgeS001G011082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P07AtanDown ^ 2) 1 q11EdgeS001G011082P07AtanP1 q11EdgeS001G011082P07AtanP2 q11EdgeS001G011082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7fff304c924b6eaf : q11EdgeS001G011082P07AtanP3 = N3.frac (221358131821502732122573421268920293591368180184531655769383381289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G011082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P07AtanP3_exact : (q11EdgeS001G011082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G011082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G011082P07AtanP3 = N3.frac (221358131821502732122573421268920293591368180184531655769383381289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7fff304c924b6eaf
  have hBridge2 : q11EdgeS001G011082P07AtanP2 = N3.frac (36592913347077733542152533020307440263528241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_059ea0a0d93a42ea
  have hBridge3 : q11EdgeS001G011082P07AtanDown = N3.frac (77776652427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77776652427 : Int) * (77776652427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6049207662750364990329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanDown) = N3.frac (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P07AtanDown ^ 2) = (q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanDown) := pow_two q11EdgeS001G011082P07AtanDown
  have hBridge10 : (q11EdgeS001G011082P07AtanDown ^ 2) = N3.frac (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36592913347077733542152533020307440263528241 : Int) * (6049207662750364990329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (221358131821502732122573421268920293591368180184531655769383381289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P07AtanP2 * (q11EdgeS001G011082P07AtanDown ^ 2)) = N3.frac (221358131821502732122573421268920293591368180184531655769383381289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (221358131821502732122573421268920293591368180184531655769383381289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (221358131821502732122573421268920293591368180184531655769383381289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P07AtanP2 * (q11EdgeS001G011082P07AtanDown ^ 2)) = q11EdgeS001G011082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P07AtanDown ^ 2) 2 q11EdgeS001G011082P07AtanP2 q11EdgeS001G011082P07AtanP3 q11EdgeS001G011082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_37cd98c32ceb243c : q11EdgeS001G011082P07AtanP4 = N3.frac (1339041307226739735953292067840908285353239711644224291163744880425673954273213804554081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G011082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P07AtanP4_exact : (q11EdgeS001G011082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G011082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G011082P07AtanP4 = N3.frac (1339041307226739735953292067840908285353239711644224291163744880425673954273213804554081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_37cd98c32ceb243c
  have hBridge2 : q11EdgeS001G011082P07AtanP3 = N3.frac (221358131821502732122573421268920293591368180184531655769383381289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7fff304c924b6eaf
  have hBridge3 : q11EdgeS001G011082P07AtanDown = N3.frac (77776652427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77776652427 : Int) * (77776652427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6049207662750364990329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanDown) = N3.frac (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P07AtanDown ^ 2) = (q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanDown) := pow_two q11EdgeS001G011082P07AtanDown
  have hBridge10 : (q11EdgeS001G011082P07AtanDown ^ 2) = N3.frac (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (221358131821502732122573421268920293591368180184531655769383381289 : Int) * (6049207662750364990329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1339041307226739735953292067840908285353239711644224291163744880425673954273213804554081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P07AtanP3 * (q11EdgeS001G011082P07AtanDown ^ 2)) = N3.frac (1339041307226739735953292067840908285353239711644224291163744880425673954273213804554081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1339041307226739735953292067840908285353239711644224291163744880425673954273213804554081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1339041307226739735953292067840908285353239711644224291163744880425673954273213804554081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P07AtanP3 * (q11EdgeS001G011082P07AtanDown ^ 2)) = q11EdgeS001G011082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P07AtanDown ^ 2) 3 q11EdgeS001G011082P07AtanP3 q11EdgeS001G011082P07AtanP4 q11EdgeS001G011082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6ff955cea359ff75 : q11EdgeS001G011082P07AtanP5 = N3.frac (8100138936415259699555835330685838212879255597650571888730981536212051013059396685974244543246594285722482649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G011082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P07AtanP5_exact : (q11EdgeS001G011082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G011082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G011082P07AtanP5 = N3.frac (8100138936415259699555835330685838212879255597650571888730981536212051013059396685974244543246594285722482649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6ff955cea359ff75
  have hBridge2 : q11EdgeS001G011082P07AtanP4 = N3.frac (1339041307226739735953292067840908285353239711644224291163744880425673954273213804554081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_37cd98c32ceb243c
  have hBridge3 : q11EdgeS001G011082P07AtanDown = N3.frac (77776652427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77776652427 : Int) * (77776652427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6049207662750364990329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanDown) = N3.frac (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P07AtanDown ^ 2) = (q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanDown) := pow_two q11EdgeS001G011082P07AtanDown
  have hBridge10 : (q11EdgeS001G011082P07AtanDown ^ 2) = N3.frac (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1339041307226739735953292067840908285353239711644224291163744880425673954273213804554081 : Int) * (6049207662750364990329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8100138936415259699555835330685838212879255597650571888730981536212051013059396685974244543246594285722482649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P07AtanP4 * (q11EdgeS001G011082P07AtanDown ^ 2)) = N3.frac (8100138936415259699555835330685838212879255597650571888730981536212051013059396685974244543246594285722482649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8100138936415259699555835330685838212879255597650571888730981536212051013059396685974244543246594285722482649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8100138936415259699555835330685838212879255597650571888730981536212051013059396685974244543246594285722482649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P07AtanP4 * (q11EdgeS001G011082P07AtanDown ^ 2)) = q11EdgeS001G011082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P07AtanDown ^ 2) 4 q11EdgeS001G011082P07AtanP4 q11EdgeS001G011082P07AtanP5 q11EdgeS001G011082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b543b90ac1815b6a : q11EdgeS001G011082P07AtanP6 = N3.frac (48999422523505780462959769769580314055747175549708629937769055456043411669436197715600376872642627165234170989461193993694755301521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G011082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P07AtanP6_exact : (q11EdgeS001G011082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G011082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G011082P07AtanP6 = N3.frac (48999422523505780462959769769580314055747175549708629937769055456043411669436197715600376872642627165234170989461193993694755301521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b543b90ac1815b6a
  have hBridge2 : q11EdgeS001G011082P07AtanP5 = N3.frac (8100138936415259699555835330685838212879255597650571888730981536212051013059396685974244543246594285722482649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6ff955cea359ff75
  have hBridge3 : q11EdgeS001G011082P07AtanDown = N3.frac (77776652427) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77776652427 : Int) * (77776652427 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6049207662750364990329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanDown) = N3.frac (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G011082P07AtanDown ^ 2) = (q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanDown) := pow_two q11EdgeS001G011082P07AtanDown
  have hBridge10 : (q11EdgeS001G011082P07AtanDown ^ 2) = N3.frac (6049207662750364990329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8100138936415259699555835330685838212879255597650571888730981536212051013059396685974244543246594285722482649 : Int) * (6049207662750364990329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (48999422523505780462959769769580314055747175549708629937769055456043411669436197715600376872642627165234170989461193993694755301521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G011082P07AtanP5 * (q11EdgeS001G011082P07AtanDown ^ 2)) = N3.frac (48999422523505780462959769769580314055747175549708629937769055456043411669436197715600376872642627165234170989461193993694755301521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48999422523505780462959769769580314055747175549708629937769055456043411669436197715600376872642627165234170989461193993694755301521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (48999422523505780462959769769580314055747175549708629937769055456043411669436197715600376872642627165234170989461193993694755301521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G011082P07AtanP5 * (q11EdgeS001G011082P07AtanDown ^ 2)) = q11EdgeS001G011082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G011082P07AtanDown ^ 2) 5 q11EdgeS001G011082P07AtanP5 q11EdgeS001G011082P07AtanP6 q11EdgeS001G011082P07AtanP5_exact hBridge19
def q11EdgeS001G011082P07AtanSeries : QI := ⟨((1213188935449773227693842635842626019229207836333182971178568214308051894365497399840060273427576788929639179597828711370641911481310748756245789983884498688197 : Rat) / (5005 * 2 ^ 520)), ((1213188935465400513666686322467420849965976644187726965902702772731496254965881205990685848857804880575940850289324316377044186952575709927620344646931590948667 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G011082P07AtanShifted : QI := ⟨((1213188935449773227693842635842626019229207836333182971178568214308051894365497399840060273427576788929639179597828711370641911481310748756245789983884498688197 : Rat) / (5005 * 2 ^ 520)), ((1213188935465400513666686322467420849965976644187726965902702772731496254965881205990685848857804880575940850289324316377044186952575709927620344646931590948667 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G011082P07AtanPositive : QI := ⟨((491557434725090314368000409056598012445319662359715134367440684541378436101215884626051676564605134051728712171705731743387873788888420586877206900363704084108109859743218673 : Rat) / (95462799072265625 * 2 ^ 520)), ((491557434725388381194987474702715777581952197180329947740152216516485390094735324899025398727090090087313833292068434210840031678589326680618891690744058903714410834188420111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G011082P07AtanValue : QI := ⟨((824730755803 : Rat) / 549755813888), ((206182688951 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_938d7b9f74036653 : q11EdgeS001G011082P07AtanSeries.lo = N3.frac (1213188935449773227693842635842626019229207836333182971178568214308051894365497399840060273427576788929639179597828711370641911481310748756245789983884498688197) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_658f34d3ac239e1a : q11EdgeS001G011082P07AtanSeries.hi = N3.frac (1213188935465400513666686322467420849965976644187726965902702772731496254965881205990685848857804880575940850289324316377044186952575709927620344646931590948667) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P07AtanSeries_exact : atser q11EdgeS001G011082P07AtanRatio = q11EdgeS001G011082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G011082P07AtanRatio q11EdgeS001G011082P07AtanDown q11EdgeS001G011082P07AtanUp q11EdgeS001G011082P07AtanH0 q11EdgeS001G011082P07AtanP6 q11EdgeS001G011082P07AtanSeries
    q11EdgeS001G011082P07AtanDown_exact q11EdgeS001G011082P07AtanUp_exact q11EdgeS001G011082P07AtanH0_exact q11EdgeS001G011082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P07AtanDown = N3.frac (77776652427) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G011082P07AtanUp = N3.frac (19444163107) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G011082P07AtanH0 = N3.frac (992512964963059286795932037909281236827582204021244945793774586079013363976583049297376538064334319763178249394119128472917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_35728b86dfccced6
  have hBridge7 : q11EdgeS001G011082P07AtanP6 = N3.frac (48999422523505780462959769769580314055747175549708629937769055456043411669436197715600376872642627165234170989461193993694755301521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b543b90ac1815b6a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (77776652427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77776652427 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G011082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (77776652427 : Int) * (992512964963059286795932037909281236827582204021244945793774586079013363976583049297376538064334319763178249394119128472917 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (77194335905223091043721716589983954514131533208930969872832861601853215169094742392301861563974265753348191655972726793070224791819559 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanH0) = N3.frac (77194335905223091043721716589983954514131533208930969872832861601853215169094742392301861563974265753348191655972726793070224791819559) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (77776652427 : Int) * (48999422523505780462959769769580314055747175549708629937769055456043411669436197715600376872642627165234170989461193993694755301521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3811011054734424324592989161052589963975350774516640771792230466000776406037014968778701907653734858014566415110809965252017012619214401441467 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanP6) = N3.frac (3811011054734424324592989161052589963975350774516640771792230466000776406037014968778701907653734858014566415110809965252017012619214401441467) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3811011054734424324592989161052589963975350774516640771792230466000776406037014968778701907653734858014566415110809965252017012619214401441467 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3811011054734424324592989161052589963975350774516640771792230466000776406037014968778701907653734858014566415110809965252017012619214401441467 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanP6) / (13 : Rat)) = N3.frac (3811011054734424324592989161052589963975350774516640771792230466000776406037014968778701907653734858014566415110809965252017012619214401441467) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((77194335905223091043721716589983954514131533208930969872832861601853215169094742392301861563974265753348191655972726793070224791819559 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3811011054734424324592989161052589963975350774516640771792230466000776406037014968778701907653734858014566415110809965252017012619214401441467 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1213188935449773227693842635842626019229207836333182971178568214308051894365497399840060273427576788929639179597828711370641911481310748756245789983884498688197 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanH0) - ((q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanP6) / (13 : Rat))) = N3.frac (1213188935449773227693842635842626019229207836333182971178568214308051894365497399840060273427576788929639179597828711370641911481310748756245789983884498688197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((77194335905223091043721716589983954514131533208930969872832861601853215169094742392301861563974265753348191655972726793070224791819559 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3811011054734424324592989161052589963975350774516640771792230466000776406037014968778701907653734858014566415110809965252017012619214401441467 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1213188935449776162172354781349355955830861846827455232198664592121446174382956220437892921929102748530108072973669382586781546804983992809345506778973608617787 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanH0) + ((q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanP6) / (13 : Rat))) = N3.frac (1213188935449776162172354781349355955830861846827455232198664592121446174382956220437892921929102748530108072973669382586781546804983992809345506778973608617787) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((19444163107 : Int) * 1099511627776 - (77776652427 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G011082P07AtanUp - q11EdgeS001G011082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1213188935449776162172354781349355955830861846827455232198664592121446174382956220437892921929102748530108072973669382586781546804983992809345506778973608617787 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1213188935465400513666686322467420849965976644187726965902702772731496254965881205990685848857804880575940850289324316377044186952575709927620344646931590948667 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanH0) + ((q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G011082P07AtanUp - q11EdgeS001G011082P07AtanDown)) = N3.frac (1213188935465400513666686322467420849965976644187726965902702772731496254965881205990685848857804880575940850289324316377044186952575709927620344646931590948667) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G011082P07AtanSeries.lo = N3.frac (1213188935449773227693842635842626019229207836333182971178568214308051894365497399840060273427576788929639179597828711370641911481310748756245789983884498688197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_938d7b9f74036653
  have hBridge52 : q11EdgeS001G011082P07AtanSeries.hi = N3.frac (1213188935465400513666686322467420849965976644187726965902702772731496254965881205990685848857804880575940850289324316377044186952575709927620344646931590948667) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_658f34d3ac239e1a
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1213188935449773227693842635842626019229207836333182971178568214308051894365497399840060273427576788929639179597828711370641911481310748756245789983884498688197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1213188935449773227693842635842626019229207836333182971178568214308051894365497399840060273427576788929639179597828711370641911481310748756245789983884498688197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanH0) - ((q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanP6) / (13 : Rat))) = q11EdgeS001G011082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1213188935465400513666686322467420849965976644187726965902702772731496254965881205990685848857804880575940850289324316377044186952575709927620344646931590948667 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1213188935465400513666686322467420849965976644187726965902702772731496254965881205990685848857804880575940850289324316377044186952575709927620344646931590948667 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanH0) + ((q11EdgeS001G011082P07AtanDown * q11EdgeS001G011082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G011082P07AtanUp - q11EdgeS001G011082P07AtanDown)) = q11EdgeS001G011082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4d7d5cc3f94c406f : q11EdgeS001G011082P07AtanShifted.lo = N3.frac (1213188935449773227693842635842626019229207836333182971178568214308051894365497399840060273427576788929639179597828711370641911481310748756245789983884498688197) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c5fb3dd584f5f037 : q11EdgeS001G011082P07AtanShifted.hi = N3.frac (1213188935465400513666686322467420849965976644187726965902702772731496254965881205990685848857804880575940850289324316377044186952575709927620344646931590948667) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P07AtanShifted_exact : atanS q11EdgeS001G011082P07AtanReduced = q11EdgeS001G011082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G011082P07AtanReduced q11EdgeS001G011082P07AtanRatio q11EdgeS001G011082P07AtanIndex q11EdgeS001G011082P07AtanSeries q11EdgeS001G011082P07AtanShifted
    q11EdgeS001G011082P07AtanIndex_exact q11EdgeS001G011082P07AtanRatio_exact q11EdgeS001G011082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P07AtanSeries.lo = N3.frac (1213188935449773227693842635842626019229207836333182971178568214308051894365497399840060273427576788929639179597828711370641911481310748756245789983884498688197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_938d7b9f74036653
  have hBridge5 : q11EdgeS001G011082P07AtanSeries.hi = N3.frac (1213188935465400513666686322467420849965976644187726965902702772731496254965881205990685848857804880575940850289324316377044186952575709927620344646931590948667) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_658f34d3ac239e1a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1213188935449773227693842635842626019229207836333182971178568214308051894365497399840060273427576788929639179597828711370641911481310748756245789983884498688197 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1213188935449773227693842635842626019229207836333182971178568214308051894365497399840060273427576788929639179597828711370641911481310748756245789983884498688197 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G011082P07AtanSeries.lo) = N3.frac (1213188935449773227693842635842626019229207836333182971178568214308051894365497399840060273427576788929639179597828711370641911481310748756245789983884498688197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1213188935465400513666686322467420849965976644187726965902702772731496254965881205990685848857804880575940850289324316377044186952575709927620344646931590948667 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1213188935465400513666686322467420849965976644187726965902702772731496254965881205990685848857804880575940850289324316377044186952575709927620344646931590948667 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G011082P07AtanSeries.hi) = N3.frac (1213188935465400513666686322467420849965976644187726965902702772731496254965881205990685848857804880575940850289324316377044186952575709927620344646931590948667) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G011082P07AtanShifted.lo = N3.frac (1213188935449773227693842635842626019229207836333182971178568214308051894365497399840060273427576788929639179597828711370641911481310748756245789983884498688197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d7d5cc3f94c406f
  have hBridge17 : q11EdgeS001G011082P07AtanShifted.hi = N3.frac (1213188935465400513666686322467420849965976644187726965902702772731496254965881205990685848857804880575940850289324316377044186952575709927620344646931590948667) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5fb3dd584f5f037
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1213188935449773227693842635842626019229207836333182971178568214308051894365497399840060273427576788929639179597828711370641911481310748756245789983884498688197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1213188935449773227693842635842626019229207836333182971178568214308051894365497399840060273427576788929639179597828711370641911481310748756245789983884498688197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G011082P07AtanSeries.lo) = q11EdgeS001G011082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1213188935465400513666686322467420849965976644187726965902702772731496254965881205990685848857804880575940850289324316377044186952575709927620344646931590948667 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1213188935465400513666686322467420849965976644187726965902702772731496254965881205990685848857804880575940850289324316377044186952575709927620344646931590948667 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G011082P07AtanSeries.hi) = q11EdgeS001G011082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G011082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_53dd3f6022195039 : q11EdgeS001G011082P07AtanPositive.lo = N3.frac (491557434725090314368000409056598012445319662359715134367440684541378436101215884626051676564605134051728712171705731743387873788888420586877206900363704084108109859743218673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ea1eb762efcdbc01 : q11EdgeS001G011082P07AtanPositive.hi = N3.frac (491557434725388381194987474702715777581952197180329947740152216516485390094735324899025398727090090087313833292068434210840031678589326680618891690744058903714410834188420111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G011082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G011082P07AtanPositive_exact : atanP q11EdgeS001G011082P07AtanMagnitude = q11EdgeS001G011082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G011082P07AtanMagnitude q11EdgeS001G011082P07AtanReduced q11EdgeS001G011082P07AtanShifted q11EdgeS001G011082P07AtanPositive
    q11EdgeS001G011082P07AtanReduced_exact q11EdgeS001G011082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P07AtanMagnitude = N3.frac (799630185830821487363) (56563802931250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (56563802931250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56563802931249999999 rfl
  have hInt7 : (1 : Int) * 56563802931250000000 < (799630185830821487363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 743066382899571487362 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G011082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G011082P07AtanShifted.lo = N3.frac (1213188935449773227693842635842626019229207836333182971178568214308051894365497399840060273427576788929639179597828711370641911481310748756245789983884498688197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d7d5cc3f94c406f
  have hBridge24 : q11EdgeS001G011082P07AtanShifted.hi = N3.frac (1213188935465400513666686322467420849965976644187726965902702772731496254965881205990685848857804880575940850289324316377044186952575709927620344646931590948667) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5fb3dd584f5f037
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1213188935465400513666686322467420849965976644187726965902702772731496254965881205990685848857804880575940850289324316377044186952575709927620344646931590948667 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (491557434725090314368000409056598012445319662359715134367440684541378436101215884626051676564605134051728712171705731743387873788888420586877206900363704084108109859743218673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G011082P07AtanShifted.hi) = N3.frac (491557434725090314368000409056598012445319662359715134367440684541378436101215884626051676564605134051728712171705731743387873788888420586877206900363704084108109859743218673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1213188935449773227693842635842626019229207836333182971178568214308051894365497399840060273427576788929639179597828711370641911481310748756245789983884498688197 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (491557434725388381194987474702715777581952197180329947740152216516485390094735324899025398727090090087313833292068434210840031678589326680618891690744058903714410834188420111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G011082P07AtanShifted.lo) = N3.frac (491557434725388381194987474702715777581952197180329947740152216516485390094735324899025398727090090087313833292068434210840031678589326680618891690744058903714410834188420111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G011082P07AtanPositive.lo = N3.frac (491557434725090314368000409056598012445319662359715134367440684541378436101215884626051676564605134051728712171705731743387873788888420586877206900363704084108109859743218673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53dd3f6022195039
  have hBridge46 : q11EdgeS001G011082P07AtanPositive.hi = N3.frac (491557434725388381194987474702715777581952197180329947740152216516485390094735324899025398727090090087313833292068434210840031678589326680618891690744058903714410834188420111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea1eb762efcdbc01
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (491557434725090314368000409056598012445319662359715134367440684541378436101215884626051676564605134051728712171705731743387873788888420586877206900363704084108109859743218673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (491557434725090314368000409056598012445319662359715134367440684541378436101215884626051676564605134051728712171705731743387873788888420586877206900363704084108109859743218673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G011082P07AtanShifted.hi) = q11EdgeS001G011082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (491557434725388381194987474702715777581952197180329947740152216516485390094735324899025398727090090087313833292068434210840031678589326680618891690744058903714410834188420111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (491557434725388381194987474702715777581952197180329947740152216516485390094735324899025398727090090087313833292068434210840031678589326680618891690744058903714410834188420111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G011082P07AtanShifted.lo) = q11EdgeS001G011082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G011082P07AtanValue_exact : atanI q11EdgeS001G011082P07AtanArgument = q11EdgeS001G011082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G011082P07AtanArgument q11EdgeS001G011082P07AtanMagnitude q11EdgeS001G011082P07AtanPositive q11EdgeS001G011082P07AtanValue
    q11EdgeS001G011082P07AtanMagnitude_exact q11EdgeS001G011082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P07AtanArgument = N3.frac (799630185830821487363) (56563802931250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (56563802931250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56563802931249999999 rfl
  have hInt7 : (0 : Int) * 56563802931250000000 ≤ (799630185830821487363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799630185830821487363 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G011082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G011082P07AtanPositive.lo = N3.frac (491557434725090314368000409056598012445319662359715134367440684541378436101215884626051676564605134051728712171705731743387873788888420586877206900363704084108109859743218673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53dd3f6022195039
  have hBridge10 : q11EdgeS001G011082P07AtanPositive.hi = N3.frac (491557434725388381194987474702715777581952197180329947740152216516485390094735324899025398727090090087313833292068434210840031678589326680618891690744058903714410834188420111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea1eb762efcdbc01
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1649461511606 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (491557434725090314368000409056598012445319662359715134367440684541378436101215884626051676564605134051728712171705731743387873788888420586877206900363704084108109859743218673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 235852441796608055317589481089570020742513742733461590050664828851078665815278029080331718280351991819698686293232821062606386704656622433065060094071699448901416527748661248 rfl
  have hInt13 : (491557434725090314368000409056598012445319662359715134367440684541378436101215884626051676564605134051728712171705731743387873788888420586877206900363704084108109859743218673 : Int) * 1099511627776 < ((1649461511606 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 91813958053795745870730807562872654394372126075449195376612637095344327204829893863483617961471014311105070787935942045416260675586505411573125517624838151098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G011082P07AtanPositive.lo) = N3.frac (1649461511606) 1099511627776 := root129_rdn_cert (1649461511606 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1649461511608 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (491557434725388381194987474702715777581952197180329947740152216516485390094735324899025398727090090087313833292068434210840031678589326680618891690744058903714410834188420111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 235913984072780168389982312807228753380821486453059905459906660016359202432917141083917153836521289345006738718757838663388064236450984924232148360145985727319828135344603135 rfl
  have hInt17 : (491557434725388381194987474702715777581952197180329947740152216516485390094735324899025398727090090087313833292068434210840031678589326680618891690744058903714410834188420111 : Int) * 1099511627776 ≤ (1649461511608 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 91752415777623632798337975845213921756064382355850879967370805930063790587190781859898182405301716785797018362410924444634583143792142920406037251550551872680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G011082P07AtanPositive.hi) = N3.frac (1649461511608) 1099511627776 := root129_rup_cert (1649461511608 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G011082P07AtanValue.lo = N3.frac (824730755803) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G011082P07AtanValue.hi = N3.frac (206182688951) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1649461511606 : Int) * 549755813888 = (824730755803 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G011082P07AtanPositive.lo) = q11EdgeS001G011082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1649461511608 : Int) * 137438953472 = (206182688951 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G011082P07AtanPositive.hi) = q11EdgeS001G011082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G011082P07 : EV := ⟨⟨((-908097337837 : Rat) / 1099511627776), ((-454048668917 : Rat) / 549755813888)⟩, ⟨((67986295455 : Rat) / 274877906944), ((271945181821 : Rat) / 1099511627776)⟩, ⟨((824730755803 : Rat) / 549755813888), ((206182688951 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G011082P07AtU_exact : edge q11EdgeS001G011082P07U q11EdgeS001G011082Y = q11EdgeS001G011082P07 := by
  refine q11Edge082_exact q11EdgeS001G011082P07U q11EdgeS001G011082Y q11EdgeS001G011082P07LogArgument q11EdgeS001G011082P07AtanArgument q11EdgeS001G011082P07LogValue q11EdgeS001G011082P07AtanValue q11EdgeS001G011082P07
    q11EdgeS001G011082P07LogArgument_exact q11EdgeS001G011082P07AtanArgument_exact q11EdgeS001G011082P07LogValue_exact q11EdgeS001G011082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G011082P07U = N3.frac (799630185830821487363) (625976171713596700625) := rfl
  have hBridge5 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := rfl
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
  have hInt17 : 0 < (625976171713596700625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625976171713596700624 rfl
  have hInt18 : (0 : Int) * 625976171713596700625 ≤ (799630185830821487363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799630185830821487363 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G011082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001561874741754721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001561874741754720 rfl
  have hInt22 : (0 : Int) * 1001561874741754721 ≤ (90502084690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90502084690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G011082P07LogValue.lo = N3.frac (67986295455) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G011082P07LogValue.hi = N3.frac (271945181821) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (67986295455 : Int) * (274877906944 : Int) = (67986295455 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P07LogValue.lo) = N3.frac (67986295455) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (271945181821 : Int) * (1099511627776 : Int) = (271945181821 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P07LogValue.hi) = N3.frac (271945181821) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G011082P07AtanValue.lo = N3.frac (824730755803) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G011082P07AtanValue.hi = N3.frac (206182688951) (137438953472) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((67986295455 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-206891611489 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P07LogValue.lo) - (1 : Rat)) = N3.frac (-206891611489) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625976171713596700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172067019877451398893944176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (799630185830821487363 : Int) * (-206891611489 : Int) * (172067019877451398893944176640000 : Int) = (-165436777741787191845218919113507 : Int) * 625976171713596700625 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P07LogValue.lo) - (1 : Rat))) = N3.frac (-165436777741787191845218919113507) (172067019877451398893944176640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4301675496936284972348604416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (90502084690000000 : Int) * (824730755803 : Int) * (4301675496936284972348604416 : Int) = (583123849282271991844296875 : Int) * 1001561874741754721 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G011082Y * q11EdgeS001G011082P07AtanValue.lo) = N3.frac (583123849282271991844296875) (4301675496936284972348604416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172067019877451398893944176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4301675496936284972348604416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172067019877451398893944176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-165436777741787191845218919113507 : Int) * 4301675496936284972348604416 + (583123849282271991844296875 : Int) * 172067019877451398893944176640000) * (172067019877451398893944176640000 : Int) = (-142111823770496312171447044113507 : Int) * 172067019877451398893944176640000 * 4301675496936284972348604416 := rfl
  have hBridge57 : ((q11EdgeS001G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P07AtanValue.lo)) = N3.frac (-142111823770496312171447044113507) (172067019877451398893944176640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((271945181821 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-827566445955 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P07LogValue.hi) - (1 : Rat)) = N3.frac (-827566445955) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625976171713596700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (137653615901961119115155341312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (799630185830821487363 : Int) * (-827566445955 : Int) * (137653615901961119115155341312000 : Int) = (-132349422193269827439008970993333 : Int) * 625976171713596700625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P07LogValue.hi) - (1 : Rat))) = N3.frac (-132349422193269827439008970993333) (137653615901961119115155341312000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001561874741754721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075418874234071243087151104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (90502084690000000 : Int) * (206182688951 : Int) * (1075418874234071243087151104 : Int) = (145780962320744759845234375 : Int) * 1001561874741754721 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G011082Y * q11EdgeS001G011082P07AtanValue.hi) = N3.frac (145780962320744759845234375) (1075418874234071243087151104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (137653615901961119115155341312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075418874234071243087151104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (137653615901961119115155341312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-132349422193269827439008970993333 : Int) * 1075418874234071243087151104 + (145780962320744759845234375 : Int) * 137653615901961119115155341312000) * (137653615901961119115155341312000 : Int) = (-113689459016214498178818970993333 : Int) * 137653615901961119115155341312000 * 1075418874234071243087151104 := rfl
  have hBridge77 : ((q11EdgeS001G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P07AtanValue.hi)) = N3.frac (-113689459016214498178818970993333) (137653615901961119115155341312000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172067019877451398893944176640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-908097337837 : Int) * 172067019877451398893944176640000 ≤ (-142111823770496312171447044113507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145327280909492445047123049709568 rfl
  have hInt80 : (-142111823770496312171447044113507 : Int) * 1099511627776 < ((-908097337837 : Int)+1) * 172067019877451398893944176640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26739738967958953846821126930431 rfl
  have hBridge81 : (rdn ((q11EdgeS001G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P07AtanValue.lo))) = N3.frac (-908097337837) 1099511627776 := root129_rdn_cert (-908097337837 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (137653615901961119115155341312000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-908097337834 : Int)-1) * 137653615901961119115155341312000 < (-113689459016214498178818970993333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41672153985661925799101665902591 rfl
  have hInt84 : (-113689459016214498178818970993333 : Int) * 1099511627776 ≤ (-908097337834 : Int) * 137653615901961119115155341312000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95981461916299193316053675409408 rfl
  have hBridge85 : (rup ((q11EdgeS001G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P07AtanValue.hi))) = N3.frac (-908097337834) 1099511627776 := root129_rup_cert (-908097337834 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G011082P07.g.lo = N3.frac (-908097337837) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-908097337837 : Int) * 1099511627776 = (-908097337837 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P07AtanValue.lo))) = q11EdgeS001G011082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G011082P07.g.hi = N3.frac (-454048668917) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-908097337834 : Int) * 549755813888 = (-454048668917 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G011082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G011082Y * q11EdgeS001G011082P07AtanValue.hi))) = q11EdgeS001G011082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G011082P07.l.lo = N3.frac (67986295455) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (67986295455 : Int) * 274877906944 = (67986295455 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P07LogValue.lo) = q11EdgeS001G011082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G011082P07.l.hi = N3.frac (271945181821) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (271945181821 : Int) * 1099511627776 = (271945181821 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G011082P07LogValue.hi) = q11EdgeS001G011082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G011082P07.a.lo = N3.frac (824730755803) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (824730755803 : Int) * 549755813888 = (824730755803 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G011082P07AtanValue.lo = q11EdgeS001G011082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G011082P07.a.hi = N3.frac (206182688951) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (206182688951 : Int) * 137438953472 = (206182688951 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G011082P07AtanValue.hi = q11EdgeS001G011082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G011082P07_exact : edge (q11EdgeS001G011082X - pinnedEdge 7) q11EdgeS001G011082Y = q11EdgeS001G011082P07 := by
  rw [q11EdgeS001G011082P07U_exact]
  exact q11EdgeS001G011082P07AtU_exact

end Li2Lean.P0.Q11Data
end
