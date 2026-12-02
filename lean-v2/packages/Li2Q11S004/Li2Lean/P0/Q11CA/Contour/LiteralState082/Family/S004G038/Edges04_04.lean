/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G038.Coordinates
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
def q11EdgeS004G038082P04U : Rat := ((257103334275688139731 : Rat) / 282400206314498845000)
def q11EdgeS004G038082P04LogArgument : Rat := ((152525108882448914427099876696339380752361 : Rat) / 79749876526471513328433663506334025000000)
def q11EdgeS004G038082P04AtanArgument : Rat := ((257103334275688139731 : Rat) / 293977863770000000000)
theorem q11EdgeS004G038082P04U_exact : q11EdgeS004G038082X - pinnedEdge 4 = q11EdgeS004G038082P04U := by
  have hBridge1 : q11EdgeS004G038082X = N3.frac (468903489011562273481) (282400206314498845000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((468903489011562273481 : Int) * 32 - (24 : Int) * 282400206314498845000) * (282400206314498845000 : Int) = (257103334275688139731 : Int) * 282400206314498845000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G038082X - pinnedEdge 4) = N3.frac (257103334275688139731) (282400206314498845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G038082P04U = N3.frac (257103334275688139731) (282400206314498845000) := rfl
  have hInt9 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (257103334275688139731 : Int) * 282400206314498845000 = (257103334275688139731 : Int) * 282400206314498845000 := rfl
  have hBridge12 : (q11EdgeS004G038082X - pinnedEdge 4) = q11EdgeS004G038082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G038082P04LogArgument_exact : q11EdgeS004G038082P04U ^ 2 + q11EdgeS004G038082Y ^ 2 = q11EdgeS004G038082P04LogArgument := by
  have hBridge1 : q11EdgeS004G038082P04U = N3.frac (257103334275688139731) (282400206314498845000) := rfl
  have hInt2 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (257103334275688139731 : Int) * (257103334275688139731 : Int) * (79749876526471513328433663506334025000000 : Int) = (66102124495676235814199876696339380752361 : Int) * 282400206314498845000 * 282400206314498845000 := rfl
  have hBridge6 : (q11EdgeS004G038082P04U * q11EdgeS004G038082P04U) = N3.frac (66102124495676235814199876696339380752361) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P04U ^ 2) = (q11EdgeS004G038082P04U * q11EdgeS004G038082P04U) := pow_two q11EdgeS004G038082P04U
  have hBridge8 : (q11EdgeS004G038082P04U ^ 2) = N3.frac (66102124495676235814199876696339380752361) (79749876526471513328433663506334025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := rfl
  have hInt10 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3189995061058860533137346540253361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58795572754000000 : Int) * (58795572754000000 : Int) * (3189995061058860533137346540253361 : Int) = (3456919375470907144516000000000000 : Int) * 56480041262899769 * 56480041262899769 := rfl
  have hBridge14 : (q11EdgeS004G038082Y * q11EdgeS004G038082Y) = N3.frac (3456919375470907144516000000000000) (3189995061058860533137346540253361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G038082Y ^ 2) = (q11EdgeS004G038082Y * q11EdgeS004G038082Y) := pow_two q11EdgeS004G038082Y
  have hBridge16 : (q11EdgeS004G038082Y ^ 2) = N3.frac (3456919375470907144516000000000000) (3189995061058860533137346540253361) := hBridge15.trans hBridge14
  have hInt17 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3189995061058860533137346540253361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((66102124495676235814199876696339380752361 : Int) * 3189995061058860533137346540253361 + (3456919375470907144516000000000000 : Int) * 79749876526471513328433663506334025000000) * (79749876526471513328433663506334025000000 : Int) = (152525108882448914427099876696339380752361 : Int) * 79749876526471513328433663506334025000000 * 3189995061058860533137346540253361 := rfl
  have hBridge21 : ((q11EdgeS004G038082P04U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = N3.frac (152525108882448914427099876696339380752361) (79749876526471513328433663506334025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G038082P04LogArgument = N3.frac (152525108882448914427099876696339380752361) (79749876526471513328433663506334025000000) := rfl
  have hInt23 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (152525108882448914427099876696339380752361 : Int) * 79749876526471513328433663506334025000000 = (152525108882448914427099876696339380752361 : Int) * 79749876526471513328433663506334025000000 := rfl
  have hBridge26 : ((q11EdgeS004G038082P04U ^ 2) + (q11EdgeS004G038082Y ^ 2)) = q11EdgeS004G038082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G038082P04AtanArgument_exact : q11EdgeS004G038082P04U / q11EdgeS004G038082Y = q11EdgeS004G038082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G038082P04U = N3.frac (257103334275688139731) (282400206314498845000) := rfl
  have hBridge2 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := rfl
  have hInt3 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58795572754000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (257103334275688139731 : Int) * 56480041262899769 * (293977863770000000000 : Int) = (257103334275688139731 : Int) * 282400206314498845000 * (58795572754000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G038082P04U / q11EdgeS004G038082Y) = N3.frac (257103334275688139731) (293977863770000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G038082P04AtanArgument = N3.frac (257103334275688139731) (293977863770000000000) := rfl
  have hInt10 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (257103334275688139731 : Int) * 293977863770000000000 = (257103334275688139731 : Int) * 293977863770000000000 := rfl
  have hBridge13 : (q11EdgeS004G038082P04U / q11EdgeS004G038082Y) = q11EdgeS004G038082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G038082P04LogK : Int := 1
def q11EdgeS004G038082P04LogDown : Rat := ((1051431914683 : Rat) / 1099511627776)
def q11EdgeS004G038082P04LogUp : Rat := ((262857978671 : Rat) / 274877906944)
def q11EdgeS004G038082P04LogY : Rat := ((-48079713093 : Rat) / 2150943542459)
theorem q11EdgeS004G038082P04LogK_exact : logRed q11EdgeS004G038082P04LogArgument = q11EdgeS004G038082P04LogK := by
  have hBridge1 : q11EdgeS004G038082P04LogArgument = N3.frac (152525108882448914427099876696339380752361) (79749876526471513328433663506334025000000) := rfl
  have hInt2 : (79749876526471513328433663506334025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5583323018633759108979040715270126878759 : Int) * 152525108882448914427099876696339380752361 + (10678348211113849439454053374170012403602 : Int) * 79749876526471513328433663506334025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G038082P04LogArgument.num = (152525108882448914427099876696339380752361 : Int) ∧ q11EdgeS004G038082P04LogArgument.den = (79749876526471513328433663506334025000000 : Nat) := N3.canonical hInt2 (-5583323018633759108979040715270126878759) (10678348211113849439454053374170012403602) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 152525108882448914427099876696339380752361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (152525108882448914427099876696339380752361 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 152525108882448914427099876696339380752361 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 79749876526471513328433663506334025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (79749876526471513328433663506334025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 79749876526471513328433663506334025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (159499753052943026656867327012668050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (152525108882448914427099876696339380752361 : Int) * 1 * (159499753052943026656867327012668050000000 : Int) = (152525108882448914427099876696339380752361 : Int) * 79749876526471513328433663506334025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G038082P04LogArgument / pow2z (1 : Int)) = N3.frac (152525108882448914427099876696339380752361) (159499753052943026656867327012668050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (159499753052943026656867327012668050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159499753052943026656867327012668049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (152525108882448914427099876696339380752361 : Int) * 3 ≤ (4 : Int) * 159499753052943026656867327012668050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180423685564425363346169677961654057742917 rfl
  have hBridge42 : (q11EdgeS004G038082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (159499753052943026656867327012668050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159499753052943026656867327012668049999999 rfl
  have hInt45 : (2 : Int) * 159499753052943026656867327012668050000000 ≤ (152525108882448914427099876696339380752361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138575820541460689967564976063682042257083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G038082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 135 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G038082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G038082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 152525108882448914427099876696339380752361 : Int) - (Nat.log2 79749876526471513328433663506334025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G038082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G038082P04LogDown_exact : rdn (q11EdgeS004G038082P04LogArgument / pow2z q11EdgeS004G038082P04LogK) = q11EdgeS004G038082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G038082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G038082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P04LogArgument = N3.frac (152525108882448914427099876696339380752361) (79749876526471513328433663506334025000000) := rfl
  have hInt10 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (159499753052943026656867327012668050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (152525108882448914427099876696339380752361 : Int) * 1 * (159499753052943026656867327012668050000000 : Int) = (152525108882448914427099876696339380752361 : Int) * 79749876526471513328433663506334025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P04LogArgument / pow2z q11EdgeS004G038082P04LogK) = N3.frac (152525108882448914427099876696339380752361) (159499753052943026656867327012668050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (159499753052943026656867327012668050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1051431914683 : Int) * 159499753052943026656867327012668050000000 ≤ (152525108882448914427099876696339380752361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131480952961593821687147383760308515179136 rfl
  have hInt18 : (152525108882448914427099876696339380752361 : Int) * 1099511627776 < ((1051431914683 : Int)+1) * 159499753052943026656867327012668050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28018800091349204969719943252359534820863 rfl
  have hBridge19 : (rdn (q11EdgeS004G038082P04LogArgument / pow2z q11EdgeS004G038082P04LogK)) = N3.frac (1051431914683) 1099511627776 := root129_rdn_cert (1051431914683 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082P04LogDown = N3.frac (1051431914683) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1051431914683 : Int) * 1099511627776 = (1051431914683 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G038082P04LogArgument / pow2z q11EdgeS004G038082P04LogK)) = q11EdgeS004G038082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082P04LogUp_exact : rup (q11EdgeS004G038082P04LogArgument / pow2z q11EdgeS004G038082P04LogK) = q11EdgeS004G038082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G038082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G038082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G038082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P04LogArgument = N3.frac (152525108882448914427099876696339380752361) (79749876526471513328433663506334025000000) := rfl
  have hInt10 : (79749876526471513328433663506334025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (159499753052943026656867327012668050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (152525108882448914427099876696339380752361 : Int) * 1 * (159499753052943026656867327012668050000000 : Int) = (152525108882448914427099876696339380752361 : Int) * 79749876526471513328433663506334025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P04LogArgument / pow2z q11EdgeS004G038082P04LogK) = N3.frac (152525108882448914427099876696339380752361) (159499753052943026656867327012668050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (159499753052943026656867327012668050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1051431914684 : Int)-1) * 159499753052943026656867327012668050000000 < (152525108882448914427099876696339380752361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131480952961593821687147383760308515179135 rfl
  have hInt18 : (152525108882448914427099876696339380752361 : Int) * 1099511627776 ≤ (1051431914684 : Int) * 159499753052943026656867327012668050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28018800091349204969719943252359534820864 rfl
  have hBridge19 : (rup (q11EdgeS004G038082P04LogArgument / pow2z q11EdgeS004G038082P04LogK)) = N3.frac (1051431914684) 1099511627776 := root129_rup_cert (1051431914684 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G038082P04LogUp = N3.frac (262857978671) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1051431914684 : Int) * 274877906944 = (262857978671 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G038082P04LogArgument / pow2z q11EdgeS004G038082P04LogK)) = q11EdgeS004G038082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G038082P04LogY_exact : logCoordinate q11EdgeS004G038082P04LogDown = q11EdgeS004G038082P04LogY := by
  have hBridge1 : q11EdgeS004G038082P04LogDown = N3.frac (1051431914683) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1051431914683 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-48079713093 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G038082P04LogDown - (1 : Rat)) = N3.frac (-48079713093) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1051431914683 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2150943542459 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G038082P04LogDown + (1 : Rat)) = N3.frac (2150943542459) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-48079713093 : Int) * 1099511627776 * (2150943542459 : Int) = (-48079713093 : Int) * 1099511627776 * (2150943542459 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G038082P04LogDown - (1 : Rat)) / (q11EdgeS004G038082P04LogDown + (1 : Rat))) = N3.frac (-48079713093) (2150943542459) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G038082P04LogDown = ((q11EdgeS004G038082P04LogDown - (1 : Rat)) / (q11EdgeS004G038082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G038082P04LogDown = N3.frac (-48079713093) (2150943542459) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G038082P04LogY = N3.frac (-48079713093) (2150943542459) := rfl
  have hInt23 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-48079713093 : Int) * 2150943542459 = (-48079713093 : Int) * 2150943542459 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G038082P04LogDown = q11EdgeS004G038082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G038082P04LogH0 : Rat := ((816249991016966721103035945129942659294239974692503567198686228772263829765249000699253152720642557020750058512968151256844972 : Rat) / 816114026518893586129443009526610123881910215563952835972696504124260617144610300046444397428375442559375212794130969846299385)
def q11EdgeS004G038082P04LogH1 : Rat := ((176450561068911606538372937370043736172177185893988864406164488318256191531412183911250562636289385089 : Rat) / 529192979866977110358700786947671674532995794759672678201853710687645945291537117719128302564555934755)
def q11EdgeS004G038082P04LogH2 : Rat := ((7628160493586266347076404479928806368525396195547173192727320225419428001632 : Rat) / 38127189861638723287318327288547111301667926602922527131939025364253365707785)
def q11EdgeS004G038082P04LogH3 : Rat := ((235546979981882547105404496765657149250598986865735 : Rat) / 1648188084933618602000629947217976994058711771193597)
def q11EdgeS004G038082P04LogH4 : Rat := ((50912944280606738054073332 : Rat) / 458029254161761121640901419)
def q11EdgeS004G038082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082P04LogP1 : Rat := ((2311658811105195626649 : Rat) / 4626558122846071935766681)
def q11EdgeS004G038082P04LogP2 : Rat := ((5343766458960286515454720628544075798969201 : Rat) / 21405040064072968857151038275558142779983269755761)
def q11EdgeS004G038082P04LogP3 : Rat := ((12352964819343957083851627693515214882243939419469131447445837449 : Rat) / 99031661978282398148878772178044444939397211955642927615426039907151599241)
def q11EdgeS004G038082P04LogP4 : Rat := ((28555839967908959507635419616913188658855505553519584603518802137780430419934146578401 : Rat) / 458175740144568926717489858829152964963632722735647340434505377218741078174491011012232296592689121)
def q11EdgeS004G038082P04LogP5 : Rat := ((66011359070326652971580382578706891652177852988654044599630372875827100564950853193720088711838912403408249 : Rat) / 2119776692256866457479072752017169152940026533932345028500510400322754849726260519601154279034741409245130422841898622977401)
def q11EdgeS004G038082P04LogP6 : Rat := ((152595739827949482273248286303290843407421515231730601420263378510347637321997881675337279866024649593537630806351088436930827601 : Rat) / 9807270074180783588530030720786026765773994374499753941976052674171554073100417718117041999319270357637570206897769360599389623732096803503871776081)
theorem q11EdgeS004G038082P04LogH6_exact : hsum (q11EdgeS004G038082P04LogY ^ 2) 6 0 = q11EdgeS004G038082P04LogH6 := by
  have hBridge1 : q11EdgeS004G038082P04LogY = N3.frac (-48079713093) (2150943542459) := rfl
  have hInt2 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-48079713093 : Int) * (-48079713093 : Int) * (4626558122846071935766681 : Int) = (2311658811105195626649 : Int) * 2150943542459 * 2150943542459 := rfl
  have hBridge6 : (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogY) = N3.frac (2311658811105195626649) (4626558122846071935766681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P04LogY ^ 2) = (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogY) := pow_two q11EdgeS004G038082P04LogY
  have hBridge8 : (q11EdgeS004G038082P04LogY ^ 2) = N3.frac (2311658811105195626649) (4626558122846071935766681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G038082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G038082P04LogH5_exact : hsum (q11EdgeS004G038082P04LogY ^ 2) 5 1 = q11EdgeS004G038082P04LogH5 := by
  have hBridge1 : q11EdgeS004G038082P04LogY = N3.frac (-48079713093) (2150943542459) := rfl
  have hInt2 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-48079713093 : Int) * (-48079713093 : Int) * (4626558122846071935766681 : Int) = (2311658811105195626649 : Int) * 2150943542459 * 2150943542459 := rfl
  have hBridge6 : (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogY) = N3.frac (2311658811105195626649) (4626558122846071935766681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P04LogY ^ 2) = (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogY) := pow_two q11EdgeS004G038082P04LogY
  have hBridge8 : (q11EdgeS004G038082P04LogY ^ 2) = N3.frac (2311658811105195626649) (4626558122846071935766681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2311658811105195626649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4626558122846071935766681 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G038082P04LogY ^ 2) * q11EdgeS004G038082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082P04LogY ^ 2) * q11EdgeS004G038082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G038082P04LogY ^ 2) * q11EdgeS004G038082P04LogH6)) = q11EdgeS004G038082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P04LogY ^ 2) 5 0 q11EdgeS004G038082P04LogH6 q11EdgeS004G038082P04LogH5 q11EdgeS004G038082P04LogH6_exact hBridge32
theorem q11EdgeS004G038082P04LogH4_exact : hsum (q11EdgeS004G038082P04LogY ^ 2) 4 2 = q11EdgeS004G038082P04LogH4 := by
  have hBridge1 : q11EdgeS004G038082P04LogY = N3.frac (-48079713093) (2150943542459) := rfl
  have hInt2 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-48079713093 : Int) * (-48079713093 : Int) * (4626558122846071935766681 : Int) = (2311658811105195626649 : Int) * 2150943542459 * 2150943542459 := rfl
  have hBridge6 : (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogY) = N3.frac (2311658811105195626649) (4626558122846071935766681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P04LogY ^ 2) = (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogY) := pow_two q11EdgeS004G038082P04LogY
  have hBridge8 : (q11EdgeS004G038082P04LogY ^ 2) = N3.frac (2311658811105195626649) (4626558122846071935766681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P04LogH4 = N3.frac (50912944280606738054073332) (458029254161761121640901419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50892139351306791293433491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2311658811105195626649 : Int) * (1 : Int) * (50892139351306791293433491 : Int) = (2311658811105195626649 : Int) * 4626558122846071935766681 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G038082P04LogY ^ 2) * q11EdgeS004G038082P04LogH5) = N3.frac (2311658811105195626649) (50892139351306791293433491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50892139351306791293433491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (458029254161761121640901419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50892139351306791293433491 + (2311658811105195626649 : Int) * 9) * (458029254161761121640901419 : Int) = (50912944280606738054073332 : Int) * 9 * 50892139351306791293433491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082P04LogY ^ 2) * q11EdgeS004G038082P04LogH5)) = N3.frac (50912944280606738054073332) (458029254161761121640901419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (458029254161761121640901419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (458029254161761121640901419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50912944280606738054073332 : Int) * 458029254161761121640901419 = (50912944280606738054073332 : Int) * 458029254161761121640901419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G038082P04LogY ^ 2) * q11EdgeS004G038082P04LogH5)) = q11EdgeS004G038082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P04LogY ^ 2) 4 1 q11EdgeS004G038082P04LogH5 q11EdgeS004G038082P04LogH4 q11EdgeS004G038082P04LogH5_exact hBridge32
theorem q11EdgeS004G038082P04LogH3_exact : hsum (q11EdgeS004G038082P04LogY ^ 2) 3 3 = q11EdgeS004G038082P04LogH3 := by
  have hBridge1 : q11EdgeS004G038082P04LogY = N3.frac (-48079713093) (2150943542459) := rfl
  have hInt2 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-48079713093 : Int) * (-48079713093 : Int) * (4626558122846071935766681 : Int) = (2311658811105195626649 : Int) * 2150943542459 * 2150943542459 := rfl
  have hBridge6 : (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogY) = N3.frac (2311658811105195626649) (4626558122846071935766681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P04LogY ^ 2) = (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogY) := pow_two q11EdgeS004G038082P04LogY
  have hBridge8 : (q11EdgeS004G038082P04LogY ^ 2) = N3.frac (2311658811105195626649) (4626558122846071935766681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P04LogH3 = N3.frac (235546979981882547105404496765657149250598986865735) (1648188084933618602000629947217976994058711771193597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P04LogH4 = N3.frac (50912944280606738054073332) (458029254161761121640901419) := rfl
  have hInt19 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (458029254161761121640901419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (235455440704802657428661421031139570579815967313371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2311658811105195626649 : Int) * (50912944280606738054073332 : Int) * (235455440704802657428661421031139570579815967313371 : Int) = (13077039582841382391867962073939810111859936052 : Int) * 4626558122846071935766681 * 458029254161761121640901419 := rfl
  have hBridge23 : ((q11EdgeS004G038082P04LogY ^ 2) * q11EdgeS004G038082P04LogH4) = N3.frac (13077039582841382391867962073939810111859936052) (235455440704802657428661421031139570579815967313371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (235455440704802657428661421031139570579815967313371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1648188084933618602000629947217976994058711771193597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 235455440704802657428661421031139570579815967313371 + (13077039582841382391867962073939810111859936052 : Int) * 7) * (1648188084933618602000629947217976994058711771193597 : Int) = (235546979981882547105404496765657149250598986865735 : Int) * 7 * 235455440704802657428661421031139570579815967313371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082P04LogY ^ 2) * q11EdgeS004G038082P04LogH4)) = N3.frac (235546979981882547105404496765657149250598986865735) (1648188084933618602000629947217976994058711771193597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1648188084933618602000629947217976994058711771193597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1648188084933618602000629947217976994058711771193597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (235546979981882547105404496765657149250598986865735 : Int) * 1648188084933618602000629947217976994058711771193597 = (235546979981882547105404496765657149250598986865735 : Int) * 1648188084933618602000629947217976994058711771193597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G038082P04LogY ^ 2) * q11EdgeS004G038082P04LogH4)) = q11EdgeS004G038082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P04LogY ^ 2) 3 2 q11EdgeS004G038082P04LogH4 q11EdgeS004G038082P04LogH3 q11EdgeS004G038082P04LogH4_exact hBridge32
theorem q11EdgeS004G038082P04LogH2_exact : hsum (q11EdgeS004G038082P04LogY ^ 2) 2 4 = q11EdgeS004G038082P04LogH2 := by
  have hBridge1 : q11EdgeS004G038082P04LogY = N3.frac (-48079713093) (2150943542459) := rfl
  have hInt2 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-48079713093 : Int) * (-48079713093 : Int) * (4626558122846071935766681 : Int) = (2311658811105195626649 : Int) * 2150943542459 * 2150943542459 := rfl
  have hBridge6 : (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogY) = N3.frac (2311658811105195626649) (4626558122846071935766681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P04LogY ^ 2) = (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogY) := pow_two q11EdgeS004G038082P04LogY
  have hBridge8 : (q11EdgeS004G038082P04LogY ^ 2) = N3.frac (2311658811105195626649) (4626558122846071935766681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P04LogH2 = N3.frac (7628160493586266347076404479928806368525396195547173192727320225419428001632) (38127189861638723287318327288547111301667926602922527131939025364253365707785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P04LogH3 = N3.frac (235546979981882547105404496765657149250598986865735) (1648188084933618602000629947217976994058711771193597) := rfl
  have hInt19 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1648188084933618602000629947217976994058711771193597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7625437972327744657463665457709422260333585320584505426387805072850673141557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2311658811105195626649 : Int) * (235546979981882547105404496765657149250598986865735 : Int) * (7625437972327744657463665457709422260333585320584505426387805072850673141557 : Int) = (544504251704337922547804443876821638362174992533553267903030513750972015 : Int) * 4626558122846071935766681 * 1648188084933618602000629947217976994058711771193597 := rfl
  have hBridge23 : ((q11EdgeS004G038082P04LogY ^ 2) * q11EdgeS004G038082P04LogH3) = N3.frac (544504251704337922547804443876821638362174992533553267903030513750972015) (7625437972327744657463665457709422260333585320584505426387805072850673141557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7625437972327744657463665457709422260333585320584505426387805072850673141557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38127189861638723287318327288547111301667926602922527131939025364253365707785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7625437972327744657463665457709422260333585320584505426387805072850673141557 + (544504251704337922547804443876821638362174992533553267903030513750972015 : Int) * 5) * (38127189861638723287318327288547111301667926602922527131939025364253365707785 : Int) = (7628160493586266347076404479928806368525396195547173192727320225419428001632 : Int) * 5 * 7625437972327744657463665457709422260333585320584505426387805072850673141557 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082P04LogY ^ 2) * q11EdgeS004G038082P04LogH3)) = N3.frac (7628160493586266347076404479928806368525396195547173192727320225419428001632) (38127189861638723287318327288547111301667926602922527131939025364253365707785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38127189861638723287318327288547111301667926602922527131939025364253365707785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38127189861638723287318327288547111301667926602922527131939025364253365707785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7628160493586266347076404479928806368525396195547173192727320225419428001632 : Int) * 38127189861638723287318327288547111301667926602922527131939025364253365707785 = (7628160493586266347076404479928806368525396195547173192727320225419428001632 : Int) * 38127189861638723287318327288547111301667926602922527131939025364253365707785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G038082P04LogY ^ 2) * q11EdgeS004G038082P04LogH3)) = q11EdgeS004G038082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P04LogY ^ 2) 2 3 q11EdgeS004G038082P04LogH3 q11EdgeS004G038082P04LogH2 q11EdgeS004G038082P04LogH3_exact hBridge32
theorem q11EdgeS004G038082P04LogH1_exact : hsum (q11EdgeS004G038082P04LogY ^ 2) 1 5 = q11EdgeS004G038082P04LogH1 := by
  have hBridge1 : q11EdgeS004G038082P04LogY = N3.frac (-48079713093) (2150943542459) := rfl
  have hInt2 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-48079713093 : Int) * (-48079713093 : Int) * (4626558122846071935766681 : Int) = (2311658811105195626649 : Int) * 2150943542459 * 2150943542459 := rfl
  have hBridge6 : (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogY) = N3.frac (2311658811105195626649) (4626558122846071935766681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P04LogY ^ 2) = (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogY) := pow_two q11EdgeS004G038082P04LogY
  have hBridge8 : (q11EdgeS004G038082P04LogY ^ 2) = N3.frac (2311658811105195626649) (4626558122846071935766681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P04LogH1 = N3.frac (176450561068911606538372937370043736172177185893988864406164488318256191531412183911250562636289385089) (529192979866977110358700786947671674532995794759672678201853710687645945291537117719128302564555934755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P04LogH2 = N3.frac (7628160493586266347076404479928806368525396195547173192727320225419428001632) (38127189861638723287318327288547111301667926602922527131939025364253365707785) := rfl
  have hInt19 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38127189861638723287318327288547111301667926602922527131939025364253365707785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176397659955659036786233595649223891510998598253224226067284570229215315097179039239709434188185311585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2311658811105195626649 : Int) * (7628160493586266347076404479928806368525396195547173192727320225419428001632 : Int) * (176397659955659036786233595649223891510998598253224226067284570229215315097179039239709434188185311585 : Int) = (17633704417523250713113906939948220392862546921546112959972696346958811411048223847042816034691168 : Int) * 4626558122846071935766681 * 38127189861638723287318327288547111301667926602922527131939025364253365707785 := rfl
  have hBridge23 : ((q11EdgeS004G038082P04LogY ^ 2) * q11EdgeS004G038082P04LogH2) = N3.frac (17633704417523250713113906939948220392862546921546112959972696346958811411048223847042816034691168) (176397659955659036786233595649223891510998598253224226067284570229215315097179039239709434188185311585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176397659955659036786233595649223891510998598253224226067284570229215315097179039239709434188185311585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (529192979866977110358700786947671674532995794759672678201853710687645945291537117719128302564555934755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 176397659955659036786233595649223891510998598253224226067284570229215315097179039239709434188185311585 + (17633704417523250713113906939948220392862546921546112959972696346958811411048223847042816034691168 : Int) * 3) * (529192979866977110358700786947671674532995794759672678201853710687645945291537117719128302564555934755 : Int) = (176450561068911606538372937370043736172177185893988864406164488318256191531412183911250562636289385089 : Int) * 3 * 176397659955659036786233595649223891510998598253224226067284570229215315097179039239709434188185311585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082P04LogY ^ 2) * q11EdgeS004G038082P04LogH2)) = N3.frac (176450561068911606538372937370043736172177185893988864406164488318256191531412183911250562636289385089) (529192979866977110358700786947671674532995794759672678201853710687645945291537117719128302564555934755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (529192979866977110358700786947671674532995794759672678201853710687645945291537117719128302564555934755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (529192979866977110358700786947671674532995794759672678201853710687645945291537117719128302564555934755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (176450561068911606538372937370043736172177185893988864406164488318256191531412183911250562636289385089 : Int) * 529192979866977110358700786947671674532995794759672678201853710687645945291537117719128302564555934755 = (176450561068911606538372937370043736172177185893988864406164488318256191531412183911250562636289385089 : Int) * 529192979866977110358700786947671674532995794759672678201853710687645945291537117719128302564555934755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G038082P04LogY ^ 2) * q11EdgeS004G038082P04LogH2)) = q11EdgeS004G038082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P04LogY ^ 2) 1 4 q11EdgeS004G038082P04LogH2 q11EdgeS004G038082P04LogH1 q11EdgeS004G038082P04LogH2_exact hBridge32
theorem q11EdgeS004G038082P04LogH0_exact : hsum (q11EdgeS004G038082P04LogY ^ 2) 0 6 = q11EdgeS004G038082P04LogH0 := by
  have hBridge1 : q11EdgeS004G038082P04LogY = N3.frac (-48079713093) (2150943542459) := rfl
  have hInt2 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-48079713093 : Int) * (-48079713093 : Int) * (4626558122846071935766681 : Int) = (2311658811105195626649 : Int) * 2150943542459 * 2150943542459 := rfl
  have hBridge6 : (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogY) = N3.frac (2311658811105195626649) (4626558122846071935766681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P04LogY ^ 2) = (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogY) := pow_two q11EdgeS004G038082P04LogY
  have hBridge8 : (q11EdgeS004G038082P04LogY ^ 2) = N3.frac (2311658811105195626649) (4626558122846071935766681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G038082P04LogH0 = N3.frac (816249991016966721103035945129942659294239974692503567198686228772263829765249000699253152720642557020750058512968151256844972) (816114026518893586129443009526610123881910215563952835972696504124260617144610300046444397428375442559375212794130969846299385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G038082P04LogH1 = N3.frac (176450561068911606538372937370043736172177185893988864406164488318256191531412183911250562636289385089) (529192979866977110358700786947671674532995794759672678201853710687645945291537117719128302564555934755) := rfl
  have hInt19 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (529192979866977110358700786947671674532995794759672678201853710687645945291537117719128302564555934755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (816114026518893586129443009526610123881910215563952835972696504124260617144610300046444397428375442559375212794130969846299385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2311658811105195626649 : Int) * (176450561068911606538372937370043736172177185893988864406164488318256191531412183911250562636289385089 : Int) * (816114026518893586129443009526610123881910215563952835972696504124260617144610300046444397428375442559375212794130969846299385 : Int) = (135964498073134973592935603332535412329759128550731225989724648003212620638700652808755292267114461374845718837181410545587 : Int) * 4626558122846071935766681 * 529192979866977110358700786947671674532995794759672678201853710687645945291537117719128302564555934755 := rfl
  have hBridge23 : ((q11EdgeS004G038082P04LogY ^ 2) * q11EdgeS004G038082P04LogH1) = N3.frac (135964498073134973592935603332535412329759128550731225989724648003212620638700652808755292267114461374845718837181410545587) (816114026518893586129443009526610123881910215563952835972696504124260617144610300046444397428375442559375212794130969846299385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (816114026518893586129443009526610123881910215563952835972696504124260617144610300046444397428375442559375212794130969846299385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (816114026518893586129443009526610123881910215563952835972696504124260617144610300046444397428375442559375212794130969846299385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 816114026518893586129443009526610123881910215563952835972696504124260617144610300046444397428375442559375212794130969846299385 + (135964498073134973592935603332535412329759128550731225989724648003212620638700652808755292267114461374845718837181410545587 : Int) * 1) * (816114026518893586129443009526610123881910215563952835972696504124260617144610300046444397428375442559375212794130969846299385 : Int) = (816249991016966721103035945129942659294239974692503567198686228772263829765249000699253152720642557020750058512968151256844972 : Int) * 1 * 816114026518893586129443009526610123881910215563952835972696504124260617144610300046444397428375442559375212794130969846299385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082P04LogY ^ 2) * q11EdgeS004G038082P04LogH1)) = N3.frac (816249991016966721103035945129942659294239974692503567198686228772263829765249000699253152720642557020750058512968151256844972) (816114026518893586129443009526610123881910215563952835972696504124260617144610300046444397428375442559375212794130969846299385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (816114026518893586129443009526610123881910215563952835972696504124260617144610300046444397428375442559375212794130969846299385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (816114026518893586129443009526610123881910215563952835972696504124260617144610300046444397428375442559375212794130969846299385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (816249991016966721103035945129942659294239974692503567198686228772263829765249000699253152720642557020750058512968151256844972 : Int) * 816114026518893586129443009526610123881910215563952835972696504124260617144610300046444397428375442559375212794130969846299385 = (816249991016966721103035945129942659294239974692503567198686228772263829765249000699253152720642557020750058512968151256844972 : Int) * 816114026518893586129443009526610123881910215563952835972696504124260617144610300046444397428375442559375212794130969846299385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G038082P04LogY ^ 2) * q11EdgeS004G038082P04LogH1)) = q11EdgeS004G038082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G038082P04LogY ^ 2) 0 5 q11EdgeS004G038082P04LogH1 q11EdgeS004G038082P04LogH0 q11EdgeS004G038082P04LogH1_exact hBridge32
theorem q11EdgeS004G038082P04LogP0_exact : (q11EdgeS004G038082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G038082P04LogP0 := by
  have hBridge1 : q11EdgeS004G038082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G038082P04LogP1_exact : (q11EdgeS004G038082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G038082P04LogP1 := by
  have hBridge1 : q11EdgeS004G038082P04LogP1 = N3.frac (2311658811105195626649) (4626558122846071935766681) := rfl
  have hBridge2 : q11EdgeS004G038082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082P04LogY = N3.frac (-48079713093) (2150943542459) := rfl
  have hInt4 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-48079713093 : Int) * (-48079713093 : Int) * (4626558122846071935766681 : Int) = (2311658811105195626649 : Int) * 2150943542459 * 2150943542459 := rfl
  have hBridge8 : (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogY) = N3.frac (2311658811105195626649) (4626558122846071935766681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P04LogY ^ 2) = (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogY) := pow_two q11EdgeS004G038082P04LogY
  have hBridge10 : (q11EdgeS004G038082P04LogY ^ 2) = N3.frac (2311658811105195626649) (4626558122846071935766681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2311658811105195626649 : Int) * (4626558122846071935766681 : Int) = (2311658811105195626649 : Int) * 1 * 4626558122846071935766681 := rfl
  have hBridge15 : (q11EdgeS004G038082P04LogP0 * (q11EdgeS004G038082P04LogY ^ 2)) = N3.frac (2311658811105195626649) (4626558122846071935766681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2311658811105195626649 : Int) * 4626558122846071935766681 = (2311658811105195626649 : Int) * 4626558122846071935766681 := rfl
  have hBridge19 : (q11EdgeS004G038082P04LogP0 * (q11EdgeS004G038082P04LogY ^ 2)) = q11EdgeS004G038082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P04LogY ^ 2) 0 q11EdgeS004G038082P04LogP0 q11EdgeS004G038082P04LogP1 q11EdgeS004G038082P04LogP0_exact hBridge19
theorem q11EdgeS004G038082P04LogP2_exact : (q11EdgeS004G038082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G038082P04LogP2 := by
  have hBridge1 : q11EdgeS004G038082P04LogP2 = N3.frac (5343766458960286515454720628544075798969201) (21405040064072968857151038275558142779983269755761) := rfl
  have hBridge2 : q11EdgeS004G038082P04LogP1 = N3.frac (2311658811105195626649) (4626558122846071935766681) := rfl
  have hBridge3 : q11EdgeS004G038082P04LogY = N3.frac (-48079713093) (2150943542459) := rfl
  have hInt4 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-48079713093 : Int) * (-48079713093 : Int) * (4626558122846071935766681 : Int) = (2311658811105195626649 : Int) * 2150943542459 * 2150943542459 := rfl
  have hBridge8 : (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogY) = N3.frac (2311658811105195626649) (4626558122846071935766681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P04LogY ^ 2) = (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogY) := pow_two q11EdgeS004G038082P04LogY
  have hBridge10 : (q11EdgeS004G038082P04LogY ^ 2) = N3.frac (2311658811105195626649) (4626558122846071935766681) := hBridge9.trans hBridge8
  have hInt11 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21405040064072968857151038275558142779983269755761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2311658811105195626649 : Int) * (2311658811105195626649 : Int) * (21405040064072968857151038275558142779983269755761 : Int) = (5343766458960286515454720628544075798969201 : Int) * 4626558122846071935766681 * 4626558122846071935766681 := rfl
  have hBridge15 : (q11EdgeS004G038082P04LogP1 * (q11EdgeS004G038082P04LogY ^ 2)) = N3.frac (5343766458960286515454720628544075798969201) (21405040064072968857151038275558142779983269755761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21405040064072968857151038275558142779983269755761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21405040064072968857151038275558142779983269755761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5343766458960286515454720628544075798969201 : Int) * 21405040064072968857151038275558142779983269755761 = (5343766458960286515454720628544075798969201 : Int) * 21405040064072968857151038275558142779983269755761 := rfl
  have hBridge19 : (q11EdgeS004G038082P04LogP1 * (q11EdgeS004G038082P04LogY ^ 2)) = q11EdgeS004G038082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P04LogY ^ 2) 1 q11EdgeS004G038082P04LogP1 q11EdgeS004G038082P04LogP2 q11EdgeS004G038082P04LogP1_exact hBridge19
theorem q11EdgeS004G038082P04LogP3_exact : (q11EdgeS004G038082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G038082P04LogP3 := by
  have hBridge1 : q11EdgeS004G038082P04LogP3 = N3.frac (12352964819343957083851627693515214882243939419469131447445837449) (99031661978282398148878772178044444939397211955642927615426039907151599241) := rfl
  have hBridge2 : q11EdgeS004G038082P04LogP2 = N3.frac (5343766458960286515454720628544075798969201) (21405040064072968857151038275558142779983269755761) := rfl
  have hBridge3 : q11EdgeS004G038082P04LogY = N3.frac (-48079713093) (2150943542459) := rfl
  have hInt4 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-48079713093 : Int) * (-48079713093 : Int) * (4626558122846071935766681 : Int) = (2311658811105195626649 : Int) * 2150943542459 * 2150943542459 := rfl
  have hBridge8 : (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogY) = N3.frac (2311658811105195626649) (4626558122846071935766681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P04LogY ^ 2) = (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogY) := pow_two q11EdgeS004G038082P04LogY
  have hBridge10 : (q11EdgeS004G038082P04LogY ^ 2) = N3.frac (2311658811105195626649) (4626558122846071935766681) := hBridge9.trans hBridge8
  have hInt11 : (21405040064072968857151038275558142779983269755761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (99031661978282398148878772178044444939397211955642927615426039907151599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5343766458960286515454720628544075798969201 : Int) * (2311658811105195626649 : Int) * (99031661978282398148878772178044444939397211955642927615426039907151599241 : Int) = (12352964819343957083851627693515214882243939419469131447445837449 : Int) * 21405040064072968857151038275558142779983269755761 * 4626558122846071935766681 := rfl
  have hBridge15 : (q11EdgeS004G038082P04LogP2 * (q11EdgeS004G038082P04LogY ^ 2)) = N3.frac (12352964819343957083851627693515214882243939419469131447445837449) (99031661978282398148878772178044444939397211955642927615426039907151599241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (99031661978282398148878772178044444939397211955642927615426039907151599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (99031661978282398148878772178044444939397211955642927615426039907151599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12352964819343957083851627693515214882243939419469131447445837449 : Int) * 99031661978282398148878772178044444939397211955642927615426039907151599241 = (12352964819343957083851627693515214882243939419469131447445837449 : Int) * 99031661978282398148878772178044444939397211955642927615426039907151599241 := rfl
  have hBridge19 : (q11EdgeS004G038082P04LogP2 * (q11EdgeS004G038082P04LogY ^ 2)) = q11EdgeS004G038082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P04LogY ^ 2) 2 q11EdgeS004G038082P04LogP2 q11EdgeS004G038082P04LogP3 q11EdgeS004G038082P04LogP2_exact hBridge19
theorem q11EdgeS004G038082P04LogP4_exact : (q11EdgeS004G038082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G038082P04LogP4 := by
  have hBridge1 : q11EdgeS004G038082P04LogP4 = N3.frac (28555839967908959507635419616913188658855505553519584603518802137780430419934146578401) (458175740144568926717489858829152964963632722735647340434505377218741078174491011012232296592689121) := rfl
  have hBridge2 : q11EdgeS004G038082P04LogP3 = N3.frac (12352964819343957083851627693515214882243939419469131447445837449) (99031661978282398148878772178044444939397211955642927615426039907151599241) := rfl
  have hBridge3 : q11EdgeS004G038082P04LogY = N3.frac (-48079713093) (2150943542459) := rfl
  have hInt4 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-48079713093 : Int) * (-48079713093 : Int) * (4626558122846071935766681 : Int) = (2311658811105195626649 : Int) * 2150943542459 * 2150943542459 := rfl
  have hBridge8 : (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogY) = N3.frac (2311658811105195626649) (4626558122846071935766681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P04LogY ^ 2) = (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogY) := pow_two q11EdgeS004G038082P04LogY
  have hBridge10 : (q11EdgeS004G038082P04LogY ^ 2) = N3.frac (2311658811105195626649) (4626558122846071935766681) := hBridge9.trans hBridge8
  have hInt11 : (99031661978282398148878772178044444939397211955642927615426039907151599241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (458175740144568926717489858829152964963632722735647340434505377218741078174491011012232296592689121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12352964819343957083851627693515214882243939419469131447445837449 : Int) * (2311658811105195626649 : Int) * (458175740144568926717489858829152964963632722735647340434505377218741078174491011012232296592689121 : Int) = (28555839967908959507635419616913188658855505553519584603518802137780430419934146578401 : Int) * 99031661978282398148878772178044444939397211955642927615426039907151599241 * 4626558122846071935766681 := rfl
  have hBridge15 : (q11EdgeS004G038082P04LogP3 * (q11EdgeS004G038082P04LogY ^ 2)) = N3.frac (28555839967908959507635419616913188658855505553519584603518802137780430419934146578401) (458175740144568926717489858829152964963632722735647340434505377218741078174491011012232296592689121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (458175740144568926717489858829152964963632722735647340434505377218741078174491011012232296592689121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (458175740144568926717489858829152964963632722735647340434505377218741078174491011012232296592689121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28555839967908959507635419616913188658855505553519584603518802137780430419934146578401 : Int) * 458175740144568926717489858829152964963632722735647340434505377218741078174491011012232296592689121 = (28555839967908959507635419616913188658855505553519584603518802137780430419934146578401 : Int) * 458175740144568926717489858829152964963632722735647340434505377218741078174491011012232296592689121 := rfl
  have hBridge19 : (q11EdgeS004G038082P04LogP3 * (q11EdgeS004G038082P04LogY ^ 2)) = q11EdgeS004G038082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P04LogY ^ 2) 3 q11EdgeS004G038082P04LogP3 q11EdgeS004G038082P04LogP4 q11EdgeS004G038082P04LogP3_exact hBridge19
theorem q11EdgeS004G038082P04LogP5_exact : (q11EdgeS004G038082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G038082P04LogP5 := by
  have hBridge1 : q11EdgeS004G038082P04LogP5 = N3.frac (66011359070326652971580382578706891652177852988654044599630372875827100564950853193720088711838912403408249) (2119776692256866457479072752017169152940026533932345028500510400322754849726260519601154279034741409245130422841898622977401) := rfl
  have hBridge2 : q11EdgeS004G038082P04LogP4 = N3.frac (28555839967908959507635419616913188658855505553519584603518802137780430419934146578401) (458175740144568926717489858829152964963632722735647340434505377218741078174491011012232296592689121) := rfl
  have hBridge3 : q11EdgeS004G038082P04LogY = N3.frac (-48079713093) (2150943542459) := rfl
  have hInt4 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-48079713093 : Int) * (-48079713093 : Int) * (4626558122846071935766681 : Int) = (2311658811105195626649 : Int) * 2150943542459 * 2150943542459 := rfl
  have hBridge8 : (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogY) = N3.frac (2311658811105195626649) (4626558122846071935766681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P04LogY ^ 2) = (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogY) := pow_two q11EdgeS004G038082P04LogY
  have hBridge10 : (q11EdgeS004G038082P04LogY ^ 2) = N3.frac (2311658811105195626649) (4626558122846071935766681) := hBridge9.trans hBridge8
  have hInt11 : (458175740144568926717489858829152964963632722735647340434505377218741078174491011012232296592689121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2119776692256866457479072752017169152940026533932345028500510400322754849726260519601154279034741409245130422841898622977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28555839967908959507635419616913188658855505553519584603518802137780430419934146578401 : Int) * (2311658811105195626649 : Int) * (2119776692256866457479072752017169152940026533932345028500510400322754849726260519601154279034741409245130422841898622977401 : Int) = (66011359070326652971580382578706891652177852988654044599630372875827100564950853193720088711838912403408249 : Int) * 458175740144568926717489858829152964963632722735647340434505377218741078174491011012232296592689121 * 4626558122846071935766681 := rfl
  have hBridge15 : (q11EdgeS004G038082P04LogP4 * (q11EdgeS004G038082P04LogY ^ 2)) = N3.frac (66011359070326652971580382578706891652177852988654044599630372875827100564950853193720088711838912403408249) (2119776692256866457479072752017169152940026533932345028500510400322754849726260519601154279034741409245130422841898622977401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2119776692256866457479072752017169152940026533932345028500510400322754849726260519601154279034741409245130422841898622977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2119776692256866457479072752017169152940026533932345028500510400322754849726260519601154279034741409245130422841898622977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66011359070326652971580382578706891652177852988654044599630372875827100564950853193720088711838912403408249 : Int) * 2119776692256866457479072752017169152940026533932345028500510400322754849726260519601154279034741409245130422841898622977401 = (66011359070326652971580382578706891652177852988654044599630372875827100564950853193720088711838912403408249 : Int) * 2119776692256866457479072752017169152940026533932345028500510400322754849726260519601154279034741409245130422841898622977401 := rfl
  have hBridge19 : (q11EdgeS004G038082P04LogP4 * (q11EdgeS004G038082P04LogY ^ 2)) = q11EdgeS004G038082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P04LogY ^ 2) 4 q11EdgeS004G038082P04LogP4 q11EdgeS004G038082P04LogP5 q11EdgeS004G038082P04LogP4_exact hBridge19
theorem q11EdgeS004G038082P04LogP6_exact : (q11EdgeS004G038082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G038082P04LogP6 := by
  have hBridge1 : q11EdgeS004G038082P04LogP6 = N3.frac (152595739827949482273248286303290843407421515231730601420263378510347637321997881675337279866024649593537630806351088436930827601) (9807270074180783588530030720786026765773994374499753941976052674171554073100417718117041999319270357637570206897769360599389623732096803503871776081) := rfl
  have hBridge2 : q11EdgeS004G038082P04LogP5 = N3.frac (66011359070326652971580382578706891652177852988654044599630372875827100564950853193720088711838912403408249) (2119776692256866457479072752017169152940026533932345028500510400322754849726260519601154279034741409245130422841898622977401) := rfl
  have hBridge3 : q11EdgeS004G038082P04LogY = N3.frac (-48079713093) (2150943542459) := rfl
  have hInt4 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-48079713093 : Int) * (-48079713093 : Int) * (4626558122846071935766681 : Int) = (2311658811105195626649 : Int) * 2150943542459 * 2150943542459 := rfl
  have hBridge8 : (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogY) = N3.frac (2311658811105195626649) (4626558122846071935766681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P04LogY ^ 2) = (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogY) := pow_two q11EdgeS004G038082P04LogY
  have hBridge10 : (q11EdgeS004G038082P04LogY ^ 2) = N3.frac (2311658811105195626649) (4626558122846071935766681) := hBridge9.trans hBridge8
  have hInt11 : (2119776692256866457479072752017169152940026533932345028500510400322754849726260519601154279034741409245130422841898622977401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9807270074180783588530030720786026765773994374499753941976052674171554073100417718117041999319270357637570206897769360599389623732096803503871776081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66011359070326652971580382578706891652177852988654044599630372875827100564950853193720088711838912403408249 : Int) * (2311658811105195626649 : Int) * (9807270074180783588530030720786026765773994374499753941976052674171554073100417718117041999319270357637570206897769360599389623732096803503871776081 : Int) = (152595739827949482273248286303290843407421515231730601420263378510347637321997881675337279866024649593537630806351088436930827601 : Int) * 2119776692256866457479072752017169152940026533932345028500510400322754849726260519601154279034741409245130422841898622977401 * 4626558122846071935766681 := rfl
  have hBridge15 : (q11EdgeS004G038082P04LogP5 * (q11EdgeS004G038082P04LogY ^ 2)) = N3.frac (152595739827949482273248286303290843407421515231730601420263378510347637321997881675337279866024649593537630806351088436930827601) (9807270074180783588530030720786026765773994374499753941976052674171554073100417718117041999319270357637570206897769360599389623732096803503871776081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9807270074180783588530030720786026765773994374499753941976052674171554073100417718117041999319270357637570206897769360599389623732096803503871776081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9807270074180783588530030720786026765773994374499753941976052674171554073100417718117041999319270357637570206897769360599389623732096803503871776081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (152595739827949482273248286303290843407421515231730601420263378510347637321997881675337279866024649593537630806351088436930827601 : Int) * 9807270074180783588530030720786026765773994374499753941976052674171554073100417718117041999319270357637570206897769360599389623732096803503871776081 = (152595739827949482273248286303290843407421515231730601420263378510347637321997881675337279866024649593537630806351088436930827601 : Int) * 9807270074180783588530030720786026765773994374499753941976052674171554073100417718117041999319270357637570206897769360599389623732096803503871776081 := rfl
  have hBridge19 : (q11EdgeS004G038082P04LogP5 * (q11EdgeS004G038082P04LogY ^ 2)) = q11EdgeS004G038082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P04LogY ^ 2) 5 q11EdgeS004G038082P04LogP5 q11EdgeS004G038082P04LogP6 q11EdgeS004G038082P04LogP5_exact hBridge19
def q11EdgeS004G038082P04LogPositive : QI := ⟨((712960764073 : Rat) / 1099511627776), ((712960764075 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G038082P04LogPositive_exact : logPos q11EdgeS004G038082P04LogArgument q11EdgeS004G038082P04LogK = q11EdgeS004G038082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G038082P04LogArgument q11EdgeS004G038082P04LogK q11EdgeS004G038082P04LogDown q11EdgeS004G038082P04LogUp q11EdgeS004G038082P04LogY q11EdgeS004G038082P04LogH0 q11EdgeS004G038082P04LogP6 q11EdgeS004G038082P04LogPositive
    q11EdgeS004G038082P04LogDown_exact q11EdgeS004G038082P04LogUp_exact q11EdgeS004G038082P04LogY_exact q11EdgeS004G038082P04LogH0_exact q11EdgeS004G038082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P04LogDown = N3.frac (1051431914683) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G038082P04LogUp = N3.frac (262857978671) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G038082P04LogY = N3.frac (-48079713093) (2150943542459) := rfl
  have hBridge7 : q11EdgeS004G038082P04LogH0 = N3.frac (816249991016966721103035945129942659294239974692503567198686228772263829765249000699253152720642557020750058512968151256844972) (816114026518893586129443009526610123881910215563952835972696504124260617144610300046444397428375442559375212794130969846299385) := rfl
  have hBridge8 : q11EdgeS004G038082P04LogP6 = N3.frac (152595739827949482273248286303290843407421515231730601420263378510347637321997881675337279866024649593537630806351088436930827601) (9807270074180783588530030720786026765773994374499753941976052674171554073100417718117041999319270357637570206897769360599389623732096803503871776081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1051431914683 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1051431914682 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G038082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2150943542459 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2150943542458 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-48079713093 : Int) * 1 < (0 : Int) * 2150943542459 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48079713092 rfl
  have hBridge16 : q11EdgeS004G038082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G038082P04LogY) = N3.frac (48079713093) (2150943542459) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-48079713093) (2150943542459))
  have hInt18 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (816114026518893586129443009526610123881910215563952835972696504124260617144610300046444397428375442559375212794130969846299385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1755415195251027238242518373431720864488328795652909029471911185583522435365169628260958004431963544144104393649165007765600509923773087715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-48079713093 : Int) * (816249991016966721103035945129942659294239974692503567198686228772263829765249000699253152720642557020750058512968151256844972 : Int) * (1755415195251027238242518373431720864488328795652909029471911185583522435365169628260958004431963544144104393649165007765600509923773087715 : Int) = (-39245065380259587245762916733113733662408507850707152408791879605900606571214565495325047962184206520163555660966470932275733606139618396 : Int) * 2150943542459 * 816114026518893586129443009526610123881910215563952835972696504124260617144610300046444397428375442559375212794130969846299385 := rfl
  have hBridge22 : (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogH0) = N3.frac (-39245065380259587245762916733113733662408507850707152408791879605900606571214565495325047962184206520163555660966470932275733606139618396) (1755415195251027238242518373431720864488328795652909029471911185583522435365169628260958004431963544144104393649165007765600509923773087715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1755415195251027238242518373431720864488328795652909029471911185583522435365169628260958004431963544144104393649165007765600509923773087715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1755415195251027238242518373431720864488328795652909029471911185583522435365169628260958004431963544144104393649165007765600509923773087715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-39245065380259587245762916733113733662408507850707152408791879605900606571214565495325047962184206520163555660966470932275733606139618396 : Int) * (1755415195251027238242518373431720864488328795652909029471911185583522435365169628260958004431963544144104393649165007765600509923773087715 : Int) = (-78490130760519174491525833466227467324817015701414304817583759211801213142429130990650095924368413040327111321932941864551467212279236792 : Int) * 1 * 1755415195251027238242518373431720864488328795652909029471911185583522435365169628260958004431963544144104393649165007765600509923773087715 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogH0)) = N3.frac (-78490130760519174491525833466227467324817015701414304817583759211801213142429130990650095924368413040327111321932941864551467212279236792) (1755415195251027238242518373431720864488328795652909029471911185583522435365169628260958004431963544144104393649165007765600509923773087715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9807270074180783588530030720786026765773994374499753941976052674171554073100417718117041999319270357637570206897769360599389623732096803503871776081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21094884235210554364297234519071593536521506116864838639977820277528142611083882727839319621194275249600107107254005585352802496823483394908528401565774164123179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48079713093 : Int) * (152595739827949482273248286303290843407421515231730601420263378510347637321997881675337279866024649593537630806351088436930827601 : Int) * (21094884235210554364297234519071593536521506116864838639977820277528142611083882727839319621194275249600107107254005585352802496823483394908528401565774164123179 : Int) = (7336759390141884290195667034616145332762816959256936726154601555272376134132077008503978589965510630923148356068318574275904016543125479893 : Int) * 2150943542459 * 9807270074180783588530030720786026765773994374499753941976052674171554073100417718117041999319270357637570206897769360599389623732096803503871776081 := rfl
  have hBridge32 : ((-q11EdgeS004G038082P04LogY) * q11EdgeS004G038082P04LogP6) = N3.frac (7336759390141884290195667034616145332762816959256936726154601555272376134132077008503978589965510630923148356068318574275904016543125479893) (21094884235210554364297234519071593536521506116864838639977820277528142611083882727839319621194275249600107107254005585352802496823483394908528401565774164123179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2150943542459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-48079713093 : Int) * (-48079713093 : Int) * (4626558122846071935766681 : Int) = (2311658811105195626649 : Int) * 2150943542459 * 2150943542459 := rfl
  have hBridge37 : (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogY) = N3.frac (2311658811105195626649) (4626558122846071935766681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G038082P04LogY ^ 2) = (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogY) := pow_two q11EdgeS004G038082P04LogY
  have hBridge39 : (q11EdgeS004G038082P04LogY ^ 2) = N3.frac (2311658811105195626649) (4626558122846071935766681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4626558122846071935766681 - (2311658811105195626649 : Int) * 1) * (4626558122846071935766681 : Int) = (4624246464034966740140032 : Int) * 1 * 4626558122846071935766681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G038082P04LogY ^ 2)) = N3.frac (4624246464034966740140032) (4626558122846071935766681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (21094884235210554364297234519071593536521506116864838639977820277528142611083882727839319621194275249600107107254005585352802496823483394908528401565774164123179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4626558122846071935766681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (21084344180656658300729499656079487782285100848459409124616351027134327821679105575758810458086640913407305031151162295043599816484992775964299100630580239269888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4624246464034966740140032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (7336759390141884290195667034616145332762816959256936726154601555272376134132077008503978589965510630923148356068318574275904016543125479893 : Int) * 4626558122846071935766681 * (21084344180656658300729499656079487782285100848459409124616351027134327821679105575758810458086640913407305031151162295043599816484992775964299100630580239269888 : Int) = (7336759390141884290195667034616145332762816959256936726154601555272376134132077008503978589965510630923148356068318574275904016543125479893 : Int) * 21094884235210554364297234519071593536521506116864838639977820277528142611083882727839319621194275249600107107254005585352802496823483394908528401565774164123179 * (4624246464034966740140032 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G038082P04LogY) * q11EdgeS004G038082P04LogP6) / ((1 : Rat) - (q11EdgeS004G038082P04LogY ^ 2))) = N3.frac (7336759390141884290195667034616145332762816959256936726154601555272376134132077008503978589965510630923148356068318574275904016543125479893) (21084344180656658300729499656079487782285100848459409124616351027134327821679105575758810458086640913407305031151162295043599816484992775964299100630580239269888) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (21084344180656658300729499656079487782285100848459409124616351027134327821679105575758810458086640913407305031151162295043599816484992775964299100630580239269888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10542172090328329150364749828039743891142550424229704562308175513567163910839552787879405229043320456703652515575581147521799908242496387982149550315290119634944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (7336759390141884290195667034616145332762816959256936726154601555272376134132077008503978589965510630923148356068318574275904016543125479893 : Int) * (10542172090328329150364749828039743891142550424229704562308175513567163910839552787879405229043320456703652515575581147521799908242496387982149550315290119634944 : Int) = (7336759390141884290195667034616145332762816959256936726154601555272376134132077008503978589965510630923148356068318574275904016543125479893 : Int) * 1 * 21084344180656658300729499656079487782285100848459409124616351027134327821679105575758810458086640913407305031151162295043599816484992775964299100630580239269888 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G038082P04LogY) * q11EdgeS004G038082P04LogP6) / ((1 : Rat) - (q11EdgeS004G038082P04LogY ^ 2)))) = N3.frac (7336759390141884290195667034616145332762816959256936726154601555272376134132077008503978589965510630923148356068318574275904016543125479893) (10542172090328329150364749828039743891142550424229704562308175513567163910839552787879405229043320456703652515575581147521799908242496387982149550315290119634944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G038082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G038082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G038082P04LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G038082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((262857978671 : Int) * 1099511627776 - (1051431914683 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G038082P04LogUp - q11EdgeS004G038082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1051431914683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1051431914683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1051431914683 : Int) = (1 : Int) * 1099511627776 * (1051431914683 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G038082P04LogUp - q11EdgeS004G038082P04LogDown) / q11EdgeS004G038082P04LogDown) = N3.frac (1) (1051431914683) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1755415195251027238242518373431720864488328795652909029471911185583522435365169628260958004431963544144104393649165007765600509923773087715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10542172090328329150364749828039743891142550424229704562308175513567163910839552787879405229043320456703652515575581147521799908242496387982149550315290119634944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4058736254776406722890428683795301398089881913328436256488647572723358105673227823333571013181678375830906218496598741795892964673361109373127576871386696059453440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-78490130760519174491525833466227467324817015701414304817583759211801213142429130990650095924368413040327111321932941864551467212279236792 : Int) * 10542172090328329150364749828039743891142550424229704562308175513567163910839552787879405229043320456703652515575581147521799908242496387982149550315290119634944 - (7336759390141884290195667034616145332762816959256936726154601555272376134132077008503978589965510630923148356068318574275904016543125479893 : Int) * 1755415195251027238242518373431720864488328795652909029471911185583522435365169628260958004431963544144104393649165007765600509923773087715) * (4058736254776406722890428683795301398089881913328436256488647572723358105673227823333571013181678375830906218496598741795892964673361109373127576871386696059453440 : Int) = (-181478854815486483729073422165690658582202754031850073798996640294582337446362413736624551316669892568808680821765550239744342482406301752012156758856195392987477 : Int) * 1755415195251027238242518373431720864488328795652909029471911185583522435365169628260958004431963544144104393649165007765600509923773087715 * 10542172090328329150364749828039743891142550424229704562308175513567163910839552787879405229043320456703652515575581147521799908242496387982149550315290119634944 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082P04LogY) * q11EdgeS004G038082P04LogP6) / ((1 : Rat) - (q11EdgeS004G038082P04LogY ^ 2))))) = N3.frac (-181478854815486483729073422165690658582202754031850073798996640294582337446362413736624551316669892568808680821765550239744342482406301752012156758856195392987477) (4058736254776406722890428683795301398089881913328436256488647572723358105673227823333571013181678375830906218496598741795892964673361109373127576871386696059453440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G038082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4058736254776406722890428683795301398089881913328436256488647572723358105673227823333571013181678375830906218496598741795892964673361109373127576871386696059453440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (387071252324715301789324634913950099762905303318828225754608876488052187506983549435956097906272733290758725976619600467290207354866133630097158133639020544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-181478854815486483729073422165690658582202754031850073798996640294582337446362413736624551316669892568808680821765550239744342482406301752012156758856195392987477 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 4058736254776406722890428683795301398089881913328436256488647572723358105673227823333571013181678375830906218496598741795892964673361109373127576871386696059453440) * (387071252324715301789324634913950099762905303318828225754608876488052187506983549435956097906272733290758725976619600467290207354866133630097158133639020544000000000000000000000 : Int) = (250990174943848771552871654090733935231150472256562380974917349122691649693262502415568249934158624142162437931407022878190459499336981648967879071720983086243044244400710209723 : Int) * 4058736254776406722890428683795301398089881913328436256488647572723358105673227823333571013181678375830906218496598741795892964673361109373127576871386696059453440 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082P04LogY) * q11EdgeS004G038082P04LogP6) / ((1 : Rat) - (q11EdgeS004G038082P04LogY ^ 2))))) + ((q11EdgeS004G038082P04LogK : Rat) * L2.lo)) = N3.frac (250990174943848771552871654090733935231150472256562380974917349122691649693262502415568249934158624142162437931407022878190459499336981648967879071720983086243044244400710209723) (387071252324715301789324634913950099762905303318828225754608876488052187506983549435956097906272733290758725976619600467290207354866133630097158133639020544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1755415195251027238242518373431720864488328795652909029471911185583522435365169628260958004431963544144104393649165007765600509923773087715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10542172090328329150364749828039743891142550424229704562308175513567163910839552787879405229043320456703652515575581147521799908242496387982149550315290119634944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4058736254776406722890428683795301398089881913328436256488647572723358105673227823333571013181678375830906218496598741795892964673361109373127576871386696059453440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-78490130760519174491525833466227467324817015701414304817583759211801213142429130990650095924368413040327111321932941864551467212279236792 : Int) * 10542172090328329150364749828039743891142550424229704562308175513567163910839552787879405229043320456703652515575581147521799908242496387982149550315290119634944 + (7336759390141884290195667034616145332762816959256936726154601555272376134132077008503978589965510630923148356068318574275904016543125479893 : Int) * 1755415195251027238242518373431720864488328795652909029471911185583522435365169628260958004431963544144104393649165007765600509923773087715) * (4058736254776406722890428683795301398089881913328436256488647572723358105673227823333571013181678375830906218496598741795892964673361109373127576871386696059453440 : Int) = (-181478854815486483723424117435281407678752090415195641892769271235954496167223370539064821693388193272260617307492107053933518248233696449819710666117988773469867 : Int) * 1755415195251027238242518373431720864488328795652909029471911185583522435365169628260958004431963544144104393649165007765600509923773087715 * 10542172090328329150364749828039743891142550424229704562308175513567163910839552787879405229043320456703652515575581147521799908242496387982149550315290119634944 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082P04LogY) * q11EdgeS004G038082P04LogP6) / ((1 : Rat) - (q11EdgeS004G038082P04LogY ^ 2))))) = N3.frac (-181478854815486483723424117435281407678752090415195641892769271235954496167223370539064821693388193272260617307492107053933518248233696449819710666117988773469867) (4058736254776406722890428683795301398089881913328436256488647572723358105673227823333571013181678375830906218496598741795892964673361109373127576871386696059453440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4058736254776406722890428683795301398089881913328436256488647572723358105673227823333571013181678375830906218496598741795892964673361109373127576871386696059453440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1051431914683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4058736254776406722890428683795301398089881913328436256488647572723358105673227823333571013181678375830906218496598741795892964673361109373127576871386696059453440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-181478854815486483723424117435281407678752090415195641892769271235954496167223370539064821693388193272260617307492107053933518248233696449819710666117988773469867 : Int) * 1051431914683 + (1 : Int) * 4058736254776406722890428683795301398089881913328436256488647572723358105673227823333571013181678375830906218496598741795892964673361109373127576871386696059453440) * (4058736254776406722890428683795301398089881913328436256488647572723358105673227823333571013181678375830906218496598741795892964673361109373127576871386696059453440 : Int) = (-181478854811626284885917753787969117410301091937382793277844823876545877316562088984440474879501067777136287590160558544783784459530546255170863887411626216726187 : Int) * 4058736254776406722890428683795301398089881913328436256488647572723358105673227823333571013181678375830906218496598741795892964673361109373127576871386696059453440 * 1051431914683 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082P04LogY) * q11EdgeS004G038082P04LogP6) / ((1 : Rat) - (q11EdgeS004G038082P04LogY ^ 2))))) + ((q11EdgeS004G038082P04LogUp - q11EdgeS004G038082P04LogDown) / q11EdgeS004G038082P04LogDown)) = N3.frac (-181478854811626284885917753787969117410301091937382793277844823876545877316562088984440474879501067777136287590160558544783784459530546255170863887411626216726187) (4058736254776406722890428683795301398089881913328436256488647572723358105673227823333571013181678375830906218496598741795892964673361109373127576871386696059453440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G038082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4058736254776406722890428683795301398089881913328436256488647572723358105673227823333571013181678375830906218496598741795892964673361109373127576871386696059453440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (387071252324715301789324634913950099762905303318828225754608876488052187506983549435956097906272733290758725976619600467290207354866133630097158133639020544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-181478854811626284885917753787969117410301091937382793277844823876545877316562088984440474879501067777136287590160558544783784459530546255170863887411626216726187 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4058736254776406722890428683795301398089881913328436256488647572723358105673227823333571013181678375830906218496598741795892964673361109373127576871386696059453440) * (387071252324715301789324634913950099762905303318828225754608876488052187506983549435956097906272733290758725976619600467290207354866133630097158133639020544000000000000000000000 : Int) = (250990174944216908802552593253226491602342650103305257210806945902645119578734702077291142174953955392830578747598378590202890094865808766757832860108084286884143943122728136517 : Int) * 4058736254776406722890428683795301398089881913328436256488647572723358105673227823333571013181678375830906218496598741795892964673361109373127576871386696059453440 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082P04LogY) * q11EdgeS004G038082P04LogP6) / ((1 : Rat) - (q11EdgeS004G038082P04LogY ^ 2))))) + ((q11EdgeS004G038082P04LogUp - q11EdgeS004G038082P04LogDown) / q11EdgeS004G038082P04LogDown)) + ((q11EdgeS004G038082P04LogK : Rat) * L2.hi)) = N3.frac (250990174944216908802552593253226491602342650103305257210806945902645119578734702077291142174953955392830578747598378590202890094865808766757832860108084286884143943122728136517) (387071252324715301789324634913950099762905303318828225754608876488052187506983549435956097906272733290758725976619600467290207354866133630097158133639020544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (387071252324715301789324634913950099762905303318828225754608876488052187506983549435956097906272733290758725976619600467290207354866133630097158133639020544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (712960764073 : Int) * 387071252324715301789324634913950099762905303318828225754608876488052187506983549435956097906272733290758725976619600467290207354866133630097158133639020544000000000000000000000 ≤ (250990174943848771552871654090733935231150472256562380974917349122691649693262502415568249934158624142162437931407022878190459499336981648967879071720983086243044244400710209723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172173142564199853620842590968869375468436842772746778763808832283768701703750746590550189032108820383158475970050613913443798065922336301079231832469653806612856302998072066048 rfl
  have hInt115 : (250990174943848771552871654090733935231150472256562380974917349122691649693262502415568249934158624142162437931407022878190459499336981648967879071720983086243044244400710209723 : Int) * 1099511627776 < ((712960764073 : Int)+1) * 387071252324715301789324634913950099762905303318828225754608876488052187506983549435956097906272733290758725976619600467290207354866133630097158133639020544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214898109760515448168482043945080724294468460546081446990800044204283485803232802845405908874163912907600250006568986553846409288943797329017926301169366737387143697001927933951 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082P04LogY) * q11EdgeS004G038082P04LogP6) / ((1 : Rat) - (q11EdgeS004G038082P04LogY ^ 2))))) + ((q11EdgeS004G038082P04LogK : Rat) * L2.lo))) = N3.frac (712960764073) 1099511627776 := root129_rdn_cert (712960764073 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (387071252324715301789324634913950099762905303318828225754608876488052187506983549435956097906272733290758725976619600467290207354866133630097158133639020544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((712960764075 : Int)-1) * 387071252324715301789324634913950099762905303318828225754608876488052187506983549435956097906272733290758725976619600467290207354866133630097158133639020544000000000000000000000 < (250990174944216908802552593253226491602342650103305257210806945902645119578734702077291142174953955392830578747598378590202890094865808766757832860108084286884143943122728136517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 189873076881153707024134777227870413696278049308996859960127715110651058652981005474108907409085483486542485608454054282279362524378780200301560417770137771161973923721817096191 rfl
  have hInt119 : (250990174944216908802552593253226491602342650103305257210806945902645119578734702077291142174953955392830578747598378590202890094865808766757832860108084286884143943122728136517 : Int) * 1099511627776 ≤ (712960764075 : Int) * 387071252324715301789324634913950099762905303318828225754608876488052187506983549435956097906272733290758725976619600467290207354866133630097158133639020544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 197198175443561594765189857686079686066627254009831365794481161377401128854002543961847190497187249804216240368165546185010844830487353429795597715868882772838026076278182903808 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082P04LogY) * q11EdgeS004G038082P04LogP6) / ((1 : Rat) - (q11EdgeS004G038082P04LogY ^ 2))))) + ((q11EdgeS004G038082P04LogUp - q11EdgeS004G038082P04LogDown) / q11EdgeS004G038082P04LogDown)) + ((q11EdgeS004G038082P04LogK : Rat) * L2.hi))) = N3.frac (712960764075) 1099511627776 := root129_rup_cert (712960764075 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G038082P04LogPositive.lo = N3.frac (712960764073) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G038082P04LogPositive.hi = N3.frac (712960764075) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (712960764073 : Int) * 1099511627776 = (712960764073 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G038082P04LogY) * q11EdgeS004G038082P04LogP6) / ((1 : Rat) - (q11EdgeS004G038082P04LogY ^ 2))))) + ((q11EdgeS004G038082P04LogK : Rat) * L2.lo))) = q11EdgeS004G038082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (712960764075 : Int) * 1099511627776 = (712960764075 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G038082P04LogY * q11EdgeS004G038082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G038082P04LogY) * q11EdgeS004G038082P04LogP6) / ((1 : Rat) - (q11EdgeS004G038082P04LogY ^ 2))))) + ((q11EdgeS004G038082P04LogUp - q11EdgeS004G038082P04LogDown) / q11EdgeS004G038082P04LogDown)) + ((q11EdgeS004G038082P04LogK : Rat) * L2.hi))) = q11EdgeS004G038082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G038082P04LogValue : QI := ⟨((712960764073 : Rat) / 1099511627776), ((712960764075 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G038082P04LogValue_exact : logI q11EdgeS004G038082P04LogArgument = q11EdgeS004G038082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G038082P04LogArgument q11EdgeS004G038082P04LogK q11EdgeS004G038082P04LogPositive q11EdgeS004G038082P04LogValue q11EdgeS004G038082P04LogK_exact q11EdgeS004G038082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P04LogArgument = N3.frac (152525108882448914427099876696339380752361) (79749876526471513328433663506334025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (79749876526471513328433663506334025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79749876526471513328433663506334024999999 rfl
  have hInt7 : (0 : Int) * 79749876526471513328433663506334025000000 < (152525108882448914427099876696339380752361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152525108882448914427099876696339380752360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G038082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082P04LogPositive.lo = N3.frac (712960764073) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G038082P04LogPositive.hi = N3.frac (712960764075) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G038082P04LogValue.lo = N3.frac (712960764073) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G038082P04LogValue.hi = N3.frac (712960764075) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (712960764073 : Int) * 1099511627776 = (712960764073 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G038082P04LogPositive.lo = q11EdgeS004G038082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (712960764075 : Int) * 1099511627776 = (712960764075 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G038082P04LogPositive.hi = q11EdgeS004G038082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G038082P04AtanMagnitude : Rat := ((257103334275688139731 : Rat) / 293977863770000000000)
def q11EdgeS004G038082P04AtanReduced : Rat := ((257103334275688139731 : Rat) / 293977863770000000000)
def q11EdgeS004G038082P04AtanRatio : Rat := ((146479745792752558924 : Rat) / 1947221457907064419193)
def q11EdgeS004G038082P04AtanDown : Rat := ((82710768761 : Rat) / 1099511627776)
def q11EdgeS004G038082P04AtanUp : Rat := ((41355384381 : Rat) / 549755813888)
def q11EdgeS004G038082P04AtanIndex : Nat := 3
theorem q11EdgeS004G038082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G038082P04AtanArgument = q11EdgeS004G038082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G038082P04AtanArgument = N3.frac (257103334275688139731) (293977863770000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt5 : (0 : Int) * 293977863770000000000 ≤ (257103334275688139731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 257103334275688139731 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G038082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G038082P04AtanMagnitude = N3.frac (257103334275688139731) (293977863770000000000) := rfl
  have hInt8 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (257103334275688139731 : Int) * 293977863770000000000 = (257103334275688139731 : Int) * 293977863770000000000 := rfl
  have hBridge11 : q11EdgeS004G038082P04AtanArgument = q11EdgeS004G038082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G038082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G038082P04AtanMagnitude = q11EdgeS004G038082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G038082P04AtanMagnitude = N3.frac (257103334275688139731) (293977863770000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (257103334275688139731 : Int) * 1 ≤ (1 : Int) * 293977863770000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36874529494311860269 rfl
  have hBridge6 : q11EdgeS004G038082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G038082P04AtanReduced = N3.frac (257103334275688139731) (293977863770000000000) := rfl
  have hInt8 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (257103334275688139731 : Int) * 293977863770000000000 = (257103334275688139731 : Int) * 293977863770000000000 := rfl
  have hBridge11 : q11EdgeS004G038082P04AtanMagnitude = q11EdgeS004G038082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G038082P04AtanIndex_exact : atIdx q11EdgeS004G038082P04AtanReduced = q11EdgeS004G038082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G038082P04AtanReduced = N3.frac (257103334275688139731) (293977863770000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt12 : (1 : Int) * 293977863770000000000 ≤ (257103334275688139731 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1762848810435505117848 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt24 : (3 : Int) * 293977863770000000000 ≤ (257103334275688139731 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1174893082895505117848 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt36 : (5 : Int) * 293977863770000000000 ≤ (257103334275688139731 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 586937355355505117848 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G038082P04AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G038082P04AtanIndex]
theorem q11EdgeS004G038082P04AtanRatio_exact : (q11EdgeS004G038082P04AtanReduced - (q11EdgeS004G038082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G038082P04AtanReduced * ((q11EdgeS004G038082P04AtanIndex : Rat) / 4)) = q11EdgeS004G038082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G038082P04AtanReduced = N3.frac (257103334275688139731) (293977863770000000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G038082P04AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G038082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G038082P04AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G038082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((257103334275688139731 : Int) * 4 - (3 : Int) * 293977863770000000000) * (293977863770000000000 : Int) = (36619936448188139731 : Int) * 293977863770000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G038082P04AtanReduced - ((q11EdgeS004G038082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (36619936448188139731) (293977863770000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1175911455080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (257103334275688139731 : Int) * (3 : Int) * (1175911455080000000000 : Int) = (771310002827064419193 : Int) * 293977863770000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G038082P04AtanReduced * ((q11EdgeS004G038082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (771310002827064419193) (1175911455080000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1175911455080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1175911455080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1175911455080000000000 + (771310002827064419193 : Int) * 1) * (1175911455080000000000 : Int) = (1947221457907064419193 : Int) * 1 * 1175911455080000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G038082P04AtanReduced * ((q11EdgeS004G038082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1947221457907064419193) (1175911455080000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (293977863770000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1175911455080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1947221457907064419193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1947221457907064419193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (36619936448188139731 : Int) * 1175911455080000000000 * (1947221457907064419193 : Int) = (146479745792752558924 : Int) * 293977863770000000000 * (1947221457907064419193 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G038082P04AtanReduced - ((q11EdgeS004G038082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082P04AtanReduced * ((q11EdgeS004G038082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (146479745792752558924) (1947221457907064419193) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G038082P04AtanRatio = N3.frac (146479745792752558924) (1947221457907064419193) := rfl
  have hInt35 : (1947221457907064419193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1947221457907064419193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (146479745792752558924 : Int) * 1947221457907064419193 = (146479745792752558924 : Int) * 1947221457907064419193 := rfl
  have hBridge38 : ((q11EdgeS004G038082P04AtanReduced - ((q11EdgeS004G038082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G038082P04AtanReduced * ((q11EdgeS004G038082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G038082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G038082P04AtanDown_exact : rdn q11EdgeS004G038082P04AtanRatio = q11EdgeS004G038082P04AtanDown := by
  have hBridge1 : q11EdgeS004G038082P04AtanRatio = N3.frac (146479745792752558924) (1947221457907064419193) := rfl
  have hInt2 : 0 < (1947221457907064419193 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (82710768761 : Int) * 1947221457907064419193 ≤ (146479745792752558924 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1395553401913601843151 rfl
  have hInt4 : (146479745792752558924 : Int) * 1099511627776 < ((82710768761 : Int)+1) * 1947221457907064419193 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 551668055993462576041 rfl
  have hBridge5 : (rdn q11EdgeS004G038082P04AtanRatio) = N3.frac (82710768761) 1099511627776 := root129_rdn_cert (82710768761 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082P04AtanDown = N3.frac (82710768761) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82710768761 : Int) * 1099511627776 = (82710768761 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G038082P04AtanRatio) = q11EdgeS004G038082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G038082P04AtanUp_exact : rup q11EdgeS004G038082P04AtanRatio = q11EdgeS004G038082P04AtanUp := by
  have hBridge1 : q11EdgeS004G038082P04AtanRatio = N3.frac (146479745792752558924) (1947221457907064419193) := rfl
  have hInt2 : 0 < (1947221457907064419193 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((82710768762 : Int)-1) * 1947221457907064419193 < (146479745792752558924 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1395553401913601843150 rfl
  have hInt4 : (146479745792752558924 : Int) * 1099511627776 ≤ (82710768762 : Int) * 1947221457907064419193 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 551668055993462576042 rfl
  have hBridge5 : (rup q11EdgeS004G038082P04AtanRatio) = N3.frac (82710768762) 1099511627776 := root129_rup_cert (82710768762 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G038082P04AtanUp = N3.frac (41355384381) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82710768762 : Int) * 549755813888 = (41355384381 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G038082P04AtanRatio) = q11EdgeS004G038082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G038082P04AtanH0 : Rat := ((8930675532698199114286090225345178045802974786200126853992426515268076553621064534979183916700773727363952178638295581549173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G038082P04AtanH1 : Rat := ((2458722356697550905779053787599637036067279927242635734107736109220227630438219967199506175145282427 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G038082P04AtanH2 : Rat := ((1219497570338323110490448423443744330886219951383920306148268361081109324693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G038082P04AtanH3 : Rat := ((144054793739690199731266631062671236058732236885215 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G038082P04AtanH4 : Rat := ((13236614374339600400491847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G038082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G038082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G038082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G038082P04AtanP1 : Rat := ((6841071269035613475121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G038082P04AtanP2 : Rat := ((46800256108024539003880307116708194085964641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G038082P04AtanP3 : Rat := ((320163887444115153882975008739280841858331148208496770077539196561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G038082P04AtanP4 : Rat := ((2190263971776688170996467759841988495978362922133881687210054963256766005326627502258881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G038082P04AtanP5 : Rat := ((14983751928925331242043386422685377178010111892457675818299675632745325385230879771634081811220520029794799601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G038082P04AtanP6 : Rat := ((102504914823328037082791113752152819810480169929106988147254443068493939901628474115855167937524213933167808124739542943325394226721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G038082P04AtanH6_exact : hsum (-q11EdgeS004G038082P04AtanDown ^ 2) 6 0 = q11EdgeS004G038082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G038082P04AtanDown = N3.frac (82710768761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82710768761 : Int) * (82710768761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6841071269035613475121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanDown) = N3.frac (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P04AtanDown ^ 2) = (q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanDown) := pow_two q11EdgeS004G038082P04AtanDown
  have hBridge8 : (q11EdgeS004G038082P04AtanDown ^ 2) = N3.frac (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P04AtanDown ^ 2)) = N3.frac (-6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G038082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G038082P04AtanH5_exact : hsum (-q11EdgeS004G038082P04AtanDown ^ 2) 5 1 = q11EdgeS004G038082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G038082P04AtanDown = N3.frac (82710768761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82710768761 : Int) * (82710768761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6841071269035613475121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanDown) = N3.frac (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P04AtanDown ^ 2) = (q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanDown) := pow_two q11EdgeS004G038082P04AtanDown
  have hBridge8 : (q11EdgeS004G038082P04AtanDown ^ 2) = N3.frac (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P04AtanDown ^ 2)) = N3.frac (-6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6841071269035613475121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P04AtanDown ^ 2)) * q11EdgeS004G038082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082P04AtanDown ^ 2)) * q11EdgeS004G038082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G038082P04AtanDown ^ 2)) * q11EdgeS004G038082P04AtanH6)) = q11EdgeS004G038082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P04AtanDown ^ 2) 5 0 q11EdgeS004G038082P04AtanH6 q11EdgeS004G038082P04AtanH5 q11EdgeS004G038082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b2526feae3fac57e : q11EdgeS004G038082P04AtanH4 = N3.frac (13236614374339600400491847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G038082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P04AtanH4_exact : hsum (-q11EdgeS004G038082P04AtanDown ^ 2) 4 2 = q11EdgeS004G038082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G038082P04AtanDown = N3.frac (82710768761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82710768761 : Int) * (82710768761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6841071269035613475121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanDown) = N3.frac (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P04AtanDown ^ 2) = (q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanDown) := pow_two q11EdgeS004G038082P04AtanDown
  have hBridge8 : (q11EdgeS004G038082P04AtanDown ^ 2) = N3.frac (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P04AtanDown ^ 2)) = N3.frac (-6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P04AtanH4 = N3.frac (13236614374339600400491847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b2526feae3fac57e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6841071269035613475121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6841071269035613475121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P04AtanDown ^ 2)) * q11EdgeS004G038082P04AtanH5) = N3.frac (-6841071269035613475121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6841071269035613475121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13236614374339600400491847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082P04AtanDown ^ 2)) * q11EdgeS004G038082P04AtanH5)) = N3.frac (13236614374339600400491847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13236614374339600400491847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13236614374339600400491847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G038082P04AtanDown ^ 2)) * q11EdgeS004G038082P04AtanH5)) = q11EdgeS004G038082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P04AtanDown ^ 2) 4 1 q11EdgeS004G038082P04AtanH5 q11EdgeS004G038082P04AtanH4 q11EdgeS004G038082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fb072e675460eab1 : q11EdgeS004G038082P04AtanH3 = N3.frac (144054793739690199731266631062671236058732236885215) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G038082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P04AtanH3_exact : hsum (-q11EdgeS004G038082P04AtanDown ^ 2) 3 3 = q11EdgeS004G038082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G038082P04AtanDown = N3.frac (82710768761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82710768761 : Int) * (82710768761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6841071269035613475121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanDown) = N3.frac (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P04AtanDown ^ 2) = (q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanDown) := pow_two q11EdgeS004G038082P04AtanDown
  have hBridge8 : (q11EdgeS004G038082P04AtanDown ^ 2) = N3.frac (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P04AtanDown ^ 2)) = N3.frac (-6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P04AtanH3 = N3.frac (144054793739690199731266631062671236058732236885215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fb072e675460eab1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P04AtanH4 = N3.frac (13236614374339600400491847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b2526feae3fac57e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6841071269035613475121 : Int) * (13236614374339600400491847 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-90552622295598452985452482320111841029297838487 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P04AtanDown ^ 2)) * q11EdgeS004G038082P04AtanH4) = N3.frac (-90552622295598452985452482320111841029297838487) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-90552622295598452985452482320111841029297838487 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144054793739690199731266631062671236058732236885215 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082P04AtanDown ^ 2)) * q11EdgeS004G038082P04AtanH4)) = N3.frac (144054793739690199731266631062671236058732236885215) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144054793739690199731266631062671236058732236885215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144054793739690199731266631062671236058732236885215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G038082P04AtanDown ^ 2)) * q11EdgeS004G038082P04AtanH4)) = q11EdgeS004G038082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P04AtanDown ^ 2) 3 2 q11EdgeS004G038082P04AtanH4 q11EdgeS004G038082P04AtanH3 q11EdgeS004G038082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_85e8bb2ac73b8690 : q11EdgeS004G038082P04AtanH2 = N3.frac (1219497570338323110490448423443744330886219951383920306148268361081109324693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G038082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P04AtanH2_exact : hsum (-q11EdgeS004G038082P04AtanDown ^ 2) 2 4 = q11EdgeS004G038082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G038082P04AtanDown = N3.frac (82710768761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82710768761 : Int) * (82710768761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6841071269035613475121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanDown) = N3.frac (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P04AtanDown ^ 2) = (q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanDown) := pow_two q11EdgeS004G038082P04AtanDown
  have hBridge8 : (q11EdgeS004G038082P04AtanDown ^ 2) = N3.frac (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P04AtanDown ^ 2)) = N3.frac (-6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P04AtanH2 = N3.frac (1219497570338323110490448423443744330886219951383920306148268361081109324693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_85e8bb2ac73b8690
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P04AtanH3 = N3.frac (144054793739690199731266631062671236058732236885215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fb072e675460eab1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6841071269035613475121 : Int) * (144054793739690199731266631062671236058732236885215 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-985489110619445982155348914219640116445277830176726366000947282935236015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P04AtanDown ^ 2)) * q11EdgeS004G038082P04AtanH3) = N3.frac (-985489110619445982155348914219640116445277830176726366000947282935236015) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-985489110619445982155348914219640116445277830176726366000947282935236015 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219497570338323110490448423443744330886219951383920306148268361081109324693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082P04AtanDown ^ 2)) * q11EdgeS004G038082P04AtanH3)) = N3.frac (1219497570338323110490448423443744330886219951383920306148268361081109324693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219497570338323110490448423443744330886219951383920306148268361081109324693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219497570338323110490448423443744330886219951383920306148268361081109324693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G038082P04AtanDown ^ 2)) * q11EdgeS004G038082P04AtanH3)) = q11EdgeS004G038082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P04AtanDown ^ 2) 2 3 q11EdgeS004G038082P04AtanH3 q11EdgeS004G038082P04AtanH2 q11EdgeS004G038082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_69a839be2ee84bc2 : q11EdgeS004G038082P04AtanH1 = N3.frac (2458722356697550905779053787599637036067279927242635734107736109220227630438219967199506175145282427) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G038082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P04AtanH1_exact : hsum (-q11EdgeS004G038082P04AtanDown ^ 2) 1 5 = q11EdgeS004G038082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G038082P04AtanDown = N3.frac (82710768761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82710768761 : Int) * (82710768761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6841071269035613475121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanDown) = N3.frac (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P04AtanDown ^ 2) = (q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanDown) := pow_two q11EdgeS004G038082P04AtanDown
  have hBridge8 : (q11EdgeS004G038082P04AtanDown ^ 2) = N3.frac (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P04AtanDown ^ 2)) = N3.frac (-6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P04AtanH1 = N3.frac (2458722356697550905779053787599637036067279927242635734107736109220227630438219967199506175145282427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_69a839be2ee84bc2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P04AtanH2 = N3.frac (1219497570338323110490448423443744330886219951383920306148268361081109324693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_85e8bb2ac73b8690
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6841071269035613475121 : Int) * (1219497570338323110490448423443744330886219951383920306148268361081109324693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-8342669791100239387196283026195656298843796079298215181096947814436152838419868077015035266462853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P04AtanDown ^ 2)) * q11EdgeS004G038082P04AtanH2) = N3.frac (-8342669791100239387196283026195656298843796079298215181096947814436152838419868077015035266462853) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-8342669791100239387196283026195656298843796079298215181096947814436152838419868077015035266462853 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2458722356697550905779053787599637036067279927242635734107736109220227630438219967199506175145282427 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082P04AtanDown ^ 2)) * q11EdgeS004G038082P04AtanH2)) = N3.frac (2458722356697550905779053787599637036067279927242635734107736109220227630438219967199506175145282427) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2458722356697550905779053787599637036067279927242635734107736109220227630438219967199506175145282427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2458722356697550905779053787599637036067279927242635734107736109220227630438219967199506175145282427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G038082P04AtanDown ^ 2)) * q11EdgeS004G038082P04AtanH2)) = q11EdgeS004G038082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P04AtanDown ^ 2) 1 4 q11EdgeS004G038082P04AtanH2 q11EdgeS004G038082P04AtanH1 q11EdgeS004G038082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a1bb88a1e63805d7 : q11EdgeS004G038082P04AtanH0 = N3.frac (8930675532698199114286090225345178045802974786200126853992426515268076553621064534979183916700773727363952178638295581549173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G038082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P04AtanH0_exact : hsum (-q11EdgeS004G038082P04AtanDown ^ 2) 0 6 = q11EdgeS004G038082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G038082P04AtanDown = N3.frac (82710768761) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82710768761 : Int) * (82710768761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6841071269035613475121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanDown) = N3.frac (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G038082P04AtanDown ^ 2) = (q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanDown) := pow_two q11EdgeS004G038082P04AtanDown
  have hBridge8 : (q11EdgeS004G038082P04AtanDown ^ 2) = N3.frac (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G038082P04AtanDown ^ 2)) = N3.frac (-6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G038082P04AtanH0 = N3.frac (8930675532698199114286090225345178045802974786200126853992426515268076553621064534979183916700773727363952178638295581549173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a1bb88a1e63805d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G038082P04AtanH1 = N3.frac (2458722356697550905779053787599637036067279927242635734107736109220227630438219967199506175145282427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_69a839be2ee84bc2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6841071269035613475121 : Int) * (2458722356697550905779053787599637036067279927242635734107736109220227630438219967199506175145282427 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-16820294872939148871669705645258098749455785953132617965808155145267456667290204412537232414903858561452312247274482998667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G038082P04AtanDown ^ 2)) * q11EdgeS004G038082P04AtanH1) = N3.frac (-16820294872939148871669705645258098749455785953132617965808155145267456667290204412537232414903858561452312247274482998667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-16820294872939148871669705645258098749455785953132617965808155145267456667290204412537232414903858561452312247274482998667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8930675532698199114286090225345178045802974786200126853992426515268076553621064534979183916700773727363952178638295581549173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082P04AtanDown ^ 2)) * q11EdgeS004G038082P04AtanH1)) = N3.frac (8930675532698199114286090225345178045802974786200126853992426515268076553621064534979183916700773727363952178638295581549173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8930675532698199114286090225345178045802974786200126853992426515268076553621064534979183916700773727363952178638295581549173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8930675532698199114286090225345178045802974786200126853992426515268076553621064534979183916700773727363952178638295581549173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G038082P04AtanDown ^ 2)) * q11EdgeS004G038082P04AtanH1)) = q11EdgeS004G038082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G038082P04AtanDown ^ 2) 0 5 q11EdgeS004G038082P04AtanH1 q11EdgeS004G038082P04AtanH0 q11EdgeS004G038082P04AtanH1_exact hBridge33
theorem q11EdgeS004G038082P04AtanP0_exact : (q11EdgeS004G038082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G038082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G038082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G038082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_480c6f876dbdf395 : q11EdgeS004G038082P04AtanP1 = N3.frac (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G038082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P04AtanP1_exact : (q11EdgeS004G038082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G038082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G038082P04AtanP1 = N3.frac (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_480c6f876dbdf395
  have hBridge2 : q11EdgeS004G038082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G038082P04AtanDown = N3.frac (82710768761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82710768761 : Int) * (82710768761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6841071269035613475121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanDown) = N3.frac (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P04AtanDown ^ 2) = (q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanDown) := pow_two q11EdgeS004G038082P04AtanDown
  have hBridge10 : (q11EdgeS004G038082P04AtanDown ^ 2) = N3.frac (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6841071269035613475121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6841071269035613475121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P04AtanP0 * (q11EdgeS004G038082P04AtanDown ^ 2)) = N3.frac (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6841071269035613475121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6841071269035613475121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P04AtanP0 * (q11EdgeS004G038082P04AtanDown ^ 2)) = q11EdgeS004G038082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P04AtanDown ^ 2) 0 q11EdgeS004G038082P04AtanP0 q11EdgeS004G038082P04AtanP1 q11EdgeS004G038082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9a28575405c61f45 : q11EdgeS004G038082P04AtanP2 = N3.frac (46800256108024539003880307116708194085964641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G038082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P04AtanP2_exact : (q11EdgeS004G038082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G038082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G038082P04AtanP2 = N3.frac (46800256108024539003880307116708194085964641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9a28575405c61f45
  have hBridge2 : q11EdgeS004G038082P04AtanP1 = N3.frac (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_480c6f876dbdf395
  have hBridge3 : q11EdgeS004G038082P04AtanDown = N3.frac (82710768761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82710768761 : Int) * (82710768761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6841071269035613475121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanDown) = N3.frac (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P04AtanDown ^ 2) = (q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanDown) := pow_two q11EdgeS004G038082P04AtanDown
  have hBridge10 : (q11EdgeS004G038082P04AtanDown ^ 2) = N3.frac (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6841071269035613475121 : Int) * (6841071269035613475121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (46800256108024539003880307116708194085964641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P04AtanP1 * (q11EdgeS004G038082P04AtanDown ^ 2)) = N3.frac (46800256108024539003880307116708194085964641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46800256108024539003880307116708194085964641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (46800256108024539003880307116708194085964641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P04AtanP1 * (q11EdgeS004G038082P04AtanDown ^ 2)) = q11EdgeS004G038082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P04AtanDown ^ 2) 1 q11EdgeS004G038082P04AtanP1 q11EdgeS004G038082P04AtanP2 q11EdgeS004G038082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b9c90a91e3d5bca6 : q11EdgeS004G038082P04AtanP3 = N3.frac (320163887444115153882975008739280841858331148208496770077539196561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G038082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P04AtanP3_exact : (q11EdgeS004G038082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G038082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G038082P04AtanP3 = N3.frac (320163887444115153882975008739280841858331148208496770077539196561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b9c90a91e3d5bca6
  have hBridge2 : q11EdgeS004G038082P04AtanP2 = N3.frac (46800256108024539003880307116708194085964641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9a28575405c61f45
  have hBridge3 : q11EdgeS004G038082P04AtanDown = N3.frac (82710768761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82710768761 : Int) * (82710768761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6841071269035613475121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanDown) = N3.frac (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P04AtanDown ^ 2) = (q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanDown) := pow_two q11EdgeS004G038082P04AtanDown
  have hBridge10 : (q11EdgeS004G038082P04AtanDown ^ 2) = N3.frac (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46800256108024539003880307116708194085964641 : Int) * (6841071269035613475121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (320163887444115153882975008739280841858331148208496770077539196561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P04AtanP2 * (q11EdgeS004G038082P04AtanDown ^ 2)) = N3.frac (320163887444115153882975008739280841858331148208496770077539196561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (320163887444115153882975008739280841858331148208496770077539196561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (320163887444115153882975008739280841858331148208496770077539196561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P04AtanP2 * (q11EdgeS004G038082P04AtanDown ^ 2)) = q11EdgeS004G038082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P04AtanDown ^ 2) 2 q11EdgeS004G038082P04AtanP2 q11EdgeS004G038082P04AtanP3 q11EdgeS004G038082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_18af23edc0b8188d : q11EdgeS004G038082P04AtanP4 = N3.frac (2190263971776688170996467759841988495978362922133881687210054963256766005326627502258881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G038082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P04AtanP4_exact : (q11EdgeS004G038082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G038082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G038082P04AtanP4 = N3.frac (2190263971776688170996467759841988495978362922133881687210054963256766005326627502258881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_18af23edc0b8188d
  have hBridge2 : q11EdgeS004G038082P04AtanP3 = N3.frac (320163887444115153882975008739280841858331148208496770077539196561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b9c90a91e3d5bca6
  have hBridge3 : q11EdgeS004G038082P04AtanDown = N3.frac (82710768761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82710768761 : Int) * (82710768761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6841071269035613475121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanDown) = N3.frac (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P04AtanDown ^ 2) = (q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanDown) := pow_two q11EdgeS004G038082P04AtanDown
  have hBridge10 : (q11EdgeS004G038082P04AtanDown ^ 2) = N3.frac (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (320163887444115153882975008739280841858331148208496770077539196561 : Int) * (6841071269035613475121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2190263971776688170996467759841988495978362922133881687210054963256766005326627502258881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P04AtanP3 * (q11EdgeS004G038082P04AtanDown ^ 2)) = N3.frac (2190263971776688170996467759841988495978362922133881687210054963256766005326627502258881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2190263971776688170996467759841988495978362922133881687210054963256766005326627502258881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2190263971776688170996467759841988495978362922133881687210054963256766005326627502258881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P04AtanP3 * (q11EdgeS004G038082P04AtanDown ^ 2)) = q11EdgeS004G038082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P04AtanDown ^ 2) 3 q11EdgeS004G038082P04AtanP3 q11EdgeS004G038082P04AtanP4 q11EdgeS004G038082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d2b3637efe026a38 : q11EdgeS004G038082P04AtanP5 = N3.frac (14983751928925331242043386422685377178010111892457675818299675632745325385230879771634081811220520029794799601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G038082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P04AtanP5_exact : (q11EdgeS004G038082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G038082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G038082P04AtanP5 = N3.frac (14983751928925331242043386422685377178010111892457675818299675632745325385230879771634081811220520029794799601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d2b3637efe026a38
  have hBridge2 : q11EdgeS004G038082P04AtanP4 = N3.frac (2190263971776688170996467759841988495978362922133881687210054963256766005326627502258881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_18af23edc0b8188d
  have hBridge3 : q11EdgeS004G038082P04AtanDown = N3.frac (82710768761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82710768761 : Int) * (82710768761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6841071269035613475121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanDown) = N3.frac (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P04AtanDown ^ 2) = (q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanDown) := pow_two q11EdgeS004G038082P04AtanDown
  have hBridge10 : (q11EdgeS004G038082P04AtanDown ^ 2) = N3.frac (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2190263971776688170996467759841988495978362922133881687210054963256766005326627502258881 : Int) * (6841071269035613475121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (14983751928925331242043386422685377178010111892457675818299675632745325385230879771634081811220520029794799601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P04AtanP4 * (q11EdgeS004G038082P04AtanDown ^ 2)) = N3.frac (14983751928925331242043386422685377178010111892457675818299675632745325385230879771634081811220520029794799601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14983751928925331242043386422685377178010111892457675818299675632745325385230879771634081811220520029794799601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (14983751928925331242043386422685377178010111892457675818299675632745325385230879771634081811220520029794799601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P04AtanP4 * (q11EdgeS004G038082P04AtanDown ^ 2)) = q11EdgeS004G038082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P04AtanDown ^ 2) 4 q11EdgeS004G038082P04AtanP4 q11EdgeS004G038082P04AtanP5 q11EdgeS004G038082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_451e72b2694dad79 : q11EdgeS004G038082P04AtanP6 = N3.frac (102504914823328037082791113752152819810480169929106988147254443068493939901628474115855167937524213933167808124739542943325394226721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G038082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P04AtanP6_exact : (q11EdgeS004G038082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G038082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G038082P04AtanP6 = N3.frac (102504914823328037082791113752152819810480169929106988147254443068493939901628474115855167937524213933167808124739542943325394226721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_451e72b2694dad79
  have hBridge2 : q11EdgeS004G038082P04AtanP5 = N3.frac (14983751928925331242043386422685377178010111892457675818299675632745325385230879771634081811220520029794799601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d2b3637efe026a38
  have hBridge3 : q11EdgeS004G038082P04AtanDown = N3.frac (82710768761) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82710768761 : Int) * (82710768761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6841071269035613475121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanDown) = N3.frac (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G038082P04AtanDown ^ 2) = (q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanDown) := pow_two q11EdgeS004G038082P04AtanDown
  have hBridge10 : (q11EdgeS004G038082P04AtanDown ^ 2) = N3.frac (6841071269035613475121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14983751928925331242043386422685377178010111892457675818299675632745325385230879771634081811220520029794799601 : Int) * (6841071269035613475121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (102504914823328037082791113752152819810480169929106988147254443068493939901628474115855167937524213933167808124739542943325394226721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G038082P04AtanP5 * (q11EdgeS004G038082P04AtanDown ^ 2)) = N3.frac (102504914823328037082791113752152819810480169929106988147254443068493939901628474115855167937524213933167808124739542943325394226721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102504914823328037082791113752152819810480169929106988147254443068493939901628474115855167937524213933167808124739542943325394226721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (102504914823328037082791113752152819810480169929106988147254443068493939901628474115855167937524213933167808124739542943325394226721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G038082P04AtanP5 * (q11EdgeS004G038082P04AtanDown ^ 2)) = q11EdgeS004G038082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G038082P04AtanDown ^ 2) 5 q11EdgeS004G038082P04AtanP5 q11EdgeS004G038082P04AtanP6 q11EdgeS004G038082P04AtanP5_exact hBridge19
def q11EdgeS004G038082P04AtanSeries : QI := ⟨((11608854655818182956883323311836321324459836666819110018907573270685244454804280943038714578533887462057955570485560471706864901137746170791760001920403910330399 : Rat) / (45045 * 2 ^ 520)), ((11608854655958860874676233432623959538863806441377046403809410015887944125789905452541776713519209463781533564715270385059848743293273210693184682543340911687649 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G038082P04AtanShifted : QI := ⟨((10595522775626425198256375354147817889778838495283622113439829143234269505017548798572565386762044544801994806032590163678211186658479458332748484611685600225972624791895013359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10595522775639841289979581161460585860027027432976764724336682361479792697143700008667262245295273963571593608955459609819211934179769442799927378711651708497334805363659638801 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G038082P04AtanPositive : QI := ⟨((10595522775626425198256375354147817889778838495283622113439829143234269505017548798572565386762044544801994806032590163678211186658479458332748484611685600225972624791895013359 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10595522775639841289979581161460585860027027432976764724336682361479792697143700008667262245295273963571593608955459609819211934179769442799927378711651708497334805363659638801 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G038082P04AtanValue : QI := ⟨((790092233339 : Rat) / 1099511627776), ((790092233341 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_48c127c2a8906e74 : q11EdgeS004G038082P04AtanSeries.lo = N3.frac (11608854655818182956883323311836321324459836666819110018907573270685244454804280943038714578533887462057955570485560471706864901137746170791760001920403910330399) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G038082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_737c988eb4177159 : q11EdgeS004G038082P04AtanSeries.hi = N3.frac (11608854655958860874676233432623959538863806441377046403809410015887944125789905452541776713519209463781533564715270385059848743293273210693184682543340911687649) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G038082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P04AtanSeries_exact : atser q11EdgeS004G038082P04AtanRatio = q11EdgeS004G038082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G038082P04AtanRatio q11EdgeS004G038082P04AtanDown q11EdgeS004G038082P04AtanUp q11EdgeS004G038082P04AtanH0 q11EdgeS004G038082P04AtanP6 q11EdgeS004G038082P04AtanSeries
    q11EdgeS004G038082P04AtanDown_exact q11EdgeS004G038082P04AtanUp_exact q11EdgeS004G038082P04AtanH0_exact q11EdgeS004G038082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P04AtanDown = N3.frac (82710768761) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G038082P04AtanUp = N3.frac (41355384381) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G038082P04AtanH0 = N3.frac (8930675532698199114286090225345178045802974786200126853992426515268076553621064534979183916700773727363952178638295581549173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a1bb88a1e63805d7
  have hBridge7 : q11EdgeS004G038082P04AtanP6 = N3.frac (102504914823328037082791113752152819810480169929106988147254443068493939901628474115855167937524213933167808124739542943325394226721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_451e72b2694dad79
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (82710768761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82710768761 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G038082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (82710768761 : Int) * (8930675532698199114286090225345178045802974786200126853992426515268076553621064534979183916700773727363952178638295581549173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (738663038864521241342851820227307402752783714107312106089433999149622915751797685971321276882727981793783906734414229704681666153784653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanH0) = N3.frac (738663038864521241342851820227307402752783714107312106089433999149622915751797685971321276882727981793783906734414229704681666153784653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (82710768761 : Int) * (102504914823328037082791113752152819810480169929106988147254443068493939901628474115855167937524213933167808124739542943325394226721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (8478260306818286443602768822019958945278725179382353859876730057668041547733423809929770719047386553464536886014549379738216010265485038262681 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanP6) = N3.frac (8478260306818286443602768822019958945278725179382353859876730057668041547733423809929770719047386553464536886014549379738216010265485038262681) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8478260306818286443602768822019958945278725179382353859876730057668041547733423809929770719047386553464536886014549379738216010265485038262681 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (8478260306818286443602768822019958945278725179382353859876730057668041547733423809929770719047386553464536886014549379738216010265485038262681 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanP6) / (13 : Rat)) = N3.frac (8478260306818286443602768822019958945278725179382353859876730057668041547733423809929770719047386553464536886014549379738216010265485038262681) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((738663038864521241342851820227307402752783714107312106089433999149622915751797685971321276882727981793783906734414229704681666153784653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (8478260306818286443602768822019958945278725179382353859876730057668041547733423809929770719047386553464536886014549379738216010265485038262681 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11608854655818182956883323311836321324459836666819110018907573270685244454804280943038714578533887462057955570485560471706864901137746170791760001920403910330399 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanH0) - ((q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanP6) / (13 : Rat))) = N3.frac (11608854655818182956883323311836321324459836666819110018907573270685244454804280943038714578533887462057955570485560471706864901137746170791760001920403910330399) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((738663038864521241342851820227307402752783714107312106089433999149622915751797685971321276882727981793783906734414229704681666153784653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (8478260306818286443602768822019958945278725179382353859876730057668041547733423809929770719047386553464536886014549379738216010265485038262681 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11608854655818241711227249562561375491647773265134600800473066390397493400543580582566640371160890275369038568874375980947484981964947756628711141731719070709729 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanH0) + ((q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanP6) / (13 : Rat))) = N3.frac (11608854655818241711227249562561375491647773265134600800473066390397493400543580582566640371160890275369038568874375980947484981964947756628711141731719070709729) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((41355384381 : Int) * 1099511627776 - (82710768761 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G038082P04AtanUp - q11EdgeS004G038082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((11608854655818241711227249562561375491647773265134600800473066390397493400543580582566640371160890275369038568874375980947484981964947756628711141731719070709729 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11608854655958860874676233432623959538863806441377046403809410015887944125789905452541776713519209463781533564715270385059848743293273210693184682543340911687649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanH0) + ((q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G038082P04AtanUp - q11EdgeS004G038082P04AtanDown)) = N3.frac (11608854655958860874676233432623959538863806441377046403809410015887944125789905452541776713519209463781533564715270385059848743293273210693184682543340911687649) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G038082P04AtanSeries.lo = N3.frac (11608854655818182956883323311836321324459836666819110018907573270685244454804280943038714578533887462057955570485560471706864901137746170791760001920403910330399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48c127c2a8906e74
  have hBridge52 : q11EdgeS004G038082P04AtanSeries.hi = N3.frac (11608854655958860874676233432623959538863806441377046403809410015887944125789905452541776713519209463781533564715270385059848743293273210693184682543340911687649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_737c988eb4177159
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (11608854655818182956883323311836321324459836666819110018907573270685244454804280943038714578533887462057955570485560471706864901137746170791760001920403910330399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11608854655818182956883323311836321324459836666819110018907573270685244454804280943038714578533887462057955570485560471706864901137746170791760001920403910330399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanH0) - ((q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanP6) / (13 : Rat))) = q11EdgeS004G038082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (11608854655958860874676233432623959538863806441377046403809410015887944125789905452541776713519209463781533564715270385059848743293273210693184682543340911687649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11608854655958860874676233432623959538863806441377046403809410015887944125789905452541776713519209463781533564715270385059848743293273210693184682543340911687649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanH0) + ((q11EdgeS004G038082P04AtanDown * q11EdgeS004G038082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G038082P04AtanUp - q11EdgeS004G038082P04AtanDown)) = q11EdgeS004G038082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_11cdca8f859227f3 : q11EdgeS004G038082P04AtanShifted.lo = N3.frac (10595522775626425198256375354147817889778838495283622113439829143234269505017548798572565386762044544801994806032590163678211186658479458332748484611685600225972624791895013359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G038082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_98ab8fb84858bff4 : q11EdgeS004G038082P04AtanShifted.hi = N3.frac (10595522775639841289979581161460585860027027432976764724336682361479792697143700008667262245295273963571593608955459609819211934179769442799927378711651708497334805363659638801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G038082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P04AtanShifted_exact : atanS q11EdgeS004G038082P04AtanReduced = q11EdgeS004G038082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G038082P04AtanReduced q11EdgeS004G038082P04AtanRatio q11EdgeS004G038082P04AtanIndex q11EdgeS004G038082P04AtanSeries q11EdgeS004G038082P04AtanShifted
    q11EdgeS004G038082P04AtanIndex_exact q11EdgeS004G038082P04AtanRatio_exact q11EdgeS004G038082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G038082P04AtanSeries.lo = N3.frac (11608854655818182956883323311836321324459836666819110018907573270685244454804280943038714578533887462057955570485560471706864901137746170791760001920403910330399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48c127c2a8906e74
  have hBridge9 : q11EdgeS004G038082P04AtanSeries.hi = N3.frac (11608854655958860874676233432623959538863806441377046403809410015887944125789905452541776713519209463781533564715270385059848743293273210693184682543340911687649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_737c988eb4177159
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11608854655818182956883323311836321324459836666819110018907573270685244454804280943038714578533887462057955570485560471706864901137746170791760001920403910330399 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10595522775626425198256375354147817889778838495283622113439829143234269505017548798572565386762044544801994806032590163678211186658479458332748484611685600225972624791895013359 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G038082P04AtanSeries.lo) = N3.frac (10595522775626425198256375354147817889778838495283622113439829143234269505017548798572565386762044544801994806032590163678211186658479458332748484611685600225972624791895013359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11608854655958860874676233432623959538863806441377046403809410015887944125789905452541776713519209463781533564715270385059848743293273210693184682543340911687649 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10595522775639841289979581161460585860027027432976764724336682361479792697143700008667262245295273963571593608955459609819211934179769442799927378711651708497334805363659638801 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G038082P04AtanSeries.hi) = N3.frac (10595522775639841289979581161460585860027027432976764724336682361479792697143700008667262245295273963571593608955459609819211934179769442799927378711651708497334805363659638801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G038082P04AtanShifted.lo = N3.frac (10595522775626425198256375354147817889778838495283622113439829143234269505017548798572565386762044544801994806032590163678211186658479458332748484611685600225972624791895013359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11cdca8f859227f3
  have hBridge21 : q11EdgeS004G038082P04AtanShifted.hi = N3.frac (10595522775639841289979581161460585860027027432976764724336682361479792697143700008667262245295273963571593608955459609819211934179769442799927378711651708497334805363659638801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98ab8fb84858bff4
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10595522775626425198256375354147817889778838495283622113439829143234269505017548798572565386762044544801994806032590163678211186658479458332748484611685600225972624791895013359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10595522775626425198256375354147817889778838495283622113439829143234269505017548798572565386762044544801994806032590163678211186658479458332748484611685600225972624791895013359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G038082P04AtanSeries.lo) = q11EdgeS004G038082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (10595522775639841289979581161460585860027027432976764724336682361479792697143700008667262245295273963571593608955459609819211934179769442799927378711651708497334805363659638801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10595522775639841289979581161460585860027027432976764724336682361479792697143700008667262245295273963571593608955459609819211934179769442799927378711651708497334805363659638801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G038082P04AtanSeries.hi) = q11EdgeS004G038082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G038082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_dc60238906859a16 : q11EdgeS004G038082P04AtanPositive.lo = N3.frac (10595522775626425198256375354147817889778838495283622113439829143234269505017548798572565386762044544801994806032590163678211186658479458332748484611685600225972624791895013359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G038082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_168e95d3ef340648 : q11EdgeS004G038082P04AtanPositive.hi = N3.frac (10595522775639841289979581161460585860027027432976764724336682361479792697143700008667262245295273963571593608955459609819211934179769442799927378711651708497334805363659638801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G038082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G038082P04AtanPositive_exact : atanP q11EdgeS004G038082P04AtanMagnitude = q11EdgeS004G038082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G038082P04AtanMagnitude q11EdgeS004G038082P04AtanReduced q11EdgeS004G038082P04AtanShifted q11EdgeS004G038082P04AtanPositive
    q11EdgeS004G038082P04AtanReduced_exact q11EdgeS004G038082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P04AtanMagnitude = N3.frac (257103334275688139731) (293977863770000000000) := rfl
  have hInt5 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (257103334275688139731 : Int) * 1 ≤ (1 : Int) * 293977863770000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36874529494311860269 rfl
  have hBridge8 : q11EdgeS004G038082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082P04AtanShifted.lo = N3.frac (10595522775626425198256375354147817889778838495283622113439829143234269505017548798572565386762044544801994806032590163678211186658479458332748484611685600225972624791895013359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11cdca8f859227f3
  have hBridge10 : q11EdgeS004G038082P04AtanShifted.hi = N3.frac (10595522775639841289979581161460585860027027432976764724336682361479792697143700008667262245295273963571593608955459609819211934179769442799927378711651708497334805363659638801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98ab8fb84858bff4
  have hBridge11 : q11EdgeS004G038082P04AtanPositive.lo = N3.frac (10595522775626425198256375354147817889778838495283622113439829143234269505017548798572565386762044544801994806032590163678211186658479458332748484611685600225972624791895013359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc60238906859a16
  have hBridge12 : q11EdgeS004G038082P04AtanPositive.hi = N3.frac (10595522775639841289979581161460585860027027432976764724336682361479792697143700008667262245295273963571593608955459609819211934179769442799927378711651708497334805363659638801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_168e95d3ef340648
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (10595522775626425198256375354147817889778838495283622113439829143234269505017548798572565386762044544801994806032590163678211186658479458332748484611685600225972624791895013359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10595522775626425198256375354147817889778838495283622113439829143234269505017548798572565386762044544801994806032590163678211186658479458332748484611685600225972624791895013359 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G038082P04AtanShifted.lo = q11EdgeS004G038082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (10595522775639841289979581161460585860027027432976764724336682361479792697143700008667262245295273963571593608955459609819211934179769442799927378711651708497334805363659638801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10595522775639841289979581161460585860027027432976764724336682361479792697143700008667262245295273963571593608955459609819211934179769442799927378711651708497334805363659638801 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G038082P04AtanShifted.hi = q11EdgeS004G038082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G038082P04AtanValue_exact : atanI q11EdgeS004G038082P04AtanArgument = q11EdgeS004G038082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G038082P04AtanArgument q11EdgeS004G038082P04AtanMagnitude q11EdgeS004G038082P04AtanPositive q11EdgeS004G038082P04AtanValue
    q11EdgeS004G038082P04AtanMagnitude_exact q11EdgeS004G038082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P04AtanArgument = N3.frac (257103334275688139731) (293977863770000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (293977863770000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293977863769999999999 rfl
  have hInt7 : (0 : Int) * 293977863770000000000 ≤ (257103334275688139731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 257103334275688139731 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G038082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G038082P04AtanPositive.lo = N3.frac (10595522775626425198256375354147817889778838495283622113439829143234269505017548798572565386762044544801994806032590163678211186658479458332748484611685600225972624791895013359) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc60238906859a16
  have hBridge10 : q11EdgeS004G038082P04AtanPositive.hi = N3.frac (10595522775639841289979581161460585860027027432976764724336682361479792697143700008667262245295273963571593608955459609819211934179769442799927378711651708497334805363659638801) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_168e95d3ef340648
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (790092233339 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (10595522775626425198256375354147817889778838495283622113439829143234269505017548798572565386762044544801994806032590163678211186658479458332748484611685600225972624791895013359 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8703222631299428353304983263322903472730146040593788107131336454418397157093484354378134350377937000120717874133256348616654363530386477815726085307337029751779390051355459584 rfl
  have hInt13 : (10595522775626425198256375354147817889778838495283622113439829143234269505017548798572565386762044544801994806032590163678211186658479458332748484611685600225972624791895013359 : Int) * 1099511627776 < ((790092233339 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6041765361968742700169429726037016908429718055807197237096149513170637528811372178093555780504098275765451194519337991244364768580554275192992267219007162248220609948644540415 rfl
  have hBridge14 : (rdn q11EdgeS004G038082P04AtanPositive.lo) = N3.frac (790092233339) 1099511627776 := root129_rdn_cert (790092233339 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((790092233341 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (10595522775639841289979581161460585860027027432976764724336682361479792697143700008667262245295273963571593608955459609819211934179769442799927378711651708497334805363659638801 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8709383487005395331348285589744740690553756444298479992183238286213465820320933853051118236907848628419760108707955529521983268253067623252265904658281523057545094519718936575 rfl
  have hInt17 : (10595522775639841289979581161460585860027027432976764724336682361479792697143700008667262245295273963571593608955459609819211934179769442799927378711651708497334805363659638801 : Int) * 1099511627776 ≤ (790092233341 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6035604506262775722126127399615179690606107652102505352044247681375568865583922679420571893974186647466408959944638810339035863857873129756452447868062668942454905480281063424 rfl
  have hBridge18 : (rup q11EdgeS004G038082P04AtanPositive.hi) = N3.frac (790092233341) 1099511627776 := root129_rup_cert (790092233341 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G038082P04AtanValue.lo = N3.frac (790092233339) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G038082P04AtanValue.hi = N3.frac (790092233341) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (790092233339 : Int) * 1099511627776 = (790092233339 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G038082P04AtanPositive.lo) = q11EdgeS004G038082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (790092233341 : Int) * 1099511627776 = (790092233341 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G038082P04AtanPositive.hi) = q11EdgeS004G038082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G038082P04 : EV := ⟨⟨((36502997577 : Rat) / 274877906944), ((18251498789 : Rat) / 137438953472)⟩, ⟨((712960764073 : Rat) / 2199023255552), ((712960764075 : Rat) / 2199023255552)⟩, ⟨((790092233339 : Rat) / 1099511627776), ((790092233341 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G038082P04AtU_exact : edge q11EdgeS004G038082P04U q11EdgeS004G038082Y = q11EdgeS004G038082P04 := by
  refine q11Edge082_exact q11EdgeS004G038082P04U q11EdgeS004G038082Y q11EdgeS004G038082P04LogArgument q11EdgeS004G038082P04AtanArgument q11EdgeS004G038082P04LogValue q11EdgeS004G038082P04AtanValue q11EdgeS004G038082P04
    q11EdgeS004G038082P04LogArgument_exact q11EdgeS004G038082P04AtanArgument_exact q11EdgeS004G038082P04LogValue_exact q11EdgeS004G038082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G038082P04U = N3.frac (257103334275688139731) (282400206314498845000) := rfl
  have hBridge5 : q11EdgeS004G038082Y = N3.frac (58795572754000000) (56480041262899769) := rfl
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
  have hInt17 : 0 < (282400206314498845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282400206314498844999 rfl
  have hInt18 : (0 : Int) * 282400206314498845000 ≤ (257103334275688139731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 257103334275688139731 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G038082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (56480041262899769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56480041262899768 rfl
  have hInt22 : (0 : Int) * 56480041262899769 ≤ (58795572754000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58795572754000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G038082P04LogValue.lo = N3.frac (712960764073) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G038082P04LogValue.hi = N3.frac (712960764075) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (712960764073 : Int) * (2199023255552 : Int) = (712960764073 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P04LogValue.lo) = N3.frac (712960764073) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (712960764075 : Int) * (2199023255552 : Int) = (712960764075 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P04LogValue.hi) = N3.frac (712960764075) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G038082P04AtanValue.lo = N3.frac (790092233339) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G038082P04AtanValue.hi = N3.frac (790092233341) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((712960764073 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1486062491479 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1486062491479) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (621004621058265717711243837440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (257103334275688139731 : Int) * (-1486062491479 : Int) * (621004621058265717711243837440000 : Int) = (-382071621501287294785860548852149 : Int) * 282400206314498845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P04LogValue.lo) - (1 : Rat))) = N3.frac (-382071621501287294785860548852149) (621004621058265717711243837440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (58795572754000000 : Int) * (790092233339 : Int) * (485159860201770091961909248 : Int) = (362921292091043115981296875 : Int) * 56480041262899769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G038082Y * q11EdgeS004G038082P04AtanValue.lo) = N3.frac (362921292091043115981296875) (485159860201770091961909248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (621004621058265717711243837440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (621004621058265717711243837440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-382071621501287294785860548852149 : Int) * 485159860201770091961909248 + (362921292091043115981296875 : Int) * 621004621058265717711243837440000) * (621004621058265717711243837440000 : Int) = (82467632375247893670199451147851 : Int) * 621004621058265717711243837440000 * 485159860201770091961909248 := rfl
  have hBridge57 : ((q11EdgeS004G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P04AtanValue.lo)) = N3.frac (82467632375247893670199451147851) (621004621058265717711243837440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((712960764075 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1486062491477 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1486062491477) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (282400206314498845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (621004621058265717711243837440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (257103334275688139731 : Int) * (-1486062491477 : Int) * (621004621058265717711243837440000 : Int) = (-382071621500773088117309172572687 : Int) * 282400206314498845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P04LogValue.hi) - (1 : Rat))) = N3.frac (-382071621500773088117309172572687) (621004621058265717711243837440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (56480041262899769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (58795572754000000 : Int) * (790092233341 : Int) * (485159860201770091961909248 : Int) = (362921292091961796805578125 : Int) * 56480041262899769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G038082Y * q11EdgeS004G038082P04AtanValue.hi) = N3.frac (362921292091961796805578125) (485159860201770091961909248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (621004621058265717711243837440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (485159860201770091961909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (621004621058265717711243837440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-382071621500773088117309172572687 : Int) * 485159860201770091961909248 + (362921292091961796805578125 : Int) * 621004621058265717711243837440000) * (621004621058265717711243837440000 : Int) = (82467632376938011793830827427313 : Int) * 621004621058265717711243837440000 * 485159860201770091961909248 := rfl
  have hBridge77 : ((q11EdgeS004G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P04AtanValue.hi)) = N3.frac (82467632376938011793830827427313) (621004621058265717711243837440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (621004621058265717711243837440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (146011990308 : Int) * 621004621058265717711243837440000 ≤ (82467632375247893670199451147851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 558862143093566299241437122789376 rfl
  have hInt80 : (82467632375247893670199451147851 : Int) * 1099511627776 < ((146011990308 : Int)+1) * 621004621058265717711243837440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62142477964699418469806714650623 rfl
  have hBridge81 : (rdn ((q11EdgeS004G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P04AtanValue.lo))) = N3.frac (146011990308) 1099511627776 := root129_rdn_cert (146011990308 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (621004621058265717711243837440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((146011990312 : Int)-1) * 621004621058265717711243837440000 < (82467632376938011793830827427313 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 554152809166422491326123908005887 rfl
  have hInt84 : (82467632376938011793830827427313 : Int) * 1099511627776 ≤ (146011990312 : Int) * 621004621058265717711243837440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66851811891843226385119929434112 rfl
  have hBridge85 : (rup ((q11EdgeS004G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P04AtanValue.hi))) = N3.frac (146011990312) 1099511627776 := root129_rup_cert (146011990312 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G038082P04.g.lo = N3.frac (36502997577) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (146011990308 : Int) * 274877906944 = (36502997577 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P04AtanValue.lo))) = q11EdgeS004G038082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G038082P04.g.hi = N3.frac (18251498789) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (146011990312 : Int) * 137438953472 = (18251498789 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G038082Y * q11EdgeS004G038082P04AtanValue.hi))) = q11EdgeS004G038082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G038082P04.l.lo = N3.frac (712960764073) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (712960764073 : Int) * 2199023255552 = (712960764073 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P04LogValue.lo) = q11EdgeS004G038082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G038082P04.l.hi = N3.frac (712960764075) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (712960764075 : Int) * 2199023255552 = (712960764075 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G038082P04LogValue.hi) = q11EdgeS004G038082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G038082P04.a.lo = N3.frac (790092233339) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (790092233339 : Int) * 1099511627776 = (790092233339 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G038082P04AtanValue.lo = q11EdgeS004G038082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G038082P04.a.hi = N3.frac (790092233341) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (790092233341 : Int) * 1099511627776 = (790092233341 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G038082P04AtanValue.hi = q11EdgeS004G038082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G038082P04_exact : edge (q11EdgeS004G038082X - pinnedEdge 4) q11EdgeS004G038082Y = q11EdgeS004G038082P04 := by
  rw [q11EdgeS004G038082P04U_exact]
  exact q11EdgeS004G038082P04AtU_exact

end Li2Lean.P0.Q11Data
end
