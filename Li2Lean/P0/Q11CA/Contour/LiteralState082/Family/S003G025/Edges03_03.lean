/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G025.Coordinates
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
def q11EdgeS003G025082P03U : Rat := ((2202634687753524766959 : Rat) / 1281108503929921611250)
def q11EdgeS003G025082P03LogArgument : Rat := ((5055519699518694949947925638086615258107681 : Rat) / 1641238998841561976456425120569796126562500)
def q11EdgeS003G025082P03AtanArgument : Rat := ((2202634687753524766959 : Rat) / 451575167412500000000)
theorem q11EdgeS003G025082P03U_exact : q11EdgeS003G025082X - pinnedEdge 3 = q11EdgeS003G025082P03U := by
  have hBridge1 : q11EdgeS003G025082X = N3.frac (12013310010838903095961) (5124434015719686445000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1281108503929921611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12013310010838903095961 : Int) * 32 - (20 : Int) * 5124434015719686445000) * (1281108503929921611250 : Int) = (2202634687753524766959 : Int) * 5124434015719686445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G025082X - pinnedEdge 3) = N3.frac (2202634687753524766959) (1281108503929921611250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G025082P03U = N3.frac (2202634687753524766959) (1281108503929921611250) := rfl
  have hInt9 : (1281108503929921611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1281108503929921611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2202634687753524766959 : Int) * 1281108503929921611250 = (2202634687753524766959 : Int) * 1281108503929921611250 := rfl
  have hBridge12 : (q11EdgeS003G025082X - pinnedEdge 3) = q11EdgeS003G025082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G025082P03LogArgument_exact : q11EdgeS003G025082P03U ^ 2 + q11EdgeS003G025082Y ^ 2 = q11EdgeS003G025082P03LogArgument := by
  have hBridge1 : q11EdgeS003G025082P03U = N3.frac (2202634687753524766959) (1281108503929921611250) := rfl
  have hInt2 : (1281108503929921611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1281108503929921611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1641238998841561976456425120569796126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2202634687753524766959 : Int) * (2202634687753524766959 : Int) * (1641238998841561976456425120569796126562500 : Int) = (4851599567695067548002769388086615258107681 : Int) * 1281108503929921611250 * 1281108503929921611250 := rfl
  have hBridge6 : (q11EdgeS003G025082P03U * q11EdgeS003G025082P03U) = N3.frac (4851599567695067548002769388086615258107681) (1641238998841561976456425120569796126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P03U ^ 2) = (q11EdgeS003G025082P03U * q11EdgeS003G025082P03U) := pow_two q11EdgeS003G025082P03U
  have hBridge8 : (q11EdgeS003G025082P03U ^ 2) = N3.frac (4851599567695067548002769388086615258107681) (1641238998841561976456425120569796126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
  have hInt10 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1050392959258599664932112077164669521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (361260133930000000 : Int) * (361260133930000000 : Int) * (1050392959258599664932112077164669521 : Int) = (130508884367121537244900000000000000 : Int) * 1024886803143937289 * 1024886803143937289 := rfl
  have hBridge14 : (q11EdgeS003G025082Y * q11EdgeS003G025082Y) = N3.frac (130508884367121537244900000000000000) (1050392959258599664932112077164669521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G025082Y ^ 2) = (q11EdgeS003G025082Y * q11EdgeS003G025082Y) := pow_two q11EdgeS003G025082Y
  have hBridge16 : (q11EdgeS003G025082Y ^ 2) = N3.frac (130508884367121537244900000000000000) (1050392959258599664932112077164669521) := hBridge15.trans hBridge14
  have hInt17 : (1641238998841561976456425120569796126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1050392959258599664932112077164669521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1641238998841561976456425120569796126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4851599567695067548002769388086615258107681 : Int) * 1050392959258599664932112077164669521 + (130508884367121537244900000000000000 : Int) * 1641238998841561976456425120569796126562500) * (1641238998841561976456425120569796126562500 : Int) = (5055519699518694949947925638086615258107681 : Int) * 1641238998841561976456425120569796126562500 * 1050392959258599664932112077164669521 := rfl
  have hBridge21 : ((q11EdgeS003G025082P03U ^ 2) + (q11EdgeS003G025082Y ^ 2)) = N3.frac (5055519699518694949947925638086615258107681) (1641238998841561976456425120569796126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G025082P03LogArgument = N3.frac (5055519699518694949947925638086615258107681) (1641238998841561976456425120569796126562500) := rfl
  have hInt23 : (1641238998841561976456425120569796126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1641238998841561976456425120569796126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5055519699518694949947925638086615258107681 : Int) * 1641238998841561976456425120569796126562500 = (5055519699518694949947925638086615258107681 : Int) * 1641238998841561976456425120569796126562500 := rfl
  have hBridge26 : ((q11EdgeS003G025082P03U ^ 2) + (q11EdgeS003G025082Y ^ 2)) = q11EdgeS003G025082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G025082P03AtanArgument_exact : q11EdgeS003G025082P03U / q11EdgeS003G025082Y = q11EdgeS003G025082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G025082P03U = N3.frac (2202634687753524766959) (1281108503929921611250) := rfl
  have hBridge2 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
  have hInt3 : (1281108503929921611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (451575167412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (361260133930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2202634687753524766959 : Int) * 1024886803143937289 * (451575167412500000000 : Int) = (2202634687753524766959 : Int) * 1281108503929921611250 * (361260133930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G025082P03U / q11EdgeS003G025082Y) = N3.frac (2202634687753524766959) (451575167412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G025082P03AtanArgument = N3.frac (2202634687753524766959) (451575167412500000000) := rfl
  have hInt10 : (451575167412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (451575167412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2202634687753524766959 : Int) * 451575167412500000000 = (2202634687753524766959 : Int) * 451575167412500000000 := rfl
  have hBridge13 : (q11EdgeS003G025082P03U / q11EdgeS003G025082Y) = q11EdgeS003G025082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G025082P03LogK : Int := 2
def q11EdgeS003G025082P03LogDown : Rat := ((13229817101 : Rat) / 17179869184)
def q11EdgeS003G025082P03LogUp : Rat := ((846708294465 : Rat) / 1099511627776)
def q11EdgeS003G025082P03LogY : Rat := ((-3950052083 : Rat) / 30409686285)
theorem q11EdgeS003G025082P03LogK_exact : logRed q11EdgeS003G025082P03LogArgument = q11EdgeS003G025082P03LogK := by
  have hBridge1 : q11EdgeS003G025082P03LogArgument = N3.frac (5055519699518694949947925638086615258107681) (1641238998841561976456425120569796126562500) := rfl
  have hInt2 : (1641238998841561976456425120569796126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-524858045352916954964225285187511080997279 : Int) * 5055519699518694949947925638086615258107681 + (1616723822432578460523692048198948050012064 : Int) * 1641238998841561976456425120569796126562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G025082P03LogArgument.num = (5055519699518694949947925638086615258107681 : Int) ∧ q11EdgeS003G025082P03LogArgument.den = (1641238998841561976456425120569796126562500 : Nat) := N3.canonical hInt2 (-524858045352916954964225285187511080997279) (1616723822432578460523692048198948050012064) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 5055519699518694949947925638086615258107681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5055519699518694949947925638086615258107681 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5055519699518694949947925638086615258107681 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1641238998841561976456425120569796126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1641238998841561976456425120569796126562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1641238998841561976456425120569796126562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1641238998841561976456425120569796126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3282477997683123952912850241139592253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5055519699518694949947925638086615258107681 : Int) * 1 * (3282477997683123952912850241139592253125000 : Int) = (5055519699518694949947925638086615258107681 : Int) * 1641238998841561976456425120569796126562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G025082P03LogArgument / pow2z (1 : Int)) = N3.frac (5055519699518694949947925638086615258107681) (3282477997683123952912850241139592253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3282477997683123952912850241139592253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3282477997683123952912850241139592253124999 rfl
  have hInt41 : (4 : Int) * 3282477997683123952912850241139592253125000 < (5055519699518694949947925638086615258107681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2036647107823589038192375949701476761823042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G025082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G025082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G025082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5055519699518694949947925638086615258107681 : Int) - (Nat.log2 1641238998841561976456425120569796126562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G025082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G025082P03LogDown_exact : rdn (q11EdgeS003G025082P03LogArgument / pow2z q11EdgeS003G025082P03LogK) = q11EdgeS003G025082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G025082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G025082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G025082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P03LogArgument = N3.frac (5055519699518694949947925638086615258107681) (1641238998841561976456425120569796126562500) := rfl
  have hInt10 : (1641238998841561976456425120569796126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6564955995366247905825700482279184506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5055519699518694949947925638086615258107681 : Int) * 1 * (6564955995366247905825700482279184506250000 : Int) = (5055519699518694949947925638086615258107681 : Int) * 1641238998841561976456425120569796126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P03LogArgument / pow2z q11EdgeS003G025082P03LogK) = N3.frac (5055519699518694949947925638086615258107681) (6564955995366247905825700482279184506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6564955995366247905825700482279184506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (846708294464 : Int) * 6564955995366247905825700482279184506250000 ≤ (5055519699518694949947925638086615258107681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3667436787744019758507235744503269398547456 rfl
  have hInt18 : (5055519699518694949947925638086615258107681 : Int) * 1099511627776 < ((846708294464 : Int)+1) * 6564955995366247905825700482279184506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2897519207622228147318464737775915107702543 rfl
  have hBridge19 : (rdn (q11EdgeS003G025082P03LogArgument / pow2z q11EdgeS003G025082P03LogK)) = N3.frac (846708294464) 1099511627776 := root129_rdn_cert (846708294464 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G025082P03LogDown = N3.frac (13229817101) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (846708294464 : Int) * 17179869184 = (13229817101 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G025082P03LogArgument / pow2z q11EdgeS003G025082P03LogK)) = q11EdgeS003G025082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G025082P03LogUp_exact : rup (q11EdgeS003G025082P03LogArgument / pow2z q11EdgeS003G025082P03LogK) = q11EdgeS003G025082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G025082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G025082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G025082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P03LogArgument = N3.frac (5055519699518694949947925638086615258107681) (1641238998841561976456425120569796126562500) := rfl
  have hInt10 : (1641238998841561976456425120569796126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6564955995366247905825700482279184506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5055519699518694949947925638086615258107681 : Int) * 1 * (6564955995366247905825700482279184506250000 : Int) = (5055519699518694949947925638086615258107681 : Int) * 1641238998841561976456425120569796126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P03LogArgument / pow2z q11EdgeS003G025082P03LogK) = N3.frac (5055519699518694949947925638086615258107681) (6564955995366247905825700482279184506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6564955995366247905825700482279184506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((846708294465 : Int)-1) * 6564955995366247905825700482279184506250000 < (5055519699518694949947925638086615258107681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3667436787744019758507235744503269398547455 rfl
  have hInt18 : (5055519699518694949947925638086615258107681 : Int) * 1099511627776 ≤ (846708294465 : Int) * 6564955995366247905825700482279184506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2897519207622228147318464737775915107702544 rfl
  have hBridge19 : (rup (q11EdgeS003G025082P03LogArgument / pow2z q11EdgeS003G025082P03LogK)) = N3.frac (846708294465) 1099511627776 := root129_rup_cert (846708294465 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G025082P03LogUp = N3.frac (846708294465) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (846708294465 : Int) * 1099511627776 = (846708294465 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G025082P03LogArgument / pow2z q11EdgeS003G025082P03LogK)) = q11EdgeS003G025082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G025082P03LogY_exact : logCoordinate q11EdgeS003G025082P03LogDown = q11EdgeS003G025082P03LogY := by
  have hBridge1 : q11EdgeS003G025082P03LogDown = N3.frac (13229817101) (17179869184) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((13229817101 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-3950052083 : Int) * 17179869184 * 1 := rfl
  have hBridge7 : (q11EdgeS003G025082P03LogDown - (1 : Rat)) = N3.frac (-3950052083) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((13229817101 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (30409686285 : Int) * 17179869184 * 1 := rfl
  have hBridge13 : (q11EdgeS003G025082P03LogDown + (1 : Rat)) = N3.frac (30409686285) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-3950052083 : Int) * 17179869184 * (30409686285 : Int) = (-3950052083 : Int) * 17179869184 * (30409686285 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G025082P03LogDown - (1 : Rat)) / (q11EdgeS003G025082P03LogDown + (1 : Rat))) = N3.frac (-3950052083) (30409686285) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G025082P03LogDown = ((q11EdgeS003G025082P03LogDown - (1 : Rat)) / (q11EdgeS003G025082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G025082P03LogDown = N3.frac (-3950052083) (30409686285) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G025082P03LogY = N3.frac (-3950052083) (30409686285) := rfl
  have hInt23 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-3950052083 : Int) * 30409686285 = (-3950052083 : Int) * 30409686285 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G025082P03LogDown = q11EdgeS003G025082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G025082P03LogH0 : Rat := ((5818730160548001402479572176978238059082109727528313534334997244779251599040975838290998094952078844823452 : Rat) / 5785855916649732046733793823105531413701125811734630548189095438042873893925986756391748673682654267578125)
def q11EdgeS003G025082P03LogH1 : Rat := ((2106930106338872646539761554181472717740109833484315388177143101729103271714378957943 : Rat) / 6256676992152227290618691752550350080945661962152027732019860765136224435504239453125)
def q11EdgeS003G025082P03LogH2 : Rat := ((1369687254315232221533736962453169509531435094855086834252262112 : Rat) / 6765810892642193801645629546759054893569149083213375771984328125)
def q11EdgeS003G025082P03LogH3 : Rat := ((1059102067639025020741925879340997832318383 : Rat) / 7316375304720542509751968229624717892283125)
def q11EdgeS003G025082P03LogH4 : Rat := ((127316857069123479796 : Rat) / 1130248802163698679275)
def q11EdgeS003G025082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G025082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G025082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G025082P03LogP1 : Rat := ((15602911458412638889 : Rat) / 924749019952117101225)
def q11EdgeS003G025082P03LogP2 : Rat := ((243450845979064421862559251176715154321 : Rat) / 855160749902401072568411870995096896500625)
def q11EdgeS003G025082P03LogP3 : Rat := ((3798541994286994782610382701685862624259600793966480989369 : Rat) / 790809065373762911880657998971837584962627814921043921400765625)
def q11EdgeS003G025082P03LogP4 : Rat := ((59268314407922147582320189280144486694562546774966609616170592908694844971041 : Rat) / 731299908173636956046340594453937022448194255316470773872451258262675583370625390625)
def q11EdgeS003G025082P03LogP5 : Rat := ((924758261996171373894338367320757822288947038121907032389793880981841694316504416356655595413449 : Rat) / 676268873374644005462391485817529645757274445527424349788335830420595649939401049448386208612258291015625)
def q11EdgeS003G025082P03LogP6 : Rat := ((14428921282361819503691245270775428373916650942294836579275956432236477624180465622395504200965319442045681091018161 : Rat) / 625378977877324422891739801800888200150164081224171870095816854984946937853989232683113011660835568189487226464644336181640625)
theorem q11EdgeS003G025082P03LogH6_exact : hsum (q11EdgeS003G025082P03LogY ^ 2) 6 0 = q11EdgeS003G025082P03LogH6 := by
  have hBridge1 : q11EdgeS003G025082P03LogY = N3.frac (-3950052083) (30409686285) := rfl
  have hInt2 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3950052083 : Int) * (-3950052083 : Int) * (924749019952117101225 : Int) = (15602911458412638889 : Int) * 30409686285 * 30409686285 := rfl
  have hBridge6 : (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogY) = N3.frac (15602911458412638889) (924749019952117101225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P03LogY ^ 2) = (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogY) := pow_two q11EdgeS003G025082P03LogY
  have hBridge8 : (q11EdgeS003G025082P03LogY ^ 2) = N3.frac (15602911458412638889) (924749019952117101225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G025082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G025082P03LogH5_exact : hsum (q11EdgeS003G025082P03LogY ^ 2) 5 1 = q11EdgeS003G025082P03LogH5 := by
  have hBridge1 : q11EdgeS003G025082P03LogY = N3.frac (-3950052083) (30409686285) := rfl
  have hInt2 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3950052083 : Int) * (-3950052083 : Int) * (924749019952117101225 : Int) = (15602911458412638889 : Int) * 30409686285 * 30409686285 := rfl
  have hBridge6 : (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogY) = N3.frac (15602911458412638889) (924749019952117101225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P03LogY ^ 2) = (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogY) := pow_two q11EdgeS003G025082P03LogY
  have hBridge8 : (q11EdgeS003G025082P03LogY ^ 2) = N3.frac (15602911458412638889) (924749019952117101225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15602911458412638889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 924749019952117101225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G025082P03LogY ^ 2) * q11EdgeS003G025082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G025082P03LogY ^ 2) * q11EdgeS003G025082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G025082P03LogY ^ 2) * q11EdgeS003G025082P03LogH6)) = q11EdgeS003G025082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P03LogY ^ 2) 5 0 q11EdgeS003G025082P03LogH6 q11EdgeS003G025082P03LogH5 q11EdgeS003G025082P03LogH6_exact hBridge32
theorem q11EdgeS003G025082P03LogH4_exact : hsum (q11EdgeS003G025082P03LogY ^ 2) 4 2 = q11EdgeS003G025082P03LogH4 := by
  have hBridge1 : q11EdgeS003G025082P03LogY = N3.frac (-3950052083) (30409686285) := rfl
  have hInt2 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3950052083 : Int) * (-3950052083 : Int) * (924749019952117101225 : Int) = (15602911458412638889 : Int) * 30409686285 * 30409686285 := rfl
  have hBridge6 : (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogY) = N3.frac (15602911458412638889) (924749019952117101225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P03LogY ^ 2) = (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogY) := pow_two q11EdgeS003G025082P03LogY
  have hBridge8 : (q11EdgeS003G025082P03LogY ^ 2) = N3.frac (15602911458412638889) (924749019952117101225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P03LogH4 = N3.frac (127316857069123479796) (1130248802163698679275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10172239219473288113475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15602911458412638889 : Int) * (1 : Int) * (10172239219473288113475 : Int) = (15602911458412638889 : Int) * 924749019952117101225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G025082P03LogY ^ 2) * q11EdgeS003G025082P03LogH5) = N3.frac (15602911458412638889) (10172239219473288113475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10172239219473288113475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1130248802163698679275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10172239219473288113475 + (15602911458412638889 : Int) * 9) * (1130248802163698679275 : Int) = (127316857069123479796 : Int) * 9 * 10172239219473288113475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G025082P03LogY ^ 2) * q11EdgeS003G025082P03LogH5)) = N3.frac (127316857069123479796) (1130248802163698679275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1130248802163698679275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1130248802163698679275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (127316857069123479796 : Int) * 1130248802163698679275 = (127316857069123479796 : Int) * 1130248802163698679275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G025082P03LogY ^ 2) * q11EdgeS003G025082P03LogH5)) = q11EdgeS003G025082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P03LogY ^ 2) 4 1 q11EdgeS003G025082P03LogH5 q11EdgeS003G025082P03LogH4 q11EdgeS003G025082P03LogH5_exact hBridge32
theorem q11EdgeS003G025082P03LogH3_exact : hsum (q11EdgeS003G025082P03LogY ^ 2) 3 3 = q11EdgeS003G025082P03LogH3 := by
  have hBridge1 : q11EdgeS003G025082P03LogY = N3.frac (-3950052083) (30409686285) := rfl
  have hInt2 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3950052083 : Int) * (-3950052083 : Int) * (924749019952117101225 : Int) = (15602911458412638889 : Int) * 30409686285 * 30409686285 := rfl
  have hBridge6 : (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogY) = N3.frac (15602911458412638889) (924749019952117101225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P03LogY ^ 2) = (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogY) := pow_two q11EdgeS003G025082P03LogY
  have hBridge8 : (q11EdgeS003G025082P03LogY ^ 2) = N3.frac (15602911458412638889) (924749019952117101225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P03LogH3 = N3.frac (1059102067639025020741925879340997832318383) (7316375304720542509751968229624717892283125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P03LogH4 = N3.frac (127316857069123479796) (1130248802163698679275) := rfl
  have hInt19 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1130248802163698679275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1045196472102934644250281175660673984611875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15602911458412638889 : Int) * (127316857069123479796 : Int) * (1045196472102934644250281175660673984611875 : Int) = (1986513648012910927377814811474835386644 : Int) * 924749019952117101225 * 1130248802163698679275 := rfl
  have hBridge23 : ((q11EdgeS003G025082P03LogY ^ 2) * q11EdgeS003G025082P03LogH4) = N3.frac (1986513648012910927377814811474835386644) (1045196472102934644250281175660673984611875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1045196472102934644250281175660673984611875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7316375304720542509751968229624717892283125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1045196472102934644250281175660673984611875 + (1986513648012910927377814811474835386644 : Int) * 7) * (7316375304720542509751968229624717892283125 : Int) = (1059102067639025020741925879340997832318383 : Int) * 7 * 1045196472102934644250281175660673984611875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G025082P03LogY ^ 2) * q11EdgeS003G025082P03LogH4)) = N3.frac (1059102067639025020741925879340997832318383) (7316375304720542509751968229624717892283125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7316375304720542509751968229624717892283125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7316375304720542509751968229624717892283125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1059102067639025020741925879340997832318383 : Int) * 7316375304720542509751968229624717892283125 = (1059102067639025020741925879340997832318383 : Int) * 7316375304720542509751968229624717892283125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G025082P03LogY ^ 2) * q11EdgeS003G025082P03LogH4)) = q11EdgeS003G025082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P03LogY ^ 2) 3 2 q11EdgeS003G025082P03LogH4 q11EdgeS003G025082P03LogH3 q11EdgeS003G025082P03LogH4_exact hBridge32
theorem q11EdgeS003G025082P03LogH2_exact : hsum (q11EdgeS003G025082P03LogY ^ 2) 2 4 = q11EdgeS003G025082P03LogH2 := by
  have hBridge1 : q11EdgeS003G025082P03LogY = N3.frac (-3950052083) (30409686285) := rfl
  have hInt2 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3950052083 : Int) * (-3950052083 : Int) * (924749019952117101225 : Int) = (15602911458412638889 : Int) * 30409686285 * 30409686285 := rfl
  have hBridge6 : (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogY) = N3.frac (15602911458412638889) (924749019952117101225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P03LogY ^ 2) = (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogY) := pow_two q11EdgeS003G025082P03LogY
  have hBridge8 : (q11EdgeS003G025082P03LogY ^ 2) = N3.frac (15602911458412638889) (924749019952117101225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P03LogH2 = N3.frac (1369687254315232221533736962453169509531435094855086834252262112) (6765810892642193801645629546759054893569149083213375771984328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P03LogH3 = N3.frac (1059102067639025020741925879340997832318383) (7316375304720542509751968229624717892283125) := rfl
  have hInt19 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7316375304720542509751968229624717892283125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6765810892642193801645629546759054893569149083213375771984328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15602911458412638889 : Int) * (1059102067639025020741925879340997832318383 : Int) * (6765810892642193801645629546759054893569149083213375771984328125 : Int) = (16525075786793461204611053101358530817605278212411679855396487 : Int) * 924749019952117101225 * 7316375304720542509751968229624717892283125 := rfl
  have hBridge23 : ((q11EdgeS003G025082P03LogY ^ 2) * q11EdgeS003G025082P03LogH3) = N3.frac (16525075786793461204611053101358530817605278212411679855396487) (6765810892642193801645629546759054893569149083213375771984328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6765810892642193801645629546759054893569149083213375771984328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6765810892642193801645629546759054893569149083213375771984328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6765810892642193801645629546759054893569149083213375771984328125 + (16525075786793461204611053101358530817605278212411679855396487 : Int) * 5) * (6765810892642193801645629546759054893569149083213375771984328125 : Int) = (1369687254315232221533736962453169509531435094855086834252262112 : Int) * 5 * 6765810892642193801645629546759054893569149083213375771984328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G025082P03LogY ^ 2) * q11EdgeS003G025082P03LogH3)) = N3.frac (1369687254315232221533736962453169509531435094855086834252262112) (6765810892642193801645629546759054893569149083213375771984328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6765810892642193801645629546759054893569149083213375771984328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6765810892642193801645629546759054893569149083213375771984328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1369687254315232221533736962453169509531435094855086834252262112 : Int) * 6765810892642193801645629546759054893569149083213375771984328125 = (1369687254315232221533736962453169509531435094855086834252262112 : Int) * 6765810892642193801645629546759054893569149083213375771984328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G025082P03LogY ^ 2) * q11EdgeS003G025082P03LogH3)) = q11EdgeS003G025082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P03LogY ^ 2) 2 3 q11EdgeS003G025082P03LogH3 q11EdgeS003G025082P03LogH2 q11EdgeS003G025082P03LogH3_exact hBridge32
theorem q11EdgeS003G025082P03LogH1_exact : hsum (q11EdgeS003G025082P03LogY ^ 2) 1 5 = q11EdgeS003G025082P03LogH1 := by
  have hBridge1 : q11EdgeS003G025082P03LogY = N3.frac (-3950052083) (30409686285) := rfl
  have hInt2 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3950052083 : Int) * (-3950052083 : Int) * (924749019952117101225 : Int) = (15602911458412638889 : Int) * 30409686285 * 30409686285 := rfl
  have hBridge6 : (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogY) = N3.frac (15602911458412638889) (924749019952117101225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P03LogY ^ 2) = (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogY) := pow_two q11EdgeS003G025082P03LogY
  have hBridge8 : (q11EdgeS003G025082P03LogY ^ 2) = N3.frac (15602911458412638889) (924749019952117101225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P03LogH1 = N3.frac (2106930106338872646539761554181472717740109833484315388177143101729103271714378957943) (6256676992152227290618691752550350080945661962152027732019860765136224435504239453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P03LogH2 = N3.frac (1369687254315232221533736962453169509531435094855086834252262112) (6765810892642193801645629546759054893569149083213375771984328125) := rfl
  have hInt19 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6765810892642193801645629546759054893569149083213375771984328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6256676992152227290618691752550350080945661962152027732019860765136224435504239453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15602911458412638889 : Int) * (1369687254315232221533736962453169509531435094855086834252262112 : Int) * (6256676992152227290618691752550350080945661962152027732019860765136224435504239453125 : Int) = (21371108954796883000197636664689357424889179433639477503856180017028459879632473568 : Int) * 924749019952117101225 * 6765810892642193801645629546759054893569149083213375771984328125 := rfl
  have hBridge23 : ((q11EdgeS003G025082P03LogY ^ 2) * q11EdgeS003G025082P03LogH2) = N3.frac (21371108954796883000197636664689357424889179433639477503856180017028459879632473568) (6256676992152227290618691752550350080945661962152027732019860765136224435504239453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6256676992152227290618691752550350080945661962152027732019860765136224435504239453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6256676992152227290618691752550350080945661962152027732019860765136224435504239453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6256676992152227290618691752550350080945661962152027732019860765136224435504239453125 + (21371108954796883000197636664689357424889179433639477503856180017028459879632473568 : Int) * 3) * (6256676992152227290618691752550350080945661962152027732019860765136224435504239453125 : Int) = (2106930106338872646539761554181472717740109833484315388177143101729103271714378957943 : Int) * 3 * 6256676992152227290618691752550350080945661962152027732019860765136224435504239453125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G025082P03LogY ^ 2) * q11EdgeS003G025082P03LogH2)) = N3.frac (2106930106338872646539761554181472717740109833484315388177143101729103271714378957943) (6256676992152227290618691752550350080945661962152027732019860765136224435504239453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6256676992152227290618691752550350080945661962152027732019860765136224435504239453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6256676992152227290618691752550350080945661962152027732019860765136224435504239453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2106930106338872646539761554181472717740109833484315388177143101729103271714378957943 : Int) * 6256676992152227290618691752550350080945661962152027732019860765136224435504239453125 = (2106930106338872646539761554181472717740109833484315388177143101729103271714378957943 : Int) * 6256676992152227290618691752550350080945661962152027732019860765136224435504239453125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G025082P03LogY ^ 2) * q11EdgeS003G025082P03LogH2)) = q11EdgeS003G025082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P03LogY ^ 2) 1 4 q11EdgeS003G025082P03LogH2 q11EdgeS003G025082P03LogH1 q11EdgeS003G025082P03LogH2_exact hBridge32
theorem q11EdgeS003G025082P03LogH0_exact : hsum (q11EdgeS003G025082P03LogY ^ 2) 0 6 = q11EdgeS003G025082P03LogH0 := by
  have hBridge1 : q11EdgeS003G025082P03LogY = N3.frac (-3950052083) (30409686285) := rfl
  have hInt2 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3950052083 : Int) * (-3950052083 : Int) * (924749019952117101225 : Int) = (15602911458412638889 : Int) * 30409686285 * 30409686285 := rfl
  have hBridge6 : (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogY) = N3.frac (15602911458412638889) (924749019952117101225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P03LogY ^ 2) = (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogY) := pow_two q11EdgeS003G025082P03LogY
  have hBridge8 : (q11EdgeS003G025082P03LogY ^ 2) = N3.frac (15602911458412638889) (924749019952117101225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P03LogH0 = N3.frac (5818730160548001402479572176978238059082109727528313534334997244779251599040975838290998094952078844823452) (5785855916649732046733793823105531413701125811734630548189095438042873893925986756391748673682654267578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P03LogH1 = N3.frac (2106930106338872646539761554181472717740109833484315388177143101729103271714378957943) (6256676992152227290618691752550350080945661962152027732019860765136224435504239453125) := rfl
  have hInt19 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6256676992152227290618691752550350080945661962152027732019860765136224435504239453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5785855916649732046733793823105531413701125811734630548189095438042873893925986756391748673682654267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15602911458412638889 : Int) * (2106930106338872646539761554181472717740109833484315388177143101729103271714378957943 : Int) * (5785855916649732046733793823105531413701125811734630548189095438042873893925986756391748673682654267578125 : Int) = (32874243898269355745778353872706645380983915793682986145901806736377705114989081899249421269424577245327 : Int) * 924749019952117101225 * 6256676992152227290618691752550350080945661962152027732019860765136224435504239453125 := rfl
  have hBridge23 : ((q11EdgeS003G025082P03LogY ^ 2) * q11EdgeS003G025082P03LogH1) = N3.frac (32874243898269355745778353872706645380983915793682986145901806736377705114989081899249421269424577245327) (5785855916649732046733793823105531413701125811734630548189095438042873893925986756391748673682654267578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5785855916649732046733793823105531413701125811734630548189095438042873893925986756391748673682654267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5785855916649732046733793823105531413701125811734630548189095438042873893925986756391748673682654267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5785855916649732046733793823105531413701125811734630548189095438042873893925986756391748673682654267578125 + (32874243898269355745778353872706645380983915793682986145901806736377705114989081899249421269424577245327 : Int) * 1) * (5785855916649732046733793823105531413701125811734630548189095438042873893925986756391748673682654267578125 : Int) = (5818730160548001402479572176978238059082109727528313534334997244779251599040975838290998094952078844823452 : Int) * 1 * 5785855916649732046733793823105531413701125811734630548189095438042873893925986756391748673682654267578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G025082P03LogY ^ 2) * q11EdgeS003G025082P03LogH1)) = N3.frac (5818730160548001402479572176978238059082109727528313534334997244779251599040975838290998094952078844823452) (5785855916649732046733793823105531413701125811734630548189095438042873893925986756391748673682654267578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5785855916649732046733793823105531413701125811734630548189095438042873893925986756391748673682654267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5785855916649732046733793823105531413701125811734630548189095438042873893925986756391748673682654267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5818730160548001402479572176978238059082109727528313534334997244779251599040975838290998094952078844823452 : Int) * 5785855916649732046733793823105531413701125811734630548189095438042873893925986756391748673682654267578125 = (5818730160548001402479572176978238059082109727528313534334997244779251599040975838290998094952078844823452 : Int) * 5785855916649732046733793823105531413701125811734630548189095438042873893925986756391748673682654267578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G025082P03LogY ^ 2) * q11EdgeS003G025082P03LogH1)) = q11EdgeS003G025082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P03LogY ^ 2) 0 5 q11EdgeS003G025082P03LogH1 q11EdgeS003G025082P03LogH0 q11EdgeS003G025082P03LogH1_exact hBridge32
theorem q11EdgeS003G025082P03LogP0_exact : (q11EdgeS003G025082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G025082P03LogP0 := by
  have hBridge1 : q11EdgeS003G025082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G025082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G025082P03LogP1_exact : (q11EdgeS003G025082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G025082P03LogP1 := by
  have hBridge1 : q11EdgeS003G025082P03LogP1 = N3.frac (15602911458412638889) (924749019952117101225) := rfl
  have hBridge2 : q11EdgeS003G025082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G025082P03LogY = N3.frac (-3950052083) (30409686285) := rfl
  have hInt4 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3950052083 : Int) * (-3950052083 : Int) * (924749019952117101225 : Int) = (15602911458412638889 : Int) * 30409686285 * 30409686285 := rfl
  have hBridge8 : (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogY) = N3.frac (15602911458412638889) (924749019952117101225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P03LogY ^ 2) = (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogY) := pow_two q11EdgeS003G025082P03LogY
  have hBridge10 : (q11EdgeS003G025082P03LogY ^ 2) = N3.frac (15602911458412638889) (924749019952117101225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (15602911458412638889 : Int) * (924749019952117101225 : Int) = (15602911458412638889 : Int) * 1 * 924749019952117101225 := rfl
  have hBridge15 : (q11EdgeS003G025082P03LogP0 * (q11EdgeS003G025082P03LogY ^ 2)) = N3.frac (15602911458412638889) (924749019952117101225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15602911458412638889 : Int) * 924749019952117101225 = (15602911458412638889 : Int) * 924749019952117101225 := rfl
  have hBridge19 : (q11EdgeS003G025082P03LogP0 * (q11EdgeS003G025082P03LogY ^ 2)) = q11EdgeS003G025082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P03LogY ^ 2) 0 q11EdgeS003G025082P03LogP0 q11EdgeS003G025082P03LogP1 q11EdgeS003G025082P03LogP0_exact hBridge19
theorem q11EdgeS003G025082P03LogP2_exact : (q11EdgeS003G025082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G025082P03LogP2 := by
  have hBridge1 : q11EdgeS003G025082P03LogP2 = N3.frac (243450845979064421862559251176715154321) (855160749902401072568411870995096896500625) := rfl
  have hBridge2 : q11EdgeS003G025082P03LogP1 = N3.frac (15602911458412638889) (924749019952117101225) := rfl
  have hBridge3 : q11EdgeS003G025082P03LogY = N3.frac (-3950052083) (30409686285) := rfl
  have hInt4 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3950052083 : Int) * (-3950052083 : Int) * (924749019952117101225 : Int) = (15602911458412638889 : Int) * 30409686285 * 30409686285 := rfl
  have hBridge8 : (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogY) = N3.frac (15602911458412638889) (924749019952117101225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P03LogY ^ 2) = (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogY) := pow_two q11EdgeS003G025082P03LogY
  have hBridge10 : (q11EdgeS003G025082P03LogY ^ 2) = N3.frac (15602911458412638889) (924749019952117101225) := hBridge9.trans hBridge8
  have hInt11 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (855160749902401072568411870995096896500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15602911458412638889 : Int) * (15602911458412638889 : Int) * (855160749902401072568411870995096896500625 : Int) = (243450845979064421862559251176715154321 : Int) * 924749019952117101225 * 924749019952117101225 := rfl
  have hBridge15 : (q11EdgeS003G025082P03LogP1 * (q11EdgeS003G025082P03LogY ^ 2)) = N3.frac (243450845979064421862559251176715154321) (855160749902401072568411870995096896500625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (855160749902401072568411870995096896500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (855160749902401072568411870995096896500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (243450845979064421862559251176715154321 : Int) * 855160749902401072568411870995096896500625 = (243450845979064421862559251176715154321 : Int) * 855160749902401072568411870995096896500625 := rfl
  have hBridge19 : (q11EdgeS003G025082P03LogP1 * (q11EdgeS003G025082P03LogY ^ 2)) = q11EdgeS003G025082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P03LogY ^ 2) 1 q11EdgeS003G025082P03LogP1 q11EdgeS003G025082P03LogP2 q11EdgeS003G025082P03LogP1_exact hBridge19
theorem q11EdgeS003G025082P03LogP3_exact : (q11EdgeS003G025082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G025082P03LogP3 := by
  have hBridge1 : q11EdgeS003G025082P03LogP3 = N3.frac (3798541994286994782610382701685862624259600793966480989369) (790809065373762911880657998971837584962627814921043921400765625) := rfl
  have hBridge2 : q11EdgeS003G025082P03LogP2 = N3.frac (243450845979064421862559251176715154321) (855160749902401072568411870995096896500625) := rfl
  have hBridge3 : q11EdgeS003G025082P03LogY = N3.frac (-3950052083) (30409686285) := rfl
  have hInt4 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3950052083 : Int) * (-3950052083 : Int) * (924749019952117101225 : Int) = (15602911458412638889 : Int) * 30409686285 * 30409686285 := rfl
  have hBridge8 : (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogY) = N3.frac (15602911458412638889) (924749019952117101225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P03LogY ^ 2) = (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogY) := pow_two q11EdgeS003G025082P03LogY
  have hBridge10 : (q11EdgeS003G025082P03LogY ^ 2) = N3.frac (15602911458412638889) (924749019952117101225) := hBridge9.trans hBridge8
  have hInt11 : (855160749902401072568411870995096896500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (790809065373762911880657998971837584962627814921043921400765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (243450845979064421862559251176715154321 : Int) * (15602911458412638889 : Int) * (790809065373762911880657998971837584962627814921043921400765625 : Int) = (3798541994286994782610382701685862624259600793966480989369 : Int) * 855160749902401072568411870995096896500625 * 924749019952117101225 := rfl
  have hBridge15 : (q11EdgeS003G025082P03LogP2 * (q11EdgeS003G025082P03LogY ^ 2)) = N3.frac (3798541994286994782610382701685862624259600793966480989369) (790809065373762911880657998971837584962627814921043921400765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (790809065373762911880657998971837584962627814921043921400765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (790809065373762911880657998971837584962627814921043921400765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3798541994286994782610382701685862624259600793966480989369 : Int) * 790809065373762911880657998971837584962627814921043921400765625 = (3798541994286994782610382701685862624259600793966480989369 : Int) * 790809065373762911880657998971837584962627814921043921400765625 := rfl
  have hBridge19 : (q11EdgeS003G025082P03LogP2 * (q11EdgeS003G025082P03LogY ^ 2)) = q11EdgeS003G025082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P03LogY ^ 2) 2 q11EdgeS003G025082P03LogP2 q11EdgeS003G025082P03LogP3 q11EdgeS003G025082P03LogP2_exact hBridge19
theorem q11EdgeS003G025082P03LogP4_exact : (q11EdgeS003G025082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G025082P03LogP4 := by
  have hBridge1 : q11EdgeS003G025082P03LogP4 = N3.frac (59268314407922147582320189280144486694562546774966609616170592908694844971041) (731299908173636956046340594453937022448194255316470773872451258262675583370625390625) := rfl
  have hBridge2 : q11EdgeS003G025082P03LogP3 = N3.frac (3798541994286994782610382701685862624259600793966480989369) (790809065373762911880657998971837584962627814921043921400765625) := rfl
  have hBridge3 : q11EdgeS003G025082P03LogY = N3.frac (-3950052083) (30409686285) := rfl
  have hInt4 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3950052083 : Int) * (-3950052083 : Int) * (924749019952117101225 : Int) = (15602911458412638889 : Int) * 30409686285 * 30409686285 := rfl
  have hBridge8 : (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogY) = N3.frac (15602911458412638889) (924749019952117101225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P03LogY ^ 2) = (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogY) := pow_two q11EdgeS003G025082P03LogY
  have hBridge10 : (q11EdgeS003G025082P03LogY ^ 2) = N3.frac (15602911458412638889) (924749019952117101225) := hBridge9.trans hBridge8
  have hInt11 : (790809065373762911880657998971837584962627814921043921400765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (731299908173636956046340594453937022448194255316470773872451258262675583370625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3798541994286994782610382701685862624259600793966480989369 : Int) * (15602911458412638889 : Int) * (731299908173636956046340594453937022448194255316470773872451258262675583370625390625 : Int) = (59268314407922147582320189280144486694562546774966609616170592908694844971041 : Int) * 790809065373762911880657998971837584962627814921043921400765625 * 924749019952117101225 := rfl
  have hBridge15 : (q11EdgeS003G025082P03LogP3 * (q11EdgeS003G025082P03LogY ^ 2)) = N3.frac (59268314407922147582320189280144486694562546774966609616170592908694844971041) (731299908173636956046340594453937022448194255316470773872451258262675583370625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (731299908173636956046340594453937022448194255316470773872451258262675583370625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (731299908173636956046340594453937022448194255316470773872451258262675583370625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59268314407922147582320189280144486694562546774966609616170592908694844971041 : Int) * 731299908173636956046340594453937022448194255316470773872451258262675583370625390625 = (59268314407922147582320189280144486694562546774966609616170592908694844971041 : Int) * 731299908173636956046340594453937022448194255316470773872451258262675583370625390625 := rfl
  have hBridge19 : (q11EdgeS003G025082P03LogP3 * (q11EdgeS003G025082P03LogY ^ 2)) = q11EdgeS003G025082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P03LogY ^ 2) 3 q11EdgeS003G025082P03LogP3 q11EdgeS003G025082P03LogP4 q11EdgeS003G025082P03LogP3_exact hBridge19
theorem q11EdgeS003G025082P03LogP5_exact : (q11EdgeS003G025082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G025082P03LogP5 := by
  have hBridge1 : q11EdgeS003G025082P03LogP5 = N3.frac (924758261996171373894338367320757822288947038121907032389793880981841694316504416356655595413449) (676268873374644005462391485817529645757274445527424349788335830420595649939401049448386208612258291015625) := rfl
  have hBridge2 : q11EdgeS003G025082P03LogP4 = N3.frac (59268314407922147582320189280144486694562546774966609616170592908694844971041) (731299908173636956046340594453937022448194255316470773872451258262675583370625390625) := rfl
  have hBridge3 : q11EdgeS003G025082P03LogY = N3.frac (-3950052083) (30409686285) := rfl
  have hInt4 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3950052083 : Int) * (-3950052083 : Int) * (924749019952117101225 : Int) = (15602911458412638889 : Int) * 30409686285 * 30409686285 := rfl
  have hBridge8 : (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogY) = N3.frac (15602911458412638889) (924749019952117101225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P03LogY ^ 2) = (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogY) := pow_two q11EdgeS003G025082P03LogY
  have hBridge10 : (q11EdgeS003G025082P03LogY ^ 2) = N3.frac (15602911458412638889) (924749019952117101225) := hBridge9.trans hBridge8
  have hInt11 : (731299908173636956046340594453937022448194255316470773872451258262675583370625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (676268873374644005462391485817529645757274445527424349788335830420595649939401049448386208612258291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59268314407922147582320189280144486694562546774966609616170592908694844971041 : Int) * (15602911458412638889 : Int) * (676268873374644005462391485817529645757274445527424349788335830420595649939401049448386208612258291015625 : Int) = (924758261996171373894338367320757822288947038121907032389793880981841694316504416356655595413449 : Int) * 731299908173636956046340594453937022448194255316470773872451258262675583370625390625 * 924749019952117101225 := rfl
  have hBridge15 : (q11EdgeS003G025082P03LogP4 * (q11EdgeS003G025082P03LogY ^ 2)) = N3.frac (924758261996171373894338367320757822288947038121907032389793880981841694316504416356655595413449) (676268873374644005462391485817529645757274445527424349788335830420595649939401049448386208612258291015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (676268873374644005462391485817529645757274445527424349788335830420595649939401049448386208612258291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (676268873374644005462391485817529645757274445527424349788335830420595649939401049448386208612258291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (924758261996171373894338367320757822288947038121907032389793880981841694316504416356655595413449 : Int) * 676268873374644005462391485817529645757274445527424349788335830420595649939401049448386208612258291015625 = (924758261996171373894338367320757822288947038121907032389793880981841694316504416356655595413449 : Int) * 676268873374644005462391485817529645757274445527424349788335830420595649939401049448386208612258291015625 := rfl
  have hBridge19 : (q11EdgeS003G025082P03LogP4 * (q11EdgeS003G025082P03LogY ^ 2)) = q11EdgeS003G025082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P03LogY ^ 2) 4 q11EdgeS003G025082P03LogP4 q11EdgeS003G025082P03LogP5 q11EdgeS003G025082P03LogP4_exact hBridge19
theorem q11EdgeS003G025082P03LogP6_exact : (q11EdgeS003G025082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G025082P03LogP6 := by
  have hBridge1 : q11EdgeS003G025082P03LogP6 = N3.frac (14428921282361819503691245270775428373916650942294836579275956432236477624180465622395504200965319442045681091018161) (625378977877324422891739801800888200150164081224171870095816854984946937853989232683113011660835568189487226464644336181640625) := rfl
  have hBridge2 : q11EdgeS003G025082P03LogP5 = N3.frac (924758261996171373894338367320757822288947038121907032389793880981841694316504416356655595413449) (676268873374644005462391485817529645757274445527424349788335830420595649939401049448386208612258291015625) := rfl
  have hBridge3 : q11EdgeS003G025082P03LogY = N3.frac (-3950052083) (30409686285) := rfl
  have hInt4 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3950052083 : Int) * (-3950052083 : Int) * (924749019952117101225 : Int) = (15602911458412638889 : Int) * 30409686285 * 30409686285 := rfl
  have hBridge8 : (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogY) = N3.frac (15602911458412638889) (924749019952117101225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P03LogY ^ 2) = (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogY) := pow_two q11EdgeS003G025082P03LogY
  have hBridge10 : (q11EdgeS003G025082P03LogY ^ 2) = N3.frac (15602911458412638889) (924749019952117101225) := hBridge9.trans hBridge8
  have hInt11 : (676268873374644005462391485817529645757274445527424349788335830420595649939401049448386208612258291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (625378977877324422891739801800888200150164081224171870095816854984946937853989232683113011660835568189487226464644336181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (924758261996171373894338367320757822288947038121907032389793880981841694316504416356655595413449 : Int) * (15602911458412638889 : Int) * (625378977877324422891739801800888200150164081224171870095816854984946937853989232683113011660835568189487226464644336181640625 : Int) = (14428921282361819503691245270775428373916650942294836579275956432236477624180465622395504200965319442045681091018161 : Int) * 676268873374644005462391485817529645757274445527424349788335830420595649939401049448386208612258291015625 * 924749019952117101225 := rfl
  have hBridge15 : (q11EdgeS003G025082P03LogP5 * (q11EdgeS003G025082P03LogY ^ 2)) = N3.frac (14428921282361819503691245270775428373916650942294836579275956432236477624180465622395504200965319442045681091018161) (625378977877324422891739801800888200150164081224171870095816854984946937853989232683113011660835568189487226464644336181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (625378977877324422891739801800888200150164081224171870095816854984946937853989232683113011660835568189487226464644336181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (625378977877324422891739801800888200150164081224171870095816854984946937853989232683113011660835568189487226464644336181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14428921282361819503691245270775428373916650942294836579275956432236477624180465622395504200965319442045681091018161 : Int) * 625378977877324422891739801800888200150164081224171870095816854984946937853989232683113011660835568189487226464644336181640625 = (14428921282361819503691245270775428373916650942294836579275956432236477624180465622395504200965319442045681091018161 : Int) * 625378977877324422891739801800888200150164081224171870095816854984946937853989232683113011660835568189487226464644336181640625 := rfl
  have hBridge19 : (q11EdgeS003G025082P03LogP5 * (q11EdgeS003G025082P03LogY ^ 2)) = q11EdgeS003G025082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P03LogY ^ 2) 5 q11EdgeS003G025082P03LogP5 q11EdgeS003G025082P03LogP6 q11EdgeS003G025082P03LogP5_exact hBridge19
def q11EdgeS003G025082P03LogPositive : QI := ⟨((618491350359 : Rat) / 549755813888), ((618491350367 : Rat) / 549755813888)⟩
theorem q11EdgeS003G025082P03LogPositive_exact : logPos q11EdgeS003G025082P03LogArgument q11EdgeS003G025082P03LogK = q11EdgeS003G025082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G025082P03LogArgument q11EdgeS003G025082P03LogK q11EdgeS003G025082P03LogDown q11EdgeS003G025082P03LogUp q11EdgeS003G025082P03LogY q11EdgeS003G025082P03LogH0 q11EdgeS003G025082P03LogP6 q11EdgeS003G025082P03LogPositive
    q11EdgeS003G025082P03LogDown_exact q11EdgeS003G025082P03LogUp_exact q11EdgeS003G025082P03LogY_exact q11EdgeS003G025082P03LogH0_exact q11EdgeS003G025082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P03LogDown = N3.frac (13229817101) (17179869184) := rfl
  have hBridge5 : q11EdgeS003G025082P03LogUp = N3.frac (846708294465) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G025082P03LogY = N3.frac (-3950052083) (30409686285) := rfl
  have hBridge7 : q11EdgeS003G025082P03LogH0 = N3.frac (5818730160548001402479572176978238059082109727528313534334997244779251599040975838290998094952078844823452) (5785855916649732046733793823105531413701125811734630548189095438042873893925986756391748673682654267578125) := rfl
  have hBridge8 : q11EdgeS003G025082P03LogP6 = N3.frac (14428921282361819503691245270775428373916650942294836579275956432236477624180465622395504200965319442045681091018161) (625378977877324422891739801800888200150164081224171870095816854984946937853989232683113011660835568189487226464644336181640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt11 : (0 : Int) * 17179869184 < (13229817101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13229817100 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G025082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (30409686285 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30409686284 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-3950052083 : Int) * 1 < (0 : Int) * 30409686285 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3950052082 rfl
  have hBridge16 : q11EdgeS003G025082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G025082P03LogY) = N3.frac (3950052083) (30409686285) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-3950052083) (30409686285))
  have hInt18 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5785855916649732046733793823105531413701125811734630548189095438042873893925986756391748673682654267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (175946063315529459770485629068509994738863786686166086640807967128808449494105624270937795729254351923167227978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-3950052083 : Int) * (5818730160548001402479572176978238059082109727528313534334997244779251599040975838290998094952078844823452 : Int) * (175946063315529459770485629068509994738863786686166086640807967128808449494105624270937795729254351923167227978515625 : Int) = (-22984287191087557361351355442621733890947164597257777317777047886539543653972887412394028185114490826175110339850516 : Int) * 30409686285 * 5785855916649732046733793823105531413701125811734630548189095438042873893925986756391748673682654267578125 := rfl
  have hBridge22 : (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogH0) = N3.frac (-22984287191087557361351355442621733890947164597257777317777047886539543653972887412394028185114490826175110339850516) (175946063315529459770485629068509994738863786686166086640807967128808449494105624270937795729254351923167227978515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (175946063315529459770485629068509994738863786686166086640807967128808449494105624270937795729254351923167227978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175946063315529459770485629068509994738863786686166086640807967128808449494105624270937795729254351923167227978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-22984287191087557361351355442621733890947164597257777317777047886539543653972887412394028185114490826175110339850516 : Int) * (175946063315529459770485629068509994738863786686166086640807967128808449494105624270937795729254351923167227978515625 : Int) = (-45968574382175114722702710885243467781894329194515554635554095773079087307945774824788056370228981652350220679701032 : Int) * 1 * 175946063315529459770485629068509994738863786686166086640807967128808449494105624270937795729254351923167227978515625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogH0)) = N3.frac (-45968574382175114722702710885243467781894329194515554635554095773079087307945774824788056370228981652350220679701032) (175946063315529459770485629068509994738863786686166086640807967128808449494105624270937795729254351923167227978515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (625378977877324422891739801800888200150164081224171870095816854984946937853989232683113011660835568189487226464644336181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19017578526483390915306479890613088200924779601302325328535563450907574777511203701661335501807556449612031991804583907385766182861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3950052083 : Int) * (14428921282361819503691245270775428373916650942294836579275956432236477624180465622395504200965319442045681091018161 : Int) * (19017578526483390915306479890613088200924779601302325328535563450907574777511203701661335501807556449612031991804583907385766182861328125 : Int) = (56994990566836336290225629570690379873606769922995632030113586336972946787976939399653252818858310672812940374729999448879363 : Int) * 30409686285 * 625378977877324422891739801800888200150164081224171870095816854984946937853989232683113011660835568189487226464644336181640625 := rfl
  have hBridge32 : ((-q11EdgeS003G025082P03LogY) * q11EdgeS003G025082P03LogP6) = N3.frac (56994990566836336290225629570690379873606769922995632030113586336972946787976939399653252818858310672812940374729999448879363) (19017578526483390915306479890613088200924779601302325328535563450907574777511203701661335501807556449612031991804583907385766182861328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (30409686285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-3950052083 : Int) * (-3950052083 : Int) * (924749019952117101225 : Int) = (15602911458412638889 : Int) * 30409686285 * 30409686285 := rfl
  have hBridge37 : (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogY) = N3.frac (15602911458412638889) (924749019952117101225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G025082P03LogY ^ 2) = (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogY) := pow_two q11EdgeS003G025082P03LogY
  have hBridge39 : (q11EdgeS003G025082P03LogY ^ 2) = N3.frac (15602911458412638889) (924749019952117101225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 924749019952117101225 - (15602911458412638889 : Int) * 1) * (924749019952117101225 : Int) = (909146108493704462336 : Int) * 1 * 924749019952117101225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G025082P03LogY ^ 2)) = N3.frac (909146108493704462336) (924749019952117101225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19017578526483390915306479890613088200924779601302325328535563450907574777511203701661335501807556449612031991804583907385766182861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (924749019952117101225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (18696702713154608676507530071876793361446721132747629178761608082892322554900105326570025537182445844366244866624471787215257600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (909146108493704462336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (56994990566836336290225629570690379873606769922995632030113586336972946787976939399653252818858310672812940374729999448879363 : Int) * 924749019952117101225 * (18696702713154608676507530071876793361446721132747629178761608082892322554900105326570025537182445844366244866624471787215257600000000000 : Int) = (56994990566836336290225629570690379873606769922995632030113586336972946787976939399653252818858310672812940374729999448879363 : Int) * 19017578526483390915306479890613088200924779601302325328535563450907574777511203701661335501807556449612031991804583907385766182861328125 * (909146108493704462336 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G025082P03LogY) * q11EdgeS003G025082P03LogP6) / ((1 : Rat) - (q11EdgeS003G025082P03LogY ^ 2))) = N3.frac (56994990566836336290225629570690379873606769922995632030113586336972946787976939399653252818858310672812940374729999448879363) (18696702713154608676507530071876793361446721132747629178761608082892322554900105326570025537182445844366244866624471787215257600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (18696702713154608676507530071876793361446721132747629178761608082892322554900105326570025537182445844366244866624471787215257600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9348351356577304338253765035938396680723360566373814589380804041446161277450052663285012768591222922183122433312235893607628800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (56994990566836336290225629570690379873606769922995632030113586336972946787976939399653252818858310672812940374729999448879363 : Int) * (9348351356577304338253765035938396680723360566373814589380804041446161277450052663285012768591222922183122433312235893607628800000000000 : Int) = (56994990566836336290225629570690379873606769922995632030113586336972946787976939399653252818858310672812940374729999448879363 : Int) * 1 * 18696702713154608676507530071876793361446721132747629178761608082892322554900105326570025537182445844366244866624471787215257600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G025082P03LogY) * q11EdgeS003G025082P03LogP6) / ((1 : Rat) - (q11EdgeS003G025082P03LogY ^ 2)))) = N3.frac (56994990566836336290225629570690379873606769922995632030113586336972946787976939399653252818858310672812940374729999448879363) (9348351356577304338253765035938396680723360566373814589380804041446161277450052663285012768591222922183122433312235893607628800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G025082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G025082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G025082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G025082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((846708294465 : Int) * 17179869184 - (13229817101 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge71 : (q11EdgeS003G025082P03LogUp - q11EdgeS003G025082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (846708294464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13229817101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 17179869184 * (846708294464 : Int) = (1 : Int) * 1099511627776 * (13229817101 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G025082P03LogUp - q11EdgeS003G025082P03LogDown) / q11EdgeS003G025082P03LogDown) = N3.frac (1) (846708294464) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (175946063315529459770485629068509994738863786686166086640807967128808449494105624270937795729254351923167227978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9348351356577304338253765035938396680723360566373814589380804041446161277450052663285012768591222922183122433312235893607628800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (143964610891290486809107981553451308883139752722156744676464382238270883672730811014589196636304833001620085473008432761557483520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-45968574382175114722702710885243467781894329194515554635554095773079087307945774824788056370228981652350220679701032 : Int) * 9348351356577304338253765035938396680723360566373814589380804041446161277450052663285012768591222922183122433312235893607628800000000000 - (56994990566836336290225629570690379873606769922995632030113586336972946787976939399653252818858310672812940374729999448879363 : Int) * 175946063315529459770485629068509994738863786686166086640807967128808449494105624270937795729254351923167227978515625) * (143964610891290486809107981553451308883139752722156744676464382238270883672730811014589196636304833001620085473008432761557483520000000000 : Int) = (-37612935462179833236601851093734928374419894651016327034443081744464002846360967128152717281708538035520792179354033457814424217018639867 : Int) * 175946063315529459770485629068509994738863786686166086640807967128808449494105624270937795729254351923167227978515625 * 9348351356577304338253765035938396680723360566373814589380804041446161277450052663285012768591222922183122433312235893607628800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082P03LogY) * q11EdgeS003G025082P03LogP6) / ((1 : Rat) - (q11EdgeS003G025082P03LogY ^ 2))))) = N3.frac (-37612935462179833236601851093734928374419894651016327034443081744464002846360967128152717281708538035520792179354033457814424217018639867) (143964610891290486809107981553451308883139752722156744676464382238270883672730811014589196636304833001620085473008432761557483520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G025082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (143964610891290486809107981553451308883139752722156744676464382238270883672730811014589196636304833001620085473008432761557483520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7029522016176293301225975661789614691559558238386559798655487413978070491832559131571738117007071923907230735986739880935424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-37612935462179833236601851093734928374419894651016327034443081744464002846360967128152717281708538035520792179354033457814424217018639867 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 143964610891290486809107981553451308883139752722156744676464382238270883672730811014589196636304833001620085473008432761557483520000000000) * (7029522016176293301225975661789614691559558238386559798655487413978070491832559131571738117007071923907230735986739880935424000000000000000000000 : Int) = (7908417618029070260242297848550181208706928056305218467354559030869518138737233395213705977048770606381315128703360954926920281815986187396316241 : Int) * 143964610891290486809107981553451308883139752722156744676464382238270883672730811014589196636304833001620085473008432761557483520000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082P03LogY) * q11EdgeS003G025082P03LogP6) / ((1 : Rat) - (q11EdgeS003G025082P03LogY ^ 2))))) + ((q11EdgeS003G025082P03LogK : Rat) * L2.lo)) = N3.frac (7908417618029070260242297848550181208706928056305218467354559030869518138737233395213705977048770606381315128703360954926920281815986187396316241) (7029522016176293301225975661789614691559558238386559798655487413978070491832559131571738117007071923907230735986739880935424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (175946063315529459770485629068509994738863786686166086640807967128808449494105624270937795729254351923167227978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9348351356577304338253765035938396680723360566373814589380804041446161277450052663285012768591222922183122433312235893607628800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (719823054456452434045539907767256544415698763610783723382321911191354418363654055072945983181524165008100427365042163807787417600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-45968574382175114722702710885243467781894329194515554635554095773079087307945774824788056370228981652350220679701032 : Int) * 9348351356577304338253765035938396680723360566373814589380804041446161277450052663285012768591222922183122433312235893607628800000000000 + (56994990566836336290225629570690379873606769922995632030113586336972946787976939399653252818858310672812940374729999448879363 : Int) * 175946063315529459770485629068509994738863786686166086640807967128808449494105624270937795729254351923167227978515625) * (719823054456452434045539907767256544415698763610783723382321911191354418363654055072945983181524165008100427365042163807787417600000000000 : Int) = (-188064677302121937635716459679979894918213154754546192604074081389682521935911001835415137740996089243499781053156974471363701169965777433 : Int) * 175946063315529459770485629068509994738863786686166086640807967128808449494105624270937795729254351923167227978515625 * 9348351356577304338253765035938396680723360566373814589380804041446161277450052663285012768591222922183122433312235893607628800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082P03LogY) * q11EdgeS003G025082P03LogP6) / ((1 : Rat) - (q11EdgeS003G025082P03LogY ^ 2))))) = N3.frac (-188064677302121937635716459679979894918213154754546192604074081389682521935911001835415137740996089243499781053156974471363701169965777433) (719823054456452434045539907767256544415698763610783723382321911191354418363654055072945983181524165008100427365042163807787417600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (719823054456452434045539907767256544415698763610783723382321911191354418363654055072945983181524165008100427365042163807787417600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (846708294464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (719823054456452434045539907767256544415698763610783723382321911191354418363654055072945983181524165008100427365042163807787417600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-188064677302121937635716459679979894918213154754546192604074081389682521935911001835415137740996089243499781053156974471363701169965777433 : Int) * 846708294464 + (1 : Int) * 719823054456452434045539907767256544415698763610783723382321911191354418363654055072945983181524165008100427365042163807787417600000000000) * (719823054456452434045539907767256544415698763610783723382321911191354418363654055072945983181524165008100427365042163807787417600000000000 : Int) = (-188064677301271794724441297276511263544965012712337071577056302387217627628347217111636279914856079858103870652184336778843662769965777433 : Int) * 719823054456452434045539907767256544415698763610783723382321911191354418363654055072945983181524165008100427365042163807787417600000000000 * 846708294464 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082P03LogY) * q11EdgeS003G025082P03LogP6) / ((1 : Rat) - (q11EdgeS003G025082P03LogY ^ 2))))) + ((q11EdgeS003G025082P03LogUp - q11EdgeS003G025082P03LogDown) / q11EdgeS003G025082P03LogDown)) = N3.frac (-188064677301271794724441297276511263544965012712337071577056302387217627628347217111636279914856079858103870652184336778843662769965777433) (719823054456452434045539907767256544415698763610783723382321911191354418363654055072945983181524165008100427365042163807787417600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G025082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (719823054456452434045539907767256544415698763610783723382321911191354418363654055072945983181524165008100427365042163807787417600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7029522016176293301225975661789614691559558238386559798655487413978070491832559131571738117007071923907230735986739880935424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-188064677301271794724441297276511263544965012712337071577056302387217627628347217111636279914856079858103870652184336778843662769965777433 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 719823054456452434045539907767256544415698763610783723382321911191354418363654055072945983181524165008100427365042163807787417600000000000) * (7029522016176293301225975661789614691559558238386559798655487413978070491832559131571738117007071923907230735986739880935424000000000000000000000 : Int) = (7908417618123087559656434609302879286785302473866537575596653795150025502508935175990170970509844028545826673732158599851184531521625896669905839 : Int) * 719823054456452434045539907767256544415698763610783723382321911191354418363654055072945983181524165008100427365042163807787417600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082P03LogY) * q11EdgeS003G025082P03LogP6) / ((1 : Rat) - (q11EdgeS003G025082P03LogY ^ 2))))) + ((q11EdgeS003G025082P03LogUp - q11EdgeS003G025082P03LogDown) / q11EdgeS003G025082P03LogDown)) + ((q11EdgeS003G025082P03LogK : Rat) * L2.hi)) = N3.frac (7908417618123087559656434609302879286785302473866537575596653795150025502508935175990170970509844028545826673732158599851184531521625896669905839) (7029522016176293301225975661789614691559558238386559798655487413978070491832559131571738117007071923907230735986739880935424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7029522016176293301225975661789614691559558238386559798655487413978070491832559131571738117007071923907230735986739880935424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1236982700718 : Int) * 7029522016176293301225975661789614691559558238386559798655487413978070491832559131571738117007071923907230735986739880935424000000000000000000000 ≤ (7908417618029070260242297848550181208706928056305218467354559030869518138737233395213705977048770606381315128703360954926920281815986187396316241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5147875369881569090977524115168742250261338710435989972773580370111735893207670073522550421903903422991013238121346505649194202855845367975510016 rfl
  have hInt115 : (7908417618029070260242297848550181208706928056305218467354559030869518138737233395213705977048770606381315128703360954926920281815986187396316241 : Int) * 1099511627776 < ((1236982700718 : Int)+1) * 7029522016176293301225975661789614691559558238386559798655487413978070491832559131571738117007071923907230735986739880935424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1881646646294724210248451546620872441298219527950569825881907043866334598624889058049187695103168500916217497865393375286229797144154632024489983 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082P03LogY) * q11EdgeS003G025082P03LogP6) / ((1 : Rat) - (q11EdgeS003G025082P03LogY ^ 2))))) + ((q11EdgeS003G025082P03LogK : Rat) * L2.lo))) = N3.frac (1236982700718) 1099511627776 := root129_rdn_cert (1236982700718 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7029522016176293301225975661789614691559558238386559798655487413978070491832559131571738117007071923907230735986739880935424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1236982700734 : Int)-1) * 7029522016176293301225975661789614691559558238386559798655487413978070491832559131571738117007071923907230735986739880935424000000000000000000000 < (7908417618123087559656434609302879286785302473866537575596653795150025502508935175990170970509844028545826673732158599851184531521625896669905839 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3078159045178250533666824000144719833709858131675945151048942168219074342888213251412513163150750698940571565113297724629079793643746791536984063 rfl
  have hInt119 : (7908417618123087559656434609302879286785302473866537575596653795150025502508935175990170970509844028545826673732158599851184531521625896669905839 : Int) * 1099511627776 ≤ (1236982700734 : Int) * 7029522016176293301225975661789614691559558238386559798655487413978070491832559131571738117007071923907230735986739880935424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3951362970998042767559151661644894857849700106710614647606545245758996148944345880159224953856321224966659170873442156306344206356253208463015936 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082P03LogY) * q11EdgeS003G025082P03LogP6) / ((1 : Rat) - (q11EdgeS003G025082P03LogY ^ 2))))) + ((q11EdgeS003G025082P03LogUp - q11EdgeS003G025082P03LogDown) / q11EdgeS003G025082P03LogDown)) + ((q11EdgeS003G025082P03LogK : Rat) * L2.hi))) = N3.frac (1236982700734) 1099511627776 := root129_rup_cert (1236982700734 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G025082P03LogPositive.lo = N3.frac (618491350359) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G025082P03LogPositive.hi = N3.frac (618491350367) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1236982700718 : Int) * 549755813888 = (618491350359 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082P03LogY) * q11EdgeS003G025082P03LogP6) / ((1 : Rat) - (q11EdgeS003G025082P03LogY ^ 2))))) + ((q11EdgeS003G025082P03LogK : Rat) * L2.lo))) = q11EdgeS003G025082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1236982700734 : Int) * 549755813888 = (618491350367 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G025082P03LogY * q11EdgeS003G025082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082P03LogY) * q11EdgeS003G025082P03LogP6) / ((1 : Rat) - (q11EdgeS003G025082P03LogY ^ 2))))) + ((q11EdgeS003G025082P03LogUp - q11EdgeS003G025082P03LogDown) / q11EdgeS003G025082P03LogDown)) + ((q11EdgeS003G025082P03LogK : Rat) * L2.hi))) = q11EdgeS003G025082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G025082P03LogValue : QI := ⟨((618491350359 : Rat) / 549755813888), ((618491350367 : Rat) / 549755813888)⟩
theorem q11EdgeS003G025082P03LogValue_exact : logI q11EdgeS003G025082P03LogArgument = q11EdgeS003G025082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G025082P03LogArgument q11EdgeS003G025082P03LogK q11EdgeS003G025082P03LogPositive q11EdgeS003G025082P03LogValue q11EdgeS003G025082P03LogK_exact q11EdgeS003G025082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P03LogArgument = N3.frac (5055519699518694949947925638086615258107681) (1641238998841561976456425120569796126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1641238998841561976456425120569796126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1641238998841561976456425120569796126562499 rfl
  have hInt7 : (0 : Int) * 1641238998841561976456425120569796126562500 < (5055519699518694949947925638086615258107681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5055519699518694949947925638086615258107680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G025082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G025082P03LogPositive.lo = N3.frac (618491350359) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G025082P03LogPositive.hi = N3.frac (618491350367) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G025082P03LogValue.lo = N3.frac (618491350359) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G025082P03LogValue.hi = N3.frac (618491350367) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (618491350359 : Int) * 549755813888 = (618491350359 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G025082P03LogPositive.lo = q11EdgeS003G025082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (618491350367 : Int) * 549755813888 = (618491350367 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G025082P03LogPositive.hi = q11EdgeS003G025082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G025082P03AtanMagnitude : Rat := ((2202634687753524766959 : Rat) / 451575167412500000000)
def q11EdgeS003G025082P03AtanReduced : Rat := ((451575167412500000000 : Rat) / 2202634687753524766959)
def q11EdgeS003G025082P03AtanRatio : Rat := ((-23313765770795574527 : Rat) / 544830230495682298108)
def q11EdgeS003G025082P03AtanDown : Rat := ((-11762267913 : Rat) / 274877906944)
def q11EdgeS003G025082P03AtanUp : Rat := ((-47049071651 : Rat) / 1099511627776)
def q11EdgeS003G025082P03AtanIndex : Nat := 1
theorem q11EdgeS003G025082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G025082P03AtanArgument = q11EdgeS003G025082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G025082P03AtanArgument = N3.frac (2202634687753524766959) (451575167412500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (451575167412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451575167412499999999 rfl
  have hInt5 : (0 : Int) * 451575167412500000000 ≤ (2202634687753524766959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2202634687753524766959 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G025082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G025082P03AtanMagnitude = N3.frac (2202634687753524766959) (451575167412500000000) := rfl
  have hInt8 : (451575167412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (451575167412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2202634687753524766959 : Int) * 451575167412500000000 = (2202634687753524766959 : Int) * 451575167412500000000 := rfl
  have hBridge11 : q11EdgeS003G025082P03AtanArgument = q11EdgeS003G025082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G025082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G025082P03AtanMagnitude = q11EdgeS003G025082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G025082P03AtanMagnitude = N3.frac (2202634687753524766959) (451575167412500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (451575167412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451575167412499999999 rfl
  have hInt5 : (1 : Int) * 451575167412500000000 < (2202634687753524766959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1751059520341024766958 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G025082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (451575167412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2202634687753524766959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2202634687753524766959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 451575167412500000000 * (2202634687753524766959 : Int) = (451575167412500000000 : Int) * 1 * (2202634687753524766959 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G025082P03AtanMagnitude) = N3.frac (451575167412500000000) (2202634687753524766959) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G025082P03AtanReduced = N3.frac (451575167412500000000) (2202634687753524766959) := rfl
  have hInt14 : (2202634687753524766959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2202634687753524766959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (451575167412500000000 : Int) * 2202634687753524766959 = (451575167412500000000 : Int) * 2202634687753524766959 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G025082P03AtanMagnitude) = q11EdgeS003G025082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G025082P03AtanIndex_exact : atIdx q11EdgeS003G025082P03AtanReduced = q11EdgeS003G025082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G025082P03AtanReduced = N3.frac (451575167412500000000) (2202634687753524766959) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2202634687753524766959 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2202634687753524766958 rfl
  have hInt12 : (1 : Int) * 2202634687753524766959 ≤ (451575167412500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1409966651546475233041 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G025082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2202634687753524766959 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2202634687753524766958 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (451575167412500000000 : Int) * 8 < (3 : Int) * 2202634687753524766959 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2995302723960574300876 rfl
  have hBridge25 : q11EdgeS003G025082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G025082P03AtanIndex]
theorem q11EdgeS003G025082P03AtanRatio_exact : (q11EdgeS003G025082P03AtanReduced - (q11EdgeS003G025082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G025082P03AtanReduced * ((q11EdgeS003G025082P03AtanIndex : Rat) / 4)) = q11EdgeS003G025082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G025082P03AtanReduced = N3.frac (451575167412500000000) (2202634687753524766959) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G025082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G025082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G025082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G025082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2202634687753524766959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8810538751014099067836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((451575167412500000000 : Int) * 4 - (1 : Int) * 2202634687753524766959) * (8810538751014099067836 : Int) = (-396334018103524766959 : Int) * 2202634687753524766959 * 4 := rfl
  have hBridge16 : (q11EdgeS003G025082P03AtanReduced - ((q11EdgeS003G025082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-396334018103524766959) (8810538751014099067836) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2202634687753524766959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2202634687753524766959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (451575167412500000000 : Int) * (1 : Int) * (2202634687753524766959 : Int) = (112893791853125000000 : Int) * 2202634687753524766959 * 4 := rfl
  have hBridge22 : (q11EdgeS003G025082P03AtanReduced * ((q11EdgeS003G025082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (112893791853125000000) (2202634687753524766959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2202634687753524766959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2202634687753524766959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2202634687753524766959 + (112893791853125000000 : Int) * 1) * (2202634687753524766959 : Int) = (2315528479606649766959 : Int) * 1 * 2202634687753524766959 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G025082P03AtanReduced * ((q11EdgeS003G025082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2315528479606649766959) (2202634687753524766959) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8810538751014099067836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2202634687753524766959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (544830230495682298108 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2315528479606649766959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-396334018103524766959 : Int) * 2202634687753524766959 * (544830230495682298108 : Int) = (-23313765770795574527 : Int) * 8810538751014099067836 * (2315528479606649766959 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G025082P03AtanReduced - ((q11EdgeS003G025082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G025082P03AtanReduced * ((q11EdgeS003G025082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-23313765770795574527) (544830230495682298108) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G025082P03AtanRatio = N3.frac (-23313765770795574527) (544830230495682298108) := rfl
  have hInt35 : (544830230495682298108 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (544830230495682298108 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-23313765770795574527 : Int) * 544830230495682298108 = (-23313765770795574527 : Int) * 544830230495682298108 := rfl
  have hBridge38 : ((q11EdgeS003G025082P03AtanReduced - ((q11EdgeS003G025082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G025082P03AtanReduced * ((q11EdgeS003G025082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G025082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G025082P03AtanDown_exact : rdn q11EdgeS003G025082P03AtanRatio = q11EdgeS003G025082P03AtanDown := by
  have hBridge1 : q11EdgeS003G025082P03AtanRatio = N3.frac (-23313765770795574527) (544830230495682298108) := rfl
  have hInt2 : 0 < (544830230495682298108 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-47049071652 : Int) * 544830230495682298108 ≤ (-23313765770795574527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 531198449592424772464 rfl
  have hInt4 : (-23313765770795574527 : Int) * 1099511627776 < ((-47049071652 : Int)+1) * 544830230495682298108 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13631780903257525643 rfl
  have hBridge5 : (rdn q11EdgeS003G025082P03AtanRatio) = N3.frac (-47049071652) 1099511627776 := root129_rdn_cert (-47049071652 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G025082P03AtanDown = N3.frac (-11762267913) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-47049071652 : Int) * 274877906944 = (-11762267913 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G025082P03AtanRatio) = q11EdgeS003G025082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G025082P03AtanUp_exact : rup q11EdgeS003G025082P03AtanRatio = q11EdgeS003G025082P03AtanUp := by
  have hBridge1 : q11EdgeS003G025082P03AtanRatio = N3.frac (-23313765770795574527) (544830230495682298108) := rfl
  have hInt2 : 0 < (544830230495682298108 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-47049071651 : Int)-1) * 544830230495682298108 < (-23313765770795574527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 531198449592424772463 rfl
  have hInt4 : (-23313765770795574527 : Int) * 1099511627776 ≤ (-47049071651 : Int) * 544830230495682298108 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13631780903257525644 rfl
  have hBridge5 : (rup q11EdgeS003G025082P03AtanRatio) = N3.frac (-47049071651) 1099511627776 := root129_rup_cert (-47049071651 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G025082P03AtanUp = N3.frac (-47049071651) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-47049071651 : Int) * 1099511627776 = (-47049071651 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G025082P03AtanRatio) = q11EdgeS003G025082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G025082P03AtanH0 : Rat := ((86139338782611201717042866258733551194779033387485930885206526474911914885318198816836515187259321032366576514209447 : Rat) / (35 * 2 ^ 380))
def q11EdgeS003G025082P03AtanH1 : Rat := ((1139488525681657658691863197940493667828646817908448273431348477277416564825997810223009157531 : Rat) / (105 * 2 ^ 304))
def q11EdgeS003G025082P03AtanH2 : Rat := ((3015570421225476224482826526969139699480799098787905082220479969605447 : Rat) / (35 * 2 ^ 228))
def q11EdgeS003G025082P03AtanH3 : Rat := ((5700872449926783936810168161576335429114057621 : Rat) / (7 * 2 ^ 152))
def q11EdgeS003G025082P03AtanH4 : Rat := ((75444667496994804839125 : Rat) / (9 * 2 ^ 76))
def q11EdgeS003G025082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G025082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G025082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G025082P03AtanP1 : Rat := ((138350946457189375569 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G025082P03AtanP2 : Rat := ((19140984385600081431263001681172134073761 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G025082P03AtanP3 : Rat := ((2648173305870054742720750602304438671571353329091939777345009 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G025082P03AtanP4 : Rat := ((366377283249786126836427229739235786217427008272882089726524672123831557388685121 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G025082P03AtanP5 : Rat := ((50688643898021666297132056875727802907624504080507293638236329438705569934144886952744204695951208849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G025082P03AtanP6 : Rat := ((7012821857922734512880464884501443469317987996068193844440200032627958254390474588809179333601710270028171830165017210081 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G025082P03AtanH6_exact : hsum (-q11EdgeS003G025082P03AtanDown ^ 2) 6 0 = q11EdgeS003G025082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G025082P03AtanDown = N3.frac (-11762267913) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11762267913 : Int) * (-11762267913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (138350946457189375569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanDown) = N3.frac (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P03AtanDown ^ 2) = (q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanDown) := pow_two q11EdgeS003G025082P03AtanDown
  have hBridge8 : (q11EdgeS003G025082P03AtanDown ^ 2) = N3.frac (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P03AtanDown ^ 2)) = N3.frac (-138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G025082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G025082P03AtanH5_exact : hsum (-q11EdgeS003G025082P03AtanDown ^ 2) 5 1 = q11EdgeS003G025082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G025082P03AtanDown = N3.frac (-11762267913) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11762267913 : Int) * (-11762267913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (138350946457189375569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanDown) = N3.frac (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P03AtanDown ^ 2) = (q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanDown) := pow_two q11EdgeS003G025082P03AtanDown
  have hBridge8 : (q11EdgeS003G025082P03AtanDown ^ 2) = N3.frac (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P03AtanDown ^ 2)) = N3.frac (-138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-138350946457189375569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P03AtanDown ^ 2)) * q11EdgeS003G025082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G025082P03AtanDown ^ 2)) * q11EdgeS003G025082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G025082P03AtanDown ^ 2)) * q11EdgeS003G025082P03AtanH6)) = q11EdgeS003G025082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P03AtanDown ^ 2) 5 0 q11EdgeS003G025082P03AtanH6 q11EdgeS003G025082P03AtanH5 q11EdgeS003G025082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dece270e5f20852c : q11EdgeS003G025082P03AtanH4 = N3.frac (75444667496994804839125) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G025082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P03AtanH4_exact : hsum (-q11EdgeS003G025082P03AtanDown ^ 2) 4 2 = q11EdgeS003G025082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G025082P03AtanDown = N3.frac (-11762267913) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11762267913 : Int) * (-11762267913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (138350946457189375569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanDown) = N3.frac (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P03AtanDown ^ 2) = (q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanDown) := pow_two q11EdgeS003G025082P03AtanDown
  have hBridge8 : (q11EdgeS003G025082P03AtanDown ^ 2) = N3.frac (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P03AtanDown ^ 2)) = N3.frac (-138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P03AtanH4 = N3.frac (75444667496994804839125) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_dece270e5f20852c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-138350946457189375569 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-12577358768835397779 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P03AtanDown ^ 2)) * q11EdgeS003G025082P03AtanH5) = N3.frac (-12577358768835397779) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-12577358768835397779 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (75444667496994804839125 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G025082P03AtanDown ^ 2)) * q11EdgeS003G025082P03AtanH5)) = N3.frac (75444667496994804839125) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (75444667496994804839125 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (75444667496994804839125 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G025082P03AtanDown ^ 2)) * q11EdgeS003G025082P03AtanH5)) = q11EdgeS003G025082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P03AtanDown ^ 2) 4 1 q11EdgeS003G025082P03AtanH5 q11EdgeS003G025082P03AtanH4 q11EdgeS003G025082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fa9ad72e9c17cc15 : q11EdgeS003G025082P03AtanH3 = N3.frac (5700872449926783936810168161576335429114057621) (((7 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G025082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P03AtanH3_exact : hsum (-q11EdgeS003G025082P03AtanDown ^ 2) 3 3 = q11EdgeS003G025082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G025082P03AtanDown = N3.frac (-11762267913) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11762267913 : Int) * (-11762267913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (138350946457189375569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanDown) = N3.frac (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P03AtanDown ^ 2) = (q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanDown) := pow_two q11EdgeS003G025082P03AtanDown
  have hBridge8 : (q11EdgeS003G025082P03AtanDown ^ 2) = N3.frac (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P03AtanDown ^ 2)) = N3.frac (-138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P03AtanH3 = N3.frac (5700872449926783936810168161576335429114057621) (((7 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fa9ad72e9c17cc15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P03AtanH4 = N3.frac (75444667496994804839125) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_dece270e5f20852c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-138350946457189375569 : Int) * (75444667496994804839125 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (-1159760128150798203282245174520730916704125 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P03AtanDown ^ 2)) * q11EdgeS003G025082P03AtanH4) = N3.frac (-1159760128150798203282245174520730916704125) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 152 : Nat) : Int) + (-1159760128150798203282245174520730916704125 : Int) * 7) * (((7 * 2 ^ 152 : Nat) : Int) : Int) = (5700872449926783936810168161576335429114057621 : Int) * 7 * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G025082P03AtanDown ^ 2)) * q11EdgeS003G025082P03AtanH4)) = N3.frac (5700872449926783936810168161576335429114057621) (((7 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (5700872449926783936810168161576335429114057621 : Int) * ((7 * 2 ^ 152 : Nat) : Int) = (5700872449926783936810168161576335429114057621 : Int) * ((7 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G025082P03AtanDown ^ 2)) * q11EdgeS003G025082P03AtanH4)) = q11EdgeS003G025082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P03AtanDown ^ 2) 3 2 q11EdgeS003G025082P03AtanH4 q11EdgeS003G025082P03AtanH3 q11EdgeS003G025082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1ba8f91defc67714 : q11EdgeS003G025082P03AtanH2 = N3.frac (3015570421225476224482826526969139699480799098787905082220479969605447) (((35 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G025082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P03AtanH2_exact : hsum (-q11EdgeS003G025082P03AtanDown ^ 2) 2 4 = q11EdgeS003G025082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G025082P03AtanDown = N3.frac (-11762267913) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11762267913 : Int) * (-11762267913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (138350946457189375569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanDown) = N3.frac (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P03AtanDown ^ 2) = (q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanDown) := pow_two q11EdgeS003G025082P03AtanDown
  have hBridge8 : (q11EdgeS003G025082P03AtanDown ^ 2) = N3.frac (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P03AtanDown ^ 2)) = N3.frac (-138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P03AtanH2 = N3.frac (3015570421225476224482826526969139699480799098787905082220479969605447) (((35 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1ba8f91defc67714
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P03AtanH3 = N3.frac (5700872449926783936810168161576335429114057621) (((7 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fa9ad72e9c17cc15
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-138350946457189375569 : Int) * (5700872449926783936810168161576335429114057621 : Int) * (((7 * 2 ^ 228 : Nat) : Int) : Int) = (-788721099079086503975832555411787193312215307327807132624875661349 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((7 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P03AtanDown ^ 2)) * q11EdgeS003G025082P03AtanH3) = N3.frac (-788721099079086503975832555411787193312215307327807132624875661349) (((7 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 228 : Nat) : Int) + (-788721099079086503975832555411787193312215307327807132624875661349 : Int) * 5) * (((35 * 2 ^ 228 : Nat) : Int) : Int) = (3015570421225476224482826526969139699480799098787905082220479969605447 : Int) * 5 * ((7 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G025082P03AtanDown ^ 2)) * q11EdgeS003G025082P03AtanH3)) = N3.frac (3015570421225476224482826526969139699480799098787905082220479969605447) (((35 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (3015570421225476224482826526969139699480799098787905082220479969605447 : Int) * ((35 * 2 ^ 228 : Nat) : Int) = (3015570421225476224482826526969139699480799098787905082220479969605447 : Int) * ((35 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G025082P03AtanDown ^ 2)) * q11EdgeS003G025082P03AtanH3)) = q11EdgeS003G025082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P03AtanDown ^ 2) 2 3 q11EdgeS003G025082P03AtanH3 q11EdgeS003G025082P03AtanH2 q11EdgeS003G025082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ff376c04fca370e4 : q11EdgeS003G025082P03AtanH1 = N3.frac (1139488525681657658691863197940493667828646817908448273431348477277416564825997810223009157531) (((105 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G025082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P03AtanH1_exact : hsum (-q11EdgeS003G025082P03AtanDown ^ 2) 1 5 = q11EdgeS003G025082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G025082P03AtanDown = N3.frac (-11762267913) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11762267913 : Int) * (-11762267913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (138350946457189375569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanDown) = N3.frac (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P03AtanDown ^ 2) = (q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanDown) := pow_two q11EdgeS003G025082P03AtanDown
  have hBridge8 : (q11EdgeS003G025082P03AtanDown ^ 2) = N3.frac (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P03AtanDown ^ 2)) = N3.frac (-138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P03AtanH1 = N3.frac (1139488525681657658691863197940493667828646817908448273431348477277416564825997810223009157531) (((105 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ff376c04fca370e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P03AtanH2 = N3.frac (3015570421225476224482826526969139699480799098787905082220479969605447) (((35 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1ba8f91defc67714
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-138350946457189375569 : Int) * (3015570421225476224482826526969139699480799098787905082220479969605447 : Int) * (((35 * 2 ^ 304 : Nat) : Int) : Int) = (-417207021884849872822129189586034120058494181492008974963391453678987680490248413231124343 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((35 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P03AtanDown ^ 2)) * q11EdgeS003G025082P03AtanH2) = N3.frac (-417207021884849872822129189586034120058494181492008974963391453678987680490248413231124343) (((35 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 304 : Nat) : Int) + (-417207021884849872822129189586034120058494181492008974963391453678987680490248413231124343 : Int) * 3) * (((105 * 2 ^ 304 : Nat) : Int) : Int) = (1139488525681657658691863197940493667828646817908448273431348477277416564825997810223009157531 : Int) * 3 * ((35 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G025082P03AtanDown ^ 2)) * q11EdgeS003G025082P03AtanH2)) = N3.frac (1139488525681657658691863197940493667828646817908448273431348477277416564825997810223009157531) (((105 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (1139488525681657658691863197940493667828646817908448273431348477277416564825997810223009157531 : Int) * ((105 * 2 ^ 304 : Nat) : Int) = (1139488525681657658691863197940493667828646817908448273431348477277416564825997810223009157531 : Int) * ((105 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G025082P03AtanDown ^ 2)) * q11EdgeS003G025082P03AtanH2)) = q11EdgeS003G025082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P03AtanDown ^ 2) 1 4 q11EdgeS003G025082P03AtanH2 q11EdgeS003G025082P03AtanH1 q11EdgeS003G025082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8b96e132a465ecfc : q11EdgeS003G025082P03AtanH0 = N3.frac (86139338782611201717042866258733551194779033387485930885206526474911914885318198816836515187259321032366576514209447) (((35 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G025082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P03AtanH0_exact : hsum (-q11EdgeS003G025082P03AtanDown ^ 2) 0 6 = q11EdgeS003G025082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G025082P03AtanDown = N3.frac (-11762267913) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-11762267913 : Int) * (-11762267913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (138350946457189375569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanDown) = N3.frac (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P03AtanDown ^ 2) = (q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanDown) := pow_two q11EdgeS003G025082P03AtanDown
  have hBridge8 : (q11EdgeS003G025082P03AtanDown ^ 2) = N3.frac (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P03AtanDown ^ 2)) = N3.frac (-138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P03AtanH0 = N3.frac (86139338782611201717042866258733551194779033387485930885206526474911914885318198816836515187259321032366576514209447) (((35 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8b96e132a465ecfc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P03AtanH1 = N3.frac (1139488525681657658691863197940493667828646817908448273431348477277416564825997810223009157531) (((105 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ff376c04fca370e4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-138350946457189375569 : Int) * (1139488525681657658691863197940493667828646817908448273431348477277416564825997810223009157531 : Int) * (((35 * 2 ^ 380 : Nat) : Int) : Int) = (-52549772001721559817533960330604003832896266657233700930365346875601489831949395632192245301431931897922214586713 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((105 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P03AtanDown ^ 2)) * q11EdgeS003G025082P03AtanH1) = N3.frac (-52549772001721559817533960330604003832896266657233700930365346875601489831949395632192245301431931897922214586713) (((35 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 380 : Nat) : Int) + (-52549772001721559817533960330604003832896266657233700930365346875601489831949395632192245301431931897922214586713 : Int) * 1) * (((35 * 2 ^ 380 : Nat) : Int) : Int) = (86139338782611201717042866258733551194779033387485930885206526474911914885318198816836515187259321032366576514209447 : Int) * 1 * ((35 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G025082P03AtanDown ^ 2)) * q11EdgeS003G025082P03AtanH1)) = N3.frac (86139338782611201717042866258733551194779033387485930885206526474911914885318198816836515187259321032366576514209447) (((35 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (86139338782611201717042866258733551194779033387485930885206526474911914885318198816836515187259321032366576514209447 : Int) * ((35 * 2 ^ 380 : Nat) : Int) = (86139338782611201717042866258733551194779033387485930885206526474911914885318198816836515187259321032366576514209447 : Int) * ((35 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G025082P03AtanDown ^ 2)) * q11EdgeS003G025082P03AtanH1)) = q11EdgeS003G025082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P03AtanDown ^ 2) 0 5 q11EdgeS003G025082P03AtanH1 q11EdgeS003G025082P03AtanH0 q11EdgeS003G025082P03AtanH1_exact hBridge33
theorem q11EdgeS003G025082P03AtanP0_exact : (q11EdgeS003G025082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G025082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G025082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G025082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_169a51e765385aeb : q11EdgeS003G025082P03AtanP1 = N3.frac (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G025082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P03AtanP1_exact : (q11EdgeS003G025082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G025082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G025082P03AtanP1 = N3.frac (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_169a51e765385aeb
  have hBridge2 : q11EdgeS003G025082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G025082P03AtanDown = N3.frac (-11762267913) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11762267913 : Int) * (-11762267913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (138350946457189375569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanDown) = N3.frac (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P03AtanDown ^ 2) = (q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanDown) := pow_two q11EdgeS003G025082P03AtanDown
  have hBridge10 : (q11EdgeS003G025082P03AtanDown ^ 2) = N3.frac (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (138350946457189375569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (138350946457189375569 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P03AtanP0 * (q11EdgeS003G025082P03AtanDown ^ 2)) = N3.frac (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (138350946457189375569 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (138350946457189375569 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P03AtanP0 * (q11EdgeS003G025082P03AtanDown ^ 2)) = q11EdgeS003G025082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P03AtanDown ^ 2) 0 q11EdgeS003G025082P03AtanP0 q11EdgeS003G025082P03AtanP1 q11EdgeS003G025082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fb94a5c3678ac798 : q11EdgeS003G025082P03AtanP2 = N3.frac (19140984385600081431263001681172134073761) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G025082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P03AtanP2_exact : (q11EdgeS003G025082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G025082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G025082P03AtanP2 = N3.frac (19140984385600081431263001681172134073761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fb94a5c3678ac798
  have hBridge2 : q11EdgeS003G025082P03AtanP1 = N3.frac (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_169a51e765385aeb
  have hBridge3 : q11EdgeS003G025082P03AtanDown = N3.frac (-11762267913) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11762267913 : Int) * (-11762267913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (138350946457189375569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanDown) = N3.frac (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P03AtanDown ^ 2) = (q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanDown) := pow_two q11EdgeS003G025082P03AtanDown
  have hBridge10 : (q11EdgeS003G025082P03AtanDown ^ 2) = N3.frac (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (138350946457189375569 : Int) * (138350946457189375569 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (19140984385600081431263001681172134073761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P03AtanP1 * (q11EdgeS003G025082P03AtanDown ^ 2)) = N3.frac (19140984385600081431263001681172134073761) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19140984385600081431263001681172134073761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (19140984385600081431263001681172134073761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P03AtanP1 * (q11EdgeS003G025082P03AtanDown ^ 2)) = q11EdgeS003G025082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P03AtanDown ^ 2) 1 q11EdgeS003G025082P03AtanP1 q11EdgeS003G025082P03AtanP2 q11EdgeS003G025082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a4148ad465f3a675 : q11EdgeS003G025082P03AtanP3 = N3.frac (2648173305870054742720750602304438671571353329091939777345009) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G025082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P03AtanP3_exact : (q11EdgeS003G025082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G025082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G025082P03AtanP3 = N3.frac (2648173305870054742720750602304438671571353329091939777345009) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a4148ad465f3a675
  have hBridge2 : q11EdgeS003G025082P03AtanP2 = N3.frac (19140984385600081431263001681172134073761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_fb94a5c3678ac798
  have hBridge3 : q11EdgeS003G025082P03AtanDown = N3.frac (-11762267913) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11762267913 : Int) * (-11762267913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (138350946457189375569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanDown) = N3.frac (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P03AtanDown ^ 2) = (q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanDown) := pow_two q11EdgeS003G025082P03AtanDown
  have hBridge10 : (q11EdgeS003G025082P03AtanDown ^ 2) = N3.frac (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19140984385600081431263001681172134073761 : Int) * (138350946457189375569 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (2648173305870054742720750602304438671571353329091939777345009 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P03AtanP2 * (q11EdgeS003G025082P03AtanDown ^ 2)) = N3.frac (2648173305870054742720750602304438671571353329091939777345009) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2648173305870054742720750602304438671571353329091939777345009 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (2648173305870054742720750602304438671571353329091939777345009 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P03AtanP2 * (q11EdgeS003G025082P03AtanDown ^ 2)) = q11EdgeS003G025082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P03AtanDown ^ 2) 2 q11EdgeS003G025082P03AtanP2 q11EdgeS003G025082P03AtanP3 q11EdgeS003G025082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c655541d0ace4193 : q11EdgeS003G025082P03AtanP4 = N3.frac (366377283249786126836427229739235786217427008272882089726524672123831557388685121) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G025082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P03AtanP4_exact : (q11EdgeS003G025082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G025082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G025082P03AtanP4 = N3.frac (366377283249786126836427229739235786217427008272882089726524672123831557388685121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c655541d0ace4193
  have hBridge2 : q11EdgeS003G025082P03AtanP3 = N3.frac (2648173305870054742720750602304438671571353329091939777345009) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a4148ad465f3a675
  have hBridge3 : q11EdgeS003G025082P03AtanDown = N3.frac (-11762267913) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11762267913 : Int) * (-11762267913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (138350946457189375569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanDown) = N3.frac (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P03AtanDown ^ 2) = (q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanDown) := pow_two q11EdgeS003G025082P03AtanDown
  have hBridge10 : (q11EdgeS003G025082P03AtanDown ^ 2) = N3.frac (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2648173305870054742720750602304438671571353329091939777345009 : Int) * (138350946457189375569 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (366377283249786126836427229739235786217427008272882089726524672123831557388685121 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P03AtanP3 * (q11EdgeS003G025082P03AtanDown ^ 2)) = N3.frac (366377283249786126836427229739235786217427008272882089726524672123831557388685121) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (366377283249786126836427229739235786217427008272882089726524672123831557388685121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (366377283249786126836427229739235786217427008272882089726524672123831557388685121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P03AtanP3 * (q11EdgeS003G025082P03AtanDown ^ 2)) = q11EdgeS003G025082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P03AtanDown ^ 2) 3 q11EdgeS003G025082P03AtanP3 q11EdgeS003G025082P03AtanP4 q11EdgeS003G025082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d58649725989933d : q11EdgeS003G025082P03AtanP5 = N3.frac (50688643898021666297132056875727802907624504080507293638236329438705569934144886952744204695951208849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G025082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P03AtanP5_exact : (q11EdgeS003G025082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G025082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G025082P03AtanP5 = N3.frac (50688643898021666297132056875727802907624504080507293638236329438705569934144886952744204695951208849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d58649725989933d
  have hBridge2 : q11EdgeS003G025082P03AtanP4 = N3.frac (366377283249786126836427229739235786217427008272882089726524672123831557388685121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c655541d0ace4193
  have hBridge3 : q11EdgeS003G025082P03AtanDown = N3.frac (-11762267913) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11762267913 : Int) * (-11762267913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (138350946457189375569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanDown) = N3.frac (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P03AtanDown ^ 2) = (q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanDown) := pow_two q11EdgeS003G025082P03AtanDown
  have hBridge10 : (q11EdgeS003G025082P03AtanDown ^ 2) = N3.frac (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (366377283249786126836427229739235786217427008272882089726524672123831557388685121 : Int) * (138350946457189375569 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (50688643898021666297132056875727802907624504080507293638236329438705569934144886952744204695951208849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P03AtanP4 * (q11EdgeS003G025082P03AtanDown ^ 2)) = N3.frac (50688643898021666297132056875727802907624504080507293638236329438705569934144886952744204695951208849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50688643898021666297132056875727802907624504080507293638236329438705569934144886952744204695951208849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (50688643898021666297132056875727802907624504080507293638236329438705569934144886952744204695951208849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P03AtanP4 * (q11EdgeS003G025082P03AtanDown ^ 2)) = q11EdgeS003G025082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P03AtanDown ^ 2) 4 q11EdgeS003G025082P03AtanP4 q11EdgeS003G025082P03AtanP5 q11EdgeS003G025082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_94f563a51d67841e : q11EdgeS003G025082P03AtanP6 = N3.frac (7012821857922734512880464884501443469317987996068193844440200032627958254390474588809179333601710270028171830165017210081) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G025082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P03AtanP6_exact : (q11EdgeS003G025082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G025082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G025082P03AtanP6 = N3.frac (7012821857922734512880464884501443469317987996068193844440200032627958254390474588809179333601710270028171830165017210081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_94f563a51d67841e
  have hBridge2 : q11EdgeS003G025082P03AtanP5 = N3.frac (50688643898021666297132056875727802907624504080507293638236329438705569934144886952744204695951208849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d58649725989933d
  have hBridge3 : q11EdgeS003G025082P03AtanDown = N3.frac (-11762267913) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-11762267913 : Int) * (-11762267913 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (138350946457189375569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanDown) = N3.frac (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P03AtanDown ^ 2) = (q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanDown) := pow_two q11EdgeS003G025082P03AtanDown
  have hBridge10 : (q11EdgeS003G025082P03AtanDown ^ 2) = N3.frac (138350946457189375569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50688643898021666297132056875727802907624504080507293638236329438705569934144886952744204695951208849 : Int) * (138350946457189375569 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (7012821857922734512880464884501443469317987996068193844440200032627958254390474588809179333601710270028171830165017210081 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P03AtanP5 * (q11EdgeS003G025082P03AtanDown ^ 2)) = N3.frac (7012821857922734512880464884501443469317987996068193844440200032627958254390474588809179333601710270028171830165017210081) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7012821857922734512880464884501443469317987996068193844440200032627958254390474588809179333601710270028171830165017210081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (7012821857922734512880464884501443469317987996068193844440200032627958254390474588809179333601710270028171830165017210081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P03AtanP5 * (q11EdgeS003G025082P03AtanDown ^ 2)) = q11EdgeS003G025082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P03AtanDown ^ 2) 5 q11EdgeS003G025082P03AtanP5 q11EdgeS003G025082P03AtanP6 q11EdgeS003G025082P03AtanP5_exact hBridge19
def q11EdgeS003G025082P03AtanSeries : QI := ⟨((-995212045292760534356314888010702563789601392549835126409241711682999543023173603548773060208879824156029898469292678885761631768859388003015623728603 : Rat) / (455 * 2 ^ 494)), ((-995212045271594984930758549025832504918892288424836523492061095776556485280417907103213861719181196743799576556134914081341981987402140637593514779173 : Rat) / (455 * 2 ^ 494))⟩
def q11EdgeS003G025082P03AtanShifted : QI := ⟨((448787015874429017096090231951452710725631796367173087765913239439277758861174456226181116538285543372203406141486047218318822942766309587453106083153388351051986709 : Rat) / (43392181396484375 * 2 ^ 494)), ((448787015876447521188506982066932497225128174801045885575777378519193557546078673525230122133237897206305733348900360967528114383863186888200445028155162941780461803 : Rat) / (43392181396484375 * 2 ^ 494))⟩
def q11EdgeS003G025082P03AtanPositive : QI := ⟨((3037388259102009693964846495280054705828841273150669299290969840434137927721868391674125455401242533579550854670041562618612445916157685967091946866078025323643860757 : Rat) / (43392181396484375 * 2 ^ 494)), ((3037388259104028198068360085945485870963326922987322492953299699474308116044592268478092774599030773016424582478189382984053934651475188372662948537127269991047039211 : Rat) / (43392181396484375 * 2 ^ 494))⟩
def q11EdgeS003G025082P03AtanValue : QI := ⟨((752386162061 : Rat) / 549755813888), ((376193081031 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_41773493c93111e2 : q11EdgeS003G025082P03AtanSeries.lo = N3.frac (-995212045292760534356314888010702563789601392549835126409241711682999543023173603548773060208879824156029898469292678885761631768859388003015623728603) (((455 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G025082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df3ecf9550975159 : q11EdgeS003G025082P03AtanSeries.hi = N3.frac (-995212045271594984930758549025832504918892288424836523492061095776556485280417907103213861719181196743799576556134914081341981987402140637593514779173) (((455 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G025082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P03AtanSeries_exact : atser q11EdgeS003G025082P03AtanRatio = q11EdgeS003G025082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G025082P03AtanRatio q11EdgeS003G025082P03AtanDown q11EdgeS003G025082P03AtanUp q11EdgeS003G025082P03AtanH0 q11EdgeS003G025082P03AtanP6 q11EdgeS003G025082P03AtanSeries
    q11EdgeS003G025082P03AtanDown_exact q11EdgeS003G025082P03AtanUp_exact q11EdgeS003G025082P03AtanH0_exact q11EdgeS003G025082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P03AtanDown = N3.frac (-11762267913) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G025082P03AtanUp = N3.frac (-47049071651) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G025082P03AtanH0 = N3.frac (86139338782611201717042866258733551194779033387485930885206526474911914885318198816836515187259321032366576514209447) (((35 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8b96e132a465ecfc
  have hBridge7 : q11EdgeS003G025082P03AtanP6 = N3.frac (7012821857922734512880464884501443469317987996068193844440200032627958254390474588809179333601710270028171830165017210081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_94f563a51d67841e
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-11762267913 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11762267912 rfl
  have hBridge11 : q11EdgeS003G025082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (-11762267913 : Int) * (86139338782611201717042866258733551194779033387485930885206526474911914885318198816836515187259321032366576514209447 : Int) * (((35 * 2 ^ 418 : Nat) : Int) : Int) = (-1013193980609744220310743811040652005234892237538781460590000412734041415956965324738230706753837498189171417386745167009574111 : Int) * 274877906944 * ((35 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanH0) = N3.frac (-1013193980609744220310743811040652005234892237538781460590000412734041415956965324738230706753837498189171417386745167009574111) (((35 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G025082P03AtanDown) = N3.frac (11762267913) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-11762267913) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11762267913 : Int) * (7012821857922734512880464884501443469317987996068193844440200032627958254390474588809179333601710270028171830165017210081 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (82486689519029624994071577315494579521342370199872086616323078291081386442320570628792078955486119431074931124000467425228526430953 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G025082P03AtanDown) * q11EdgeS003G025082P03AtanP6) = N3.frac (82486689519029624994071577315494579521342370199872086616323078291081386442320570628792078955486119431074931124000467425228526430953) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (82486689519029624994071577315494579521342370199872086616323078291081386442320570628792078955486119431074931124000467425228526430953 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (82486689519029624994071577315494579521342370199872086616323078291081386442320570628792078955486119431074931124000467425228526430953 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G025082P03AtanDown) * q11EdgeS003G025082P03AtanP6) / (13 : Rat)) = N3.frac (82486689519029624994071577315494579521342370199872086616323078291081386442320570628792078955486119431074931124000467425228526430953) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((35 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt33 : ((-1013193980609744220310743811040652005234892237538781460590000412734041415956965324738230706753837498189171417386745167009574111 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (82486689519029624994071577315494579521342370199872086616323078291081386442320570628792078955486119431074931124000467425228526430953 : Int) * ((35 * 2 ^ 418 : Nat) : Int)) * (((455 * 2 ^ 494 : Nat) : Int) : Int) = (-995212045292760534356314888010702563789601392549835126409241711682999543023173603548773060208879824156029898469292678885761631768859388003015623728603 : Int) * ((35 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanH0) - (((-q11EdgeS003G025082P03AtanDown) * q11EdgeS003G025082P03AtanP6) / (13 : Rat))) = N3.frac (-995212045292760534356314888010702563789601392549835126409241711682999543023173603548773060208879824156029898469292678885761631768859388003015623728603) (((455 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((35 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt38 : ((-1013193980609744220310743811040652005234892237538781460590000412734041415956965324738230706753837498189171417386745167009574111 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (82486689519029624994071577315494579521342370199872086616323078291081386442320570628792078955486119431074931124000467425228526430953 : Int) * ((35 * 2 ^ 418 : Nat) : Int)) * (((455 * 2 ^ 494 : Nat) : Int) : Int) = (-995212045292760528582246621678628814204590980465214559915275797691953479880558123173076009246439880140584371585264318710516453088826668237018773561893 : Int) * ((35 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanH0) + (((-q11EdgeS003G025082P03AtanDown) * q11EdgeS003G025082P03AtanP6) / (13 : Rat))) = N3.frac (-995212045292760528582246621678628814204590980465214559915275797691953479880558123173076009246439880140584371585264318710516453088826668237018773561893) (((455 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-47049071651 : Int) * 274877906944 - (-11762267913 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G025082P03AtanUp - q11EdgeS003G025082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt48 : ((-995212045292760528582246621678628814204590980465214559915275797691953479880558123173076009246439880140584371585264318710516453088826668237018773561893 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 494 : Nat) : Int)) * (((455 * 2 ^ 494 : Nat) : Int) : Int) = (-995212045271594984930758549025832504918892288424836523492061095776556485280417907103213861719181196743799576556134914081341981987402140637593514779173 : Int) * ((455 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanH0) + (((-q11EdgeS003G025082P03AtanDown) * q11EdgeS003G025082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G025082P03AtanUp - q11EdgeS003G025082P03AtanDown)) = N3.frac (-995212045271594984930758549025832504918892288424836523492061095776556485280417907103213861719181196743799576556134914081341981987402140637593514779173) (((455 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G025082P03AtanSeries.lo = N3.frac (-995212045292760534356314888010702563789601392549835126409241711682999543023173603548773060208879824156029898469292678885761631768859388003015623728603) (((455 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_41773493c93111e2
  have hBridge53 : q11EdgeS003G025082P03AtanSeries.hi = N3.frac (-995212045271594984930758549025832504918892288424836523492061095776556485280417907103213861719181196743799576556134914081341981987402140637593514779173) (((455 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_df3ecf9550975159
  have hInt54 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt56 : (-995212045292760534356314888010702563789601392549835126409241711682999543023173603548773060208879824156029898469292678885761631768859388003015623728603 : Int) * ((455 * 2 ^ 494 : Nat) : Int) = (-995212045292760534356314888010702563789601392549835126409241711682999543023173603548773060208879824156029898469292678885761631768859388003015623728603 : Int) * ((455 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanH0) - (((-q11EdgeS003G025082P03AtanDown) * q11EdgeS003G025082P03AtanP6) / (13 : Rat))) = q11EdgeS003G025082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt60 : (-995212045271594984930758549025832504918892288424836523492061095776556485280417907103213861719181196743799576556134914081341981987402140637593514779173 : Int) * ((455 * 2 ^ 494 : Nat) : Int) = (-995212045271594984930758549025832504918892288424836523492061095776556485280417907103213861719181196743799576556134914081341981987402140637593514779173 : Int) * ((455 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G025082P03AtanDown * q11EdgeS003G025082P03AtanH0) + (((-q11EdgeS003G025082P03AtanDown) * q11EdgeS003G025082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G025082P03AtanUp - q11EdgeS003G025082P03AtanDown)) = q11EdgeS003G025082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_06594aa861e4e9a5 : q11EdgeS003G025082P03AtanShifted.lo = N3.frac (448787015874429017096090231951452710725631796367173087765913239439277758861174456226181116538285543372203406141486047218318822942766309587453106083153388351051986709) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G025082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b85e98549e762e28 : q11EdgeS003G025082P03AtanShifted.hi = N3.frac (448787015876447521188506982066932497225128174801045885575777378519193557546078673525230122133237897206305733348900360967528114383863186888200445028155162941780461803) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G025082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P03AtanShifted_exact : atanS q11EdgeS003G025082P03AtanReduced = q11EdgeS003G025082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G025082P03AtanReduced q11EdgeS003G025082P03AtanRatio q11EdgeS003G025082P03AtanIndex q11EdgeS003G025082P03AtanSeries q11EdgeS003G025082P03AtanShifted
    q11EdgeS003G025082P03AtanIndex_exact q11EdgeS003G025082P03AtanRatio_exact q11EdgeS003G025082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G025082P03AtanSeries.lo = N3.frac (-995212045292760534356314888010702563789601392549835126409241711682999543023173603548773060208879824156029898469292678885761631768859388003015623728603) (((455 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_41773493c93111e2
  have hBridge9 : q11EdgeS003G025082P03AtanSeries.hi = N3.frac (-995212045271594984930758549025832504918892288424836523492061095776556485280417907103213861719181196743799576556134914081341981987402140637593514779173) (((455 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_df3ecf9550975159
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt12 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((244978663126864154172 : Int) * ((455 * 2 ^ 494 : Nat) : Int) + (-995212045292760534356314888010702563789601392549835126409241711682999543023173603548773060208879824156029898469292678885761631768859388003015623728603 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) = (448787015874429017096090231951452710725631796367173087765913239439277758861174456226181116538285543372203406141486047218318822942766309587453106083153388351051986709 : Int) * 1000000000000000000000 * ((455 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G025082P03AtanSeries.lo) = N3.frac (448787015874429017096090231951452710725631796367173087765913239439277758861174456226181116538285543372203406141486047218318822942766309587453106083153388351051986709) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt17 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : ((244978663126864154174 : Int) * ((455 * 2 ^ 494 : Nat) : Int) + (-995212045271594984930758549025832504918892288424836523492061095776556485280417907103213861719181196743799576556134914081341981987402140637593514779173 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) = (448787015876447521188506982066932497225128174801045885575777378519193557546078673525230122133237897206305733348900360967528114383863186888200445028155162941780461803 : Int) * 1000000000000000000000 * ((455 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G025082P03AtanSeries.hi) = N3.frac (448787015876447521188506982066932497225128174801045885575777378519193557546078673525230122133237897206305733348900360967528114383863186888200445028155162941780461803) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G025082P03AtanShifted.lo = N3.frac (448787015874429017096090231951452710725631796367173087765913239439277758861174456226181116538285543372203406141486047218318822942766309587453106083153388351051986709) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_06594aa861e4e9a5
  have hBridge21 : q11EdgeS003G025082P03AtanShifted.hi = N3.frac (448787015876447521188506982066932497225128174801045885575777378519193557546078673525230122133237897206305733348900360967528114383863186888200445028155162941780461803) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b85e98549e762e28
  have hInt22 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (448787015874429017096090231951452710725631796367173087765913239439277758861174456226181116538285543372203406141486047218318822942766309587453106083153388351051986709 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) = (448787015874429017096090231951452710725631796367173087765913239439277758861174456226181116538285543372203406141486047218318822942766309587453106083153388351051986709 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G025082P03AtanSeries.lo) = q11EdgeS003G025082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt27 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt28 : (448787015876447521188506982066932497225128174801045885575777378519193557546078673525230122133237897206305733348900360967528114383863186888200445028155162941780461803 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) = (448787015876447521188506982066932497225128174801045885575777378519193557546078673525230122133237897206305733348900360967528114383863186888200445028155162941780461803 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G025082P03AtanSeries.hi) = q11EdgeS003G025082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G025082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_96ac9e982bc57b35 : q11EdgeS003G025082P03AtanPositive.lo = N3.frac (3037388259102009693964846495280054705828841273150669299290969840434137927721868391674125455401242533579550854670041562618612445916157685967091946866078025323643860757) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G025082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ded54d6ae0db16d : q11EdgeS003G025082P03AtanPositive.hi = N3.frac (3037388259104028198068360085945485870963326922987322492953299699474308116044592268478092774599030773016424582478189382984053934651475188372662948537127269991047039211) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G025082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P03AtanPositive_exact : atanP q11EdgeS003G025082P03AtanMagnitude = q11EdgeS003G025082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G025082P03AtanMagnitude q11EdgeS003G025082P03AtanReduced q11EdgeS003G025082P03AtanShifted q11EdgeS003G025082P03AtanPositive
    q11EdgeS003G025082P03AtanReduced_exact q11EdgeS003G025082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P03AtanMagnitude = N3.frac (2202634687753524766959) (451575167412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (451575167412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451575167412499999999 rfl
  have hInt7 : (1 : Int) * 451575167412500000000 < (2202634687753524766959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1751059520341024766958 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G025082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G025082P03AtanShifted.lo = N3.frac (448787015874429017096090231951452710725631796367173087765913239439277758861174456226181116538285543372203406141486047218318822942766309587453106083153388351051986709) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_06594aa861e4e9a5
  have hBridge24 : q11EdgeS003G025082P03AtanShifted.hi = N3.frac (448787015876447521188506982066932497225128174801045885575777378519193557546078673525230122133237897206305733348900360967528114383863186888200445028155162941780461803) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b85e98549e762e28
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt32 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt33 : ((157079632679489661923 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) - (448787015876447521188506982066932497225128174801045885575777378519193557546078673525230122133237897206305733348900360967528114383863186888200445028155162941780461803 : Int) * 100000000000000000000) * (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) = (3037388259102009693964846495280054705828841273150669299290969840434137927721868391674125455401242533579550854670041562618612445916157685967091946866078025323643860757 : Int) * 100000000000000000000 * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G025082P03AtanShifted.hi) = N3.frac (3037388259102009693964846495280054705828841273150669299290969840434137927721868391674125455401242533579550854670041562618612445916157685967091946866078025323643860757) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt42 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt43 : ((314159265358979323847 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) - (448787015874429017096090231951452710725631796367173087765913239439277758861174456226181116538285543372203406141486047218318822942766309587453106083153388351051986709 : Int) * 200000000000000000000) * (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) = (3037388259104028198068360085945485870963326922987322492953299699474308116044592268478092774599030773016424582478189382984053934651475188372662948537127269991047039211 : Int) * 200000000000000000000 * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G025082P03AtanShifted.lo) = N3.frac (3037388259104028198068360085945485870963326922987322492953299699474308116044592268478092774599030773016424582478189382984053934651475188372662948537127269991047039211) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G025082P03AtanPositive.lo = N3.frac (3037388259102009693964846495280054705828841273150669299290969840434137927721868391674125455401242533579550854670041562618612445916157685967091946866078025323643860757) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_96ac9e982bc57b35
  have hBridge46 : q11EdgeS003G025082P03AtanPositive.hi = N3.frac (3037388259104028198068360085945485870963326922987322492953299699474308116044592268478092774599030773016424582478189382984053934651475188372662948537127269991047039211) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8ded54d6ae0db16d
  have hInt47 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt48 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt49 : (3037388259102009693964846495280054705828841273150669299290969840434137927721868391674125455401242533579550854670041562618612445916157685967091946866078025323643860757 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) = (3037388259102009693964846495280054705828841273150669299290969840434137927721868391674125455401242533579550854670041562618612445916157685967091946866078025323643860757 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G025082P03AtanShifted.hi) = q11EdgeS003G025082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt52 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt53 : (3037388259104028198068360085945485870963326922987322492953299699474308116044592268478092774599030773016424582478189382984053934651475188372662948537127269991047039211 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) = (3037388259104028198068360085945485870963326922987322492953299699474308116044592268478092774599030773016424582478189382984053934651475188372662948537127269991047039211 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G025082P03AtanShifted.lo) = q11EdgeS003G025082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G025082P03AtanValue_exact : atanI q11EdgeS003G025082P03AtanArgument = q11EdgeS003G025082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G025082P03AtanArgument q11EdgeS003G025082P03AtanMagnitude q11EdgeS003G025082P03AtanPositive q11EdgeS003G025082P03AtanValue
    q11EdgeS003G025082P03AtanMagnitude_exact q11EdgeS003G025082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P03AtanArgument = N3.frac (2202634687753524766959) (451575167412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (451575167412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451575167412499999999 rfl
  have hInt7 : (0 : Int) * 451575167412500000000 ≤ (2202634687753524766959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2202634687753524766959 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G025082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G025082P03AtanPositive.lo = N3.frac (3037388259102009693964846495280054705828841273150669299290969840434137927721868391674125455401242533579550854670041562618612445916157685967091946866078025323643860757) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_96ac9e982bc57b35
  have hBridge10 : q11EdgeS003G025082P03AtanPositive.hi = N3.frac (3037388259104028198068360085945485870963326922987322492953299699474308116044592268478092774599030773016424582478189382984053934651475188372662948537127269991047039211) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8ded54d6ae0db16d
  have hInt11 : 0 < ((43392181396484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt12 : (1504772324122 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) ≤ (3037388259102009693964846495280054705828841273150669299290969840434137927721868391674125455401242533579550854670041562618612445916157685967091946866078025323643860757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 643794110055605887884162653395933704623973036394999529738245448730384996372931961684323535700809558987434373732636832744554081962115989357861516623410560638157586432 rfl
  have hInt13 : (3037388259102009693964846495280054705828841273150669299290969840434137927721868391674125455401242533579550854670041562618612445916157685967091946866078025323643860757 : Int) * 1099511627776 < ((1504772324122 : Int)+1) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1575573999934669839113691627160145465869170955655878397825686452253277724194245158869956584445891764259005085111488188220178463247378025977079155376589439361842413567 rfl
  have hBridge14 : (rdn q11EdgeS003G025082P03AtanPositive.lo) = N3.frac (1504772324122) 1099511627776 := root129_rdn_cert (1504772324122 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((43392181396484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt16 : ((1504772324124 : Int)-1) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) < (3037388259104028198068360085945485870963326922987322492953299699474308116044592268478092774599030773016424582478189382984053934651475188372662948537127269991047039211 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 643794732592093834373087762738429338542530516001391808080466282533319270717150426997165057740378294646761520521526268033536226884789752101091942735167029471908724735 rfl
  have hInt17 : (3037388259104028198068360085945485870963326922987322492953299699474308116044592268478092774599030773016424582478189382984053934651475188372662948537127269991047039211 : Int) * 1099511627776 ≤ (1504772324124 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1575573377398181892624766517817649831950613476049486119483465618450343449850026693557115062406323028599677938322598752931196318324704263233848729264832970528091275264 rfl
  have hBridge18 : (rup q11EdgeS003G025082P03AtanPositive.hi) = N3.frac (1504772324124) 1099511627776 := root129_rup_cert (1504772324124 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G025082P03AtanValue.lo = N3.frac (752386162061) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G025082P03AtanValue.hi = N3.frac (376193081031) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1504772324122 : Int) * 549755813888 = (752386162061 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G025082P03AtanPositive.lo) = q11EdgeS003G025082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1504772324124 : Int) * 274877906944 = (376193081031 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G025082P03AtanPositive.hi) = q11EdgeS003G025082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G025082P03 : EV := ⟨⟨((-296613544601 : Rat) / 1099511627776), ((-296613544585 : Rat) / 1099511627776)⟩, ⟨((618491350359 : Rat) / 1099511627776), ((618491350367 : Rat) / 1099511627776)⟩, ⟨((752386162061 : Rat) / 549755813888), ((376193081031 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G025082P03AtU_exact : edge q11EdgeS003G025082P03U q11EdgeS003G025082Y = q11EdgeS003G025082P03 := by
  refine q11Edge082_exact q11EdgeS003G025082P03U q11EdgeS003G025082Y q11EdgeS003G025082P03LogArgument q11EdgeS003G025082P03AtanArgument q11EdgeS003G025082P03LogValue q11EdgeS003G025082P03AtanValue q11EdgeS003G025082P03
    q11EdgeS003G025082P03LogArgument_exact q11EdgeS003G025082P03AtanArgument_exact q11EdgeS003G025082P03LogValue_exact q11EdgeS003G025082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P03U = N3.frac (2202634687753524766959) (1281108503929921611250) := rfl
  have hBridge5 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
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
  have hInt17 : 0 < (1281108503929921611250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1281108503929921611249 rfl
  have hInt18 : (0 : Int) * 1281108503929921611250 ≤ (2202634687753524766959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2202634687753524766959 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G025082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1024886803143937289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1024886803143937288 rfl
  have hInt22 : (0 : Int) * 1024886803143937289 ≤ (361260133930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361260133930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G025082P03LogValue.lo = N3.frac (618491350359) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G025082P03LogValue.hi = N3.frac (618491350367) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (618491350359 : Int) * (1099511627776 : Int) = (618491350359 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P03LogValue.lo) = N3.frac (618491350359) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (618491350367 : Int) * (1099511627776 : Int) = (618491350367 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P03LogValue.hi) = N3.frac (618491350367) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G025082P03AtanValue.lo = N3.frac (752386162061) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G025082P03AtanValue.hi = N3.frac (376193081031) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((618491350359 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-481020277417 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P03LogValue.lo) - (1 : Rat)) = N3.frac (-481020277417) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1281108503929921611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1408593696513664203817568174080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2202634687753524766959 : Int) * (-481020277417 : Int) * (1408593696513664203817568174080000 : Int) = (-1059511948551507655922198455464903 : Int) * 1281108503929921611250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P03LogValue.lo) - (1 : Rat))) = N3.frac (-1059511948551507655922198455464903) (1408593696513664203817568174080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4401855301605200636929900544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (361260133930000000 : Int) * (752386162061 : Int) * (4401855301605200636929900544 : Int) = (2123493169322152693982265625 : Int) * 1024886803143937289 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G025082Y * q11EdgeS003G025082P03AtanValue.lo) = N3.frac (2123493169322152693982265625) (4401855301605200636929900544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1408593696513664203817568174080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4401855301605200636929900544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1408593696513664203817568174080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1059511948551507655922198455464903 : Int) * 4401855301605200636929900544 + (2123493169322152693982265625 : Int) * 1408593696513664203817568174080000) * (1408593696513664203817568174080000 : Int) = (-379994134368418793847873455464903 : Int) * 1408593696513664203817568174080000 * 4401855301605200636929900544 := rfl
  have hBridge57 : ((q11EdgeS003G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P03AtanValue.lo)) = N3.frac (-379994134368418793847873455464903) (1408593696513664203817568174080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((618491350367 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-481020277409 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P03LogValue.hi) - (1 : Rat)) = N3.frac (-481020277409) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1281108503929921611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1408593696513664203817568174080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2202634687753524766959 : Int) * (-481020277409 : Int) * (1408593696513664203817568174080000 : Int) = (-1059511948533886578420170257329231 : Int) * 1281108503929921611250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P03LogValue.hi) - (1 : Rat))) = N3.frac (-1059511948533886578420170257329231) (1408593696513664203817568174080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2200927650802600318464950272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (361260133930000000 : Int) * (376193081031 : Int) * (2200927650802600318464950272 : Int) = (1061746584662487519389296875 : Int) * 1024886803143937289 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G025082Y * q11EdgeS003G025082P03AtanValue.hi) = N3.frac (1061746584662487519389296875) (2200927650802600318464950272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1408593696513664203817568174080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2200927650802600318464950272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1408593696513664203817568174080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1059511948533886578420170257329231 : Int) * 2200927650802600318464950272 + (1061746584662487519389296875 : Int) * 1408593696513664203817568174080000) * (1408593696513664203817568174080000 : Int) = (-379994134349894566011020257329231 : Int) * 1408593696513664203817568174080000 * 2200927650802600318464950272 := rfl
  have hBridge77 : ((q11EdgeS003G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P03AtanValue.hi)) = N3.frac (-379994134349894566011020257329231) (1408593696513664203817568174080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1408593696513664203817568174080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-296613544601 : Int) * 1408593696513664203817568174080000 ≤ (-379994134368418793847873455464903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 790981814033494535558871774134272 rfl
  have hInt80 : (-379994134368418793847873455464903 : Int) * 1099511627776 < ((-296613544601 : Int)+1) * 1408593696513664203817568174080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 617611882480169668258696399945727 rfl
  have hBridge81 : (rdn ((q11EdgeS003G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P03AtanValue.lo))) = N3.frac (-296613544601) 1099511627776 := root129_rdn_cert (-296613544601 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1408593696513664203817568174080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-296613544585 : Int)-1) * 1408593696513664203817568174080000 < (-379994134349894566011020257329231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29680268520482721999518374559743 rfl
  have hInt84 : (-379994134349894566011020257329231 : Int) * 1099511627776 ≤ (-296613544585 : Int) * 1408593696513664203817568174080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1378913427993181481818049799520256 rfl
  have hBridge85 : (rup ((q11EdgeS003G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P03AtanValue.hi))) = N3.frac (-296613544585) 1099511627776 := root129_rup_cert (-296613544585 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G025082P03.g.lo = N3.frac (-296613544601) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-296613544601 : Int) * 1099511627776 = (-296613544601 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P03AtanValue.lo))) = q11EdgeS003G025082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G025082P03.g.hi = N3.frac (-296613544585) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-296613544585 : Int) * 1099511627776 = (-296613544585 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G025082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P03AtanValue.hi))) = q11EdgeS003G025082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G025082P03.l.lo = N3.frac (618491350359) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (618491350359 : Int) * 1099511627776 = (618491350359 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P03LogValue.lo) = q11EdgeS003G025082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G025082P03.l.hi = N3.frac (618491350367) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (618491350367 : Int) * 1099511627776 = (618491350367 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P03LogValue.hi) = q11EdgeS003G025082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G025082P03.a.lo = N3.frac (752386162061) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (752386162061 : Int) * 549755813888 = (752386162061 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G025082P03AtanValue.lo = q11EdgeS003G025082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G025082P03.a.hi = N3.frac (376193081031) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (376193081031 : Int) * 274877906944 = (376193081031 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G025082P03AtanValue.hi = q11EdgeS003G025082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G025082P03_exact : edge (q11EdgeS003G025082X - pinnedEdge 3) q11EdgeS003G025082Y = q11EdgeS003G025082P03 := by
  rw [q11EdgeS003G025082P03U_exact]
  exact q11EdgeS003G025082P03AtU_exact

end Li2Lean.P0.Q11Data
end
