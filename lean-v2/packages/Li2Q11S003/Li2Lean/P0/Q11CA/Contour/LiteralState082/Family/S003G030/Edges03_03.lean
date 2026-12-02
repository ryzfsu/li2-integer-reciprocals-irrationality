/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G030.Coordinates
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
def q11EdgeS003G030082P03U : Rat := ((133789294446687339 : Rat) / 79029677682211250)
def q11EdgeS003G030082P03LogArgument : Rat := ((18994122894602184997716388361963421 : Rat) / 6245689954554198931944689626562500)
def q11EdgeS003G030082P03AtanArgument : Rat := ((44596431482229113 : Rat) / 11027982519531250)
theorem q11EdgeS003G030082P03U_exact : q11EdgeS003G030082X - pinnedEdge 3 = q11EdgeS003G030082P03U := by
  have hBridge1 : q11EdgeS003G030082X = N3.frac (732731371992277481) (316118710728845000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79029677682211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((732731371992277481 : Int) * 32 - (20 : Int) * 316118710728845000) * (79029677682211250 : Int) = (133789294446687339 : Int) * 316118710728845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G030082X - pinnedEdge 3) = N3.frac (133789294446687339) (79029677682211250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G030082P03U = N3.frac (133789294446687339) (79029677682211250) := rfl
  have hInt9 : (79029677682211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79029677682211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (133789294446687339 : Int) * 79029677682211250 = (133789294446687339 : Int) * 79029677682211250 := rfl
  have hBridge12 : (q11EdgeS003G030082X - pinnedEdge 3) = q11EdgeS003G030082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G030082P03LogArgument_exact : q11EdgeS003G030082P03U ^ 2 + q11EdgeS003G030082Y ^ 2 = q11EdgeS003G030082P03LogArgument := by
  have hBridge1 : q11EdgeS003G030082P03U = N3.frac (133789294446687339) (79029677682211250) := rfl
  have hInt2 : (79029677682211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (79029677682211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6245689954554198931944689626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (133789294446687339 : Int) * (133789294446687339 : Int) * (6245689954554198931944689626562500 : Int) = (17899575308542403646626910822900921 : Int) * 79029677682211250 * 79029677682211250 := rfl
  have hBridge6 : (q11EdgeS003G030082P03U * q11EdgeS003G030082P03U) = N3.frac (17899575308542403646626910822900921) (6245689954554198931944689626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P03U ^ 2) = (q11EdgeS003G030082P03U * q11EdgeS003G030082P03U) := pow_two q11EdgeS003G030082P03U
  have hBridge8 : (q11EdgeS003G030082P03U ^ 2) = N3.frac (17899575308542403646626910822900921) (6245689954554198931944689626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
  have hInt10 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3997241570914687316444601361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26467158046875 : Int) * (26467158046875 : Int) * (3997241570914687316444601361 : Int) = (700510455078260064697265625 : Int) * 63223742145769 * 63223742145769 := rfl
  have hBridge14 : (q11EdgeS003G030082Y * q11EdgeS003G030082Y) = N3.frac (700510455078260064697265625) (3997241570914687316444601361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G030082Y ^ 2) = (q11EdgeS003G030082Y * q11EdgeS003G030082Y) := pow_two q11EdgeS003G030082Y
  have hBridge16 : (q11EdgeS003G030082Y ^ 2) = N3.frac (700510455078260064697265625) (3997241570914687316444601361) := hBridge15.trans hBridge14
  have hInt17 : (6245689954554198931944689626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3997241570914687316444601361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6245689954554198931944689626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((17899575308542403646626910822900921 : Int) * 3997241570914687316444601361 + (700510455078260064697265625 : Int) * 6245689954554198931944689626562500) * (6245689954554198931944689626562500 : Int) = (18994122894602184997716388361963421 : Int) * 6245689954554198931944689626562500 * 3997241570914687316444601361 := rfl
  have hBridge21 : ((q11EdgeS003G030082P03U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = N3.frac (18994122894602184997716388361963421) (6245689954554198931944689626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G030082P03LogArgument = N3.frac (18994122894602184997716388361963421) (6245689954554198931944689626562500) := rfl
  have hInt23 : (6245689954554198931944689626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6245689954554198931944689626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18994122894602184997716388361963421 : Int) * 6245689954554198931944689626562500 = (18994122894602184997716388361963421 : Int) * 6245689954554198931944689626562500 := rfl
  have hBridge26 : ((q11EdgeS003G030082P03U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = q11EdgeS003G030082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G030082P03AtanArgument_exact : q11EdgeS003G030082P03U / q11EdgeS003G030082Y = q11EdgeS003G030082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G030082P03U = N3.frac (133789294446687339) (79029677682211250) := rfl
  have hBridge2 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
  have hInt3 : (79029677682211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11027982519531250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26467158046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (133789294446687339 : Int) * 63223742145769 * (11027982519531250 : Int) = (44596431482229113 : Int) * 79029677682211250 * (26467158046875 : Int) := rfl
  have hBridge8 : (q11EdgeS003G030082P03U / q11EdgeS003G030082Y) = N3.frac (44596431482229113) (11027982519531250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G030082P03AtanArgument = N3.frac (44596431482229113) (11027982519531250) := rfl
  have hInt10 : (11027982519531250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11027982519531250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (44596431482229113 : Int) * 11027982519531250 = (44596431482229113 : Int) * 11027982519531250 := rfl
  have hBridge13 : (q11EdgeS003G030082P03U / q11EdgeS003G030082Y) = q11EdgeS003G030082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G030082P03LogK : Int := 2
def q11EdgeS003G030082P03LogDown : Rat := ((104493354287 : Rat) / 137438953472)
def q11EdgeS003G030082P03LogUp : Rat := ((835946834297 : Rat) / 1099511627776)
def q11EdgeS003G030082P03LogY : Rat := ((-32945599185 : Rat) / 241932307759)
theorem q11EdgeS003G030082P03LogK_exact : logRed q11EdgeS003G030082P03LogArgument = q11EdgeS003G030082P03LogK := by
  have hBridge1 : q11EdgeS003G030082P03LogArgument = N3.frac (18994122894602184997716388361963421) (6245689954554198931944689626562500) := rfl
  have hInt2 : (6245689954554198931944689626562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2302458144830147941264723298482519 : Int) * 18994122894602184997716388361963421 + (7002136398188075986594675409147719 : Int) * 6245689954554198931944689626562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G030082P03LogArgument.num = (18994122894602184997716388361963421 : Int) ∧ q11EdgeS003G030082P03LogArgument.den = (6245689954554198931944689626562500 : Nat) := N3.canonical hInt2 (-2302458144830147941264723298482519) (7002136398188075986594675409147719) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 113 ≤ 18994122894602184997716388361963421 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (18994122894602184997716388361963421 : Nat) < 2 ^ (113 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 18994122894602184997716388361963421 = 113 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 112 ≤ 6245689954554198931944689626562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6245689954554198931944689626562500 : Nat) < 2 ^ (112 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6245689954554198931944689626562500 = 112 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6245689954554198931944689626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12491379909108397863889379253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18994122894602184997716388361963421 : Int) * 1 * (12491379909108397863889379253125000 : Int) = (18994122894602184997716388361963421 : Int) * 6245689954554198931944689626562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G030082P03LogArgument / pow2z (1 : Int)) = N3.frac (18994122894602184997716388361963421) (12491379909108397863889379253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12491379909108397863889379253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12491379909108397863889379253124999 rfl
  have hInt41 : (4 : Int) * 12491379909108397863889379253125000 < (18994122894602184997716388361963421 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7016849047372963537591648073390262 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G030082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (113 : Int) - 112 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G030082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G030082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 18994122894602184997716388361963421 : Int) - (Nat.log2 6245689954554198931944689626562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G030082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G030082P03LogDown_exact : rdn (q11EdgeS003G030082P03LogArgument / pow2z q11EdgeS003G030082P03LogK) = q11EdgeS003G030082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G030082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G030082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G030082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P03LogArgument = N3.frac (18994122894602184997716388361963421) (6245689954554198931944689626562500) := rfl
  have hInt10 : (6245689954554198931944689626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24982759818216795727778758506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18994122894602184997716388361963421 : Int) * 1 * (24982759818216795727778758506250000 : Int) = (18994122894602184997716388361963421 : Int) * 6245689954554198931944689626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P03LogArgument / pow2z q11EdgeS003G030082P03LogK) = N3.frac (18994122894602184997716388361963421) (24982759818216795727778758506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24982759818216795727778758506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (835946834296 : Int) * 24982759818216795727778758506250000 ≤ (18994122894602184997716388361963421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5794490351882449481414076729581696 rfl
  have hInt18 : (18994122894602184997716388361963421 : Int) * 1099511627776 < ((835946834296 : Int)+1) * 24982759818216795727778758506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19188269466334346246364681776668303 rfl
  have hBridge19 : (rdn (q11EdgeS003G030082P03LogArgument / pow2z q11EdgeS003G030082P03LogK)) = N3.frac (835946834296) 1099511627776 := root129_rdn_cert (835946834296 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G030082P03LogDown = N3.frac (104493354287) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (835946834296 : Int) * 137438953472 = (104493354287 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G030082P03LogArgument / pow2z q11EdgeS003G030082P03LogK)) = q11EdgeS003G030082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G030082P03LogUp_exact : rup (q11EdgeS003G030082P03LogArgument / pow2z q11EdgeS003G030082P03LogK) = q11EdgeS003G030082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G030082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G030082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G030082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P03LogArgument = N3.frac (18994122894602184997716388361963421) (6245689954554198931944689626562500) := rfl
  have hInt10 : (6245689954554198931944689626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24982759818216795727778758506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18994122894602184997716388361963421 : Int) * 1 * (24982759818216795727778758506250000 : Int) = (18994122894602184997716388361963421 : Int) * 6245689954554198931944689626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P03LogArgument / pow2z q11EdgeS003G030082P03LogK) = N3.frac (18994122894602184997716388361963421) (24982759818216795727778758506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24982759818216795727778758506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((835946834297 : Int)-1) * 24982759818216795727778758506250000 < (18994122894602184997716388361963421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5794490351882449481414076729581695 rfl
  have hInt18 : (18994122894602184997716388361963421 : Int) * 1099511627776 ≤ (835946834297 : Int) * 24982759818216795727778758506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19188269466334346246364681776668304 rfl
  have hBridge19 : (rup (q11EdgeS003G030082P03LogArgument / pow2z q11EdgeS003G030082P03LogK)) = N3.frac (835946834297) 1099511627776 := root129_rup_cert (835946834297 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G030082P03LogUp = N3.frac (835946834297) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (835946834297 : Int) * 1099511627776 = (835946834297 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G030082P03LogArgument / pow2z q11EdgeS003G030082P03LogK)) = q11EdgeS003G030082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G030082P03LogY_exact : logCoordinate q11EdgeS003G030082P03LogDown = q11EdgeS003G030082P03LogY := by
  have hBridge1 : q11EdgeS003G030082P03LogDown = N3.frac (104493354287) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((104493354287 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-32945599185 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G030082P03LogDown - (1 : Rat)) = N3.frac (-32945599185) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((104493354287 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (241932307759 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G030082P03LogDown + (1 : Rat)) = N3.frac (241932307759) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-32945599185 : Int) * 137438953472 * (241932307759 : Int) = (-32945599185 : Int) * 137438953472 * (241932307759 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G030082P03LogDown - (1 : Rat)) / (q11EdgeS003G030082P03LogDown + (1 : Rat))) = N3.frac (-32945599185) (241932307759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G030082P03LogDown = ((q11EdgeS003G030082P03LogDown - (1 : Rat)) / (q11EdgeS003G030082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G030082P03LogDown = N3.frac (-32945599185) (241932307759) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G030082P03LogY = N3.frac (-32945599185) (241932307759) := rfl
  have hInt23 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-32945599185 : Int) * 241932307759 = (-32945599185 : Int) * 241932307759 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G030082P03LogDown = q11EdgeS003G030082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G030082P03LogH0 : Rat := ((53227463281426044589753085536044609927586912183080883824988389910031457612038633028383472475617337131827937135322652 : Rat) / 52896800777137067341876458509027676873608769038346675044167962943375667006255177707806677885751456816266432523568877)
def q11EdgeS003G030082P03LogH1 : Rat := ((913926740013883645903330942842321190145673272675445094574224189343074206191610462223556854637 : Rat) / 2711208547139427819246902321953697953902835913162086693496301929133430474079386273422165160551)
def q11EdgeS003G030082P03LogH2 : Rat := ((15647749251931221619890949163847635462742496063624547534033901902452832 : Rat) / 77201179971496590451141548204946468331660239910960809848346369258514785)
def q11EdgeS003G030082P03LogH3 : Rat := ((38236754514999070297993452005687872167916948471 : Rat) / 263794780166790476292817652826236010695351853197)
def q11EdgeS003G030082P03LogH4 : Rat := ((653612369464478461600916 : Rat) / 5794592912221953668606019)
def q11EdgeS003G030082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082P03LogP1 : Rat := ((1085412505658672664225 : Rat) / 58531241537595491602081)
def q11EdgeS003G030082P03LogP2 : Rat := ((1178120307440238118336811945847259594850625 : Rat) / 3425906235932343847958670815925142996043530561)
def q11EdgeS003G030082P03LogP3 : Rat := ((1278746514866074635499683219229307134496122884321080259656390625 : Rat) / 200522545380510624548419605727133683978338285483015090515185374697441)
def q11EdgeS003G030082P03LogP4 : Rat := ((1387967458803081183449944038922418536421101134138130612088450802497695221016062890625 : Rat) / 11736833537400120429640269792007350449795826463905137201282692333910954433244096421740974721)
def q11EdgeS003G030082P03LogP5 : Rat := ((1506517237232152872994196714138540421319447632328221244215040256533613508003569662999522621313123525390625 : Rat) / 686971438664117757686707253363995803553360636861645130443739778485398272808508801400086725788979958652810811994401)
def q11EdgeS003G030082P03LogP6 : Rat := ((1635192649282132038768166403643457678413470204885028164668661330102356989010614769441477252941924764952140225191192402587890625 : Rat) / 40209291205878942812765485530831192812019523341918848459398708486772957160524785876678929125376599552952364175122345071522681342291948481)
theorem q11EdgeS003G030082P03LogH6_exact : hsum (q11EdgeS003G030082P03LogY ^ 2) 6 0 = q11EdgeS003G030082P03LogH6 := by
  have hBridge1 : q11EdgeS003G030082P03LogY = N3.frac (-32945599185) (241932307759) := rfl
  have hInt2 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-32945599185 : Int) * (-32945599185 : Int) * (58531241537595491602081 : Int) = (1085412505658672664225 : Int) * 241932307759 * 241932307759 := rfl
  have hBridge6 : (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogY) = N3.frac (1085412505658672664225) (58531241537595491602081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P03LogY ^ 2) = (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogY) := pow_two q11EdgeS003G030082P03LogY
  have hBridge8 : (q11EdgeS003G030082P03LogY ^ 2) = N3.frac (1085412505658672664225) (58531241537595491602081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G030082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G030082P03LogH5_exact : hsum (q11EdgeS003G030082P03LogY ^ 2) 5 1 = q11EdgeS003G030082P03LogH5 := by
  have hBridge1 : q11EdgeS003G030082P03LogY = N3.frac (-32945599185) (241932307759) := rfl
  have hInt2 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-32945599185 : Int) * (-32945599185 : Int) * (58531241537595491602081 : Int) = (1085412505658672664225 : Int) * 241932307759 * 241932307759 := rfl
  have hBridge6 : (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogY) = N3.frac (1085412505658672664225) (58531241537595491602081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P03LogY ^ 2) = (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogY) := pow_two q11EdgeS003G030082P03LogY
  have hBridge8 : (q11EdgeS003G030082P03LogY ^ 2) = N3.frac (1085412505658672664225) (58531241537595491602081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1085412505658672664225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 58531241537595491602081 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G030082P03LogY ^ 2) * q11EdgeS003G030082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082P03LogY ^ 2) * q11EdgeS003G030082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082P03LogY ^ 2) * q11EdgeS003G030082P03LogH6)) = q11EdgeS003G030082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P03LogY ^ 2) 5 0 q11EdgeS003G030082P03LogH6 q11EdgeS003G030082P03LogH5 q11EdgeS003G030082P03LogH6_exact hBridge32
theorem q11EdgeS003G030082P03LogH4_exact : hsum (q11EdgeS003G030082P03LogY ^ 2) 4 2 = q11EdgeS003G030082P03LogH4 := by
  have hBridge1 : q11EdgeS003G030082P03LogY = N3.frac (-32945599185) (241932307759) := rfl
  have hInt2 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-32945599185 : Int) * (-32945599185 : Int) * (58531241537595491602081 : Int) = (1085412505658672664225 : Int) * 241932307759 * 241932307759 := rfl
  have hBridge6 : (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogY) = N3.frac (1085412505658672664225) (58531241537595491602081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P03LogY ^ 2) = (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogY) := pow_two q11EdgeS003G030082P03LogY
  have hBridge8 : (q11EdgeS003G030082P03LogY ^ 2) = N3.frac (1085412505658672664225) (58531241537595491602081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P03LogH4 = N3.frac (653612369464478461600916) (5794592912221953668606019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (643843656913550407622891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1085412505658672664225 : Int) * (1 : Int) * (643843656913550407622891 : Int) = (1085412505658672664225 : Int) * 58531241537595491602081 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G030082P03LogY ^ 2) * q11EdgeS003G030082P03LogH5) = N3.frac (1085412505658672664225) (643843656913550407622891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (643843656913550407622891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5794592912221953668606019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 643843656913550407622891 + (1085412505658672664225 : Int) * 9) * (5794592912221953668606019 : Int) = (653612369464478461600916 : Int) * 9 * 643843656913550407622891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082P03LogY ^ 2) * q11EdgeS003G030082P03LogH5)) = N3.frac (653612369464478461600916) (5794592912221953668606019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5794592912221953668606019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5794592912221953668606019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (653612369464478461600916 : Int) * 5794592912221953668606019 = (653612369464478461600916 : Int) * 5794592912221953668606019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082P03LogY ^ 2) * q11EdgeS003G030082P03LogH5)) = q11EdgeS003G030082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P03LogY ^ 2) 4 1 q11EdgeS003G030082P03LogH5 q11EdgeS003G030082P03LogH4 q11EdgeS003G030082P03LogH5_exact hBridge32
theorem q11EdgeS003G030082P03LogH3_exact : hsum (q11EdgeS003G030082P03LogY ^ 2) 3 3 = q11EdgeS003G030082P03LogH3 := by
  have hBridge1 : q11EdgeS003G030082P03LogY = N3.frac (-32945599185) (241932307759) := rfl
  have hInt2 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-32945599185 : Int) * (-32945599185 : Int) * (58531241537595491602081 : Int) = (1085412505658672664225 : Int) * 241932307759 * 241932307759 := rfl
  have hBridge6 : (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogY) = N3.frac (1085412505658672664225) (58531241537595491602081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P03LogY ^ 2) = (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogY) := pow_two q11EdgeS003G030082P03LogY
  have hBridge8 : (q11EdgeS003G030082P03LogY ^ 2) = N3.frac (1085412505658672664225) (58531241537595491602081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P03LogH3 = N3.frac (38236754514999070297993452005687872167916948471) (263794780166790476292817652826236010695351853197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P03LogH4 = N3.frac (653612369464478461600916) (5794592912221953668606019) := rfl
  have hInt19 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5794592912221953668606019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37684968595255782327545378975176572956478836171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1085412505658672664225 : Int) * (653612369464478461600916 : Int) * (37684968595255782327545378975176572956478836171 : Int) = (78826559963326852921153290073042744491158900 : Int) * 58531241537595491602081 * 5794592912221953668606019 := rfl
  have hBridge23 : ((q11EdgeS003G030082P03LogY ^ 2) * q11EdgeS003G030082P03LogH4) = N3.frac (78826559963326852921153290073042744491158900) (37684968595255782327545378975176572956478836171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37684968595255782327545378975176572956478836171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (263794780166790476292817652826236010695351853197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37684968595255782327545378975176572956478836171 + (78826559963326852921153290073042744491158900 : Int) * 7) * (263794780166790476292817652826236010695351853197 : Int) = (38236754514999070297993452005687872167916948471 : Int) * 7 * 37684968595255782327545378975176572956478836171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082P03LogY ^ 2) * q11EdgeS003G030082P03LogH4)) = N3.frac (38236754514999070297993452005687872167916948471) (263794780166790476292817652826236010695351853197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (263794780166790476292817652826236010695351853197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (263794780166790476292817652826236010695351853197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38236754514999070297993452005687872167916948471 : Int) * 263794780166790476292817652826236010695351853197 = (38236754514999070297993452005687872167916948471 : Int) * 263794780166790476292817652826236010695351853197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082P03LogY ^ 2) * q11EdgeS003G030082P03LogH4)) = q11EdgeS003G030082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P03LogY ^ 2) 3 2 q11EdgeS003G030082P03LogH4 q11EdgeS003G030082P03LogH3 q11EdgeS003G030082P03LogH4_exact hBridge32
theorem q11EdgeS003G030082P03LogH2_exact : hsum (q11EdgeS003G030082P03LogY ^ 2) 2 4 = q11EdgeS003G030082P03LogH2 := by
  have hBridge1 : q11EdgeS003G030082P03LogY = N3.frac (-32945599185) (241932307759) := rfl
  have hInt2 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-32945599185 : Int) * (-32945599185 : Int) * (58531241537595491602081 : Int) = (1085412505658672664225 : Int) * 241932307759 * 241932307759 := rfl
  have hBridge6 : (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogY) = N3.frac (1085412505658672664225) (58531241537595491602081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P03LogY ^ 2) = (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogY) := pow_two q11EdgeS003G030082P03LogY
  have hBridge8 : (q11EdgeS003G030082P03LogY ^ 2) = N3.frac (1085412505658672664225) (58531241537595491602081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P03LogH2 = N3.frac (15647749251931221619890949163847635462742496063624547534033901902452832) (77201179971496590451141548204946468331660239910960809848346369258514785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P03LogH3 = N3.frac (38236754514999070297993452005687872167916948471) (263794780166790476292817652826236010695351853197) := rfl
  have hInt19 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (263794780166790476292817652826236010695351853197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15440235994299318090228309640989293666332047982192161969669273851702957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1085412505658672664225 : Int) * (38236754514999070297993452005687872167916948471 : Int) * (15440235994299318090228309640989293666332047982192161969669273851702957 : Int) = (41502651526380705932527904571668359282089616286477112872925610149975 : Int) * 58531241537595491602081 * 263794780166790476292817652826236010695351853197 := rfl
  have hBridge23 : ((q11EdgeS003G030082P03LogY ^ 2) * q11EdgeS003G030082P03LogH3) = N3.frac (41502651526380705932527904571668359282089616286477112872925610149975) (15440235994299318090228309640989293666332047982192161969669273851702957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15440235994299318090228309640989293666332047982192161969669273851702957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77201179971496590451141548204946468331660239910960809848346369258514785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15440235994299318090228309640989293666332047982192161969669273851702957 + (41502651526380705932527904571668359282089616286477112872925610149975 : Int) * 5) * (77201179971496590451141548204946468331660239910960809848346369258514785 : Int) = (15647749251931221619890949163847635462742496063624547534033901902452832 : Int) * 5 * 15440235994299318090228309640989293666332047982192161969669273851702957 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082P03LogY ^ 2) * q11EdgeS003G030082P03LogH3)) = N3.frac (15647749251931221619890949163847635462742496063624547534033901902452832) (77201179971496590451141548204946468331660239910960809848346369258514785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77201179971496590451141548204946468331660239910960809848346369258514785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77201179971496590451141548204946468331660239910960809848346369258514785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15647749251931221619890949163847635462742496063624547534033901902452832 : Int) * 77201179971496590451141548204946468331660239910960809848346369258514785 = (15647749251931221619890949163847635462742496063624547534033901902452832 : Int) * 77201179971496590451141548204946468331660239910960809848346369258514785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082P03LogY ^ 2) * q11EdgeS003G030082P03LogH3)) = q11EdgeS003G030082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P03LogY ^ 2) 2 3 q11EdgeS003G030082P03LogH3 q11EdgeS003G030082P03LogH2 q11EdgeS003G030082P03LogH3_exact hBridge32
theorem q11EdgeS003G030082P03LogH1_exact : hsum (q11EdgeS003G030082P03LogY ^ 2) 1 5 = q11EdgeS003G030082P03LogH1 := by
  have hBridge1 : q11EdgeS003G030082P03LogY = N3.frac (-32945599185) (241932307759) := rfl
  have hInt2 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-32945599185 : Int) * (-32945599185 : Int) * (58531241537595491602081 : Int) = (1085412505658672664225 : Int) * 241932307759 * 241932307759 := rfl
  have hBridge6 : (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogY) = N3.frac (1085412505658672664225) (58531241537595491602081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P03LogY ^ 2) = (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogY) := pow_two q11EdgeS003G030082P03LogY
  have hBridge8 : (q11EdgeS003G030082P03LogY ^ 2) = N3.frac (1085412505658672664225) (58531241537595491602081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P03LogH1 = N3.frac (913926740013883645903330942842321190145673272675445094574224189343074206191610462223556854637) (2711208547139427819246902321953697953902835913162086693496301929133430474079386273422165160551) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P03LogH2 = N3.frac (15647749251931221619890949163847635462742496063624547534033901902452832) (77201179971496590451141548204946468331660239910960809848346369258514785) := rfl
  have hInt19 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77201179971496590451141548204946468331660239910960809848346369258514785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (903736182379809273082300773984565984634278637720695564498767309711143491359795424474055053517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1085412505658672664225 : Int) * (15647749251931221619890949163847635462742496063624547534033901902452832 : Int) * (903736182379809273082300773984565984634278637720695564498767309711143491359795424474055053517 : Int) = (3396852544691457607010056285918401837131544984916510025152293210643571610605012583167267040 : Int) * 58531241537595491602081 * 77201179971496590451141548204946468331660239910960809848346369258514785 := rfl
  have hBridge23 : ((q11EdgeS003G030082P03LogY ^ 2) * q11EdgeS003G030082P03LogH2) = N3.frac (3396852544691457607010056285918401837131544984916510025152293210643571610605012583167267040) (903736182379809273082300773984565984634278637720695564498767309711143491359795424474055053517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (903736182379809273082300773984565984634278637720695564498767309711143491359795424474055053517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2711208547139427819246902321953697953902835913162086693496301929133430474079386273422165160551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 903736182379809273082300773984565984634278637720695564498767309711143491359795424474055053517 + (3396852544691457607010056285918401837131544984916510025152293210643571610605012583167267040 : Int) * 3) * (2711208547139427819246902321953697953902835913162086693496301929133430474079386273422165160551 : Int) = (913926740013883645903330942842321190145673272675445094574224189343074206191610462223556854637 : Int) * 3 * 903736182379809273082300773984565984634278637720695564498767309711143491359795424474055053517 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082P03LogY ^ 2) * q11EdgeS003G030082P03LogH2)) = N3.frac (913926740013883645903330942842321190145673272675445094574224189343074206191610462223556854637) (2711208547139427819246902321953697953902835913162086693496301929133430474079386273422165160551) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2711208547139427819246902321953697953902835913162086693496301929133430474079386273422165160551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2711208547139427819246902321953697953902835913162086693496301929133430474079386273422165160551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (913926740013883645903330942842321190145673272675445094574224189343074206191610462223556854637 : Int) * 2711208547139427819246902321953697953902835913162086693496301929133430474079386273422165160551 = (913926740013883645903330942842321190145673272675445094574224189343074206191610462223556854637 : Int) * 2711208547139427819246902321953697953902835913162086693496301929133430474079386273422165160551 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082P03LogY ^ 2) * q11EdgeS003G030082P03LogH2)) = q11EdgeS003G030082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P03LogY ^ 2) 1 4 q11EdgeS003G030082P03LogH2 q11EdgeS003G030082P03LogH1 q11EdgeS003G030082P03LogH2_exact hBridge32
theorem q11EdgeS003G030082P03LogH0_exact : hsum (q11EdgeS003G030082P03LogY ^ 2) 0 6 = q11EdgeS003G030082P03LogH0 := by
  have hBridge1 : q11EdgeS003G030082P03LogY = N3.frac (-32945599185) (241932307759) := rfl
  have hInt2 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-32945599185 : Int) * (-32945599185 : Int) * (58531241537595491602081 : Int) = (1085412505658672664225 : Int) * 241932307759 * 241932307759 := rfl
  have hBridge6 : (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogY) = N3.frac (1085412505658672664225) (58531241537595491602081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P03LogY ^ 2) = (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogY) := pow_two q11EdgeS003G030082P03LogY
  have hBridge8 : (q11EdgeS003G030082P03LogY ^ 2) = N3.frac (1085412505658672664225) (58531241537595491602081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P03LogH0 = N3.frac (53227463281426044589753085536044609927586912183080883824988389910031457612038633028383472475617337131827937135322652) (52896800777137067341876458509027676873608769038346675044167962943375667006255177707806677885751456816266432523568877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P03LogH1 = N3.frac (913926740013883645903330942842321190145673272675445094574224189343074206191610462223556854637) (2711208547139427819246902321953697953902835913162086693496301929133430474079386273422165160551) := rfl
  have hInt19 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2711208547139427819246902321953697953902835913162086693496301929133430474079386273422165160551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52896800777137067341876458509027676873608769038346675044167962943375667006255177707806677885751456816266432523568877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1085412505658672664225 : Int) * (913926740013883645903330942842321190145673272675445094574224189343074206191610462223556854637 : Int) * (52896800777137067341876458509027676873608769038346675044167962943375667006255177707806677885751456816266432523568877 : Int) = (330662504288977247876627027016933053978143144734208780820426966655790605783455320576794589865880315561504611753775 : Int) * 58531241537595491602081 * 2711208547139427819246902321953697953902835913162086693496301929133430474079386273422165160551 := rfl
  have hBridge23 : ((q11EdgeS003G030082P03LogY ^ 2) * q11EdgeS003G030082P03LogH1) = N3.frac (330662504288977247876627027016933053978143144734208780820426966655790605783455320576794589865880315561504611753775) (52896800777137067341876458509027676873608769038346675044167962943375667006255177707806677885751456816266432523568877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52896800777137067341876458509027676873608769038346675044167962943375667006255177707806677885751456816266432523568877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52896800777137067341876458509027676873608769038346675044167962943375667006255177707806677885751456816266432523568877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52896800777137067341876458509027676873608769038346675044167962943375667006255177707806677885751456816266432523568877 + (330662504288977247876627027016933053978143144734208780820426966655790605783455320576794589865880315561504611753775 : Int) * 1) * (52896800777137067341876458509027676873608769038346675044167962943375667006255177707806677885751456816266432523568877 : Int) = (53227463281426044589753085536044609927586912183080883824988389910031457612038633028383472475617337131827937135322652 : Int) * 1 * 52896800777137067341876458509027676873608769038346675044167962943375667006255177707806677885751456816266432523568877 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082P03LogY ^ 2) * q11EdgeS003G030082P03LogH1)) = N3.frac (53227463281426044589753085536044609927586912183080883824988389910031457612038633028383472475617337131827937135322652) (52896800777137067341876458509027676873608769038346675044167962943375667006255177707806677885751456816266432523568877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52896800777137067341876458509027676873608769038346675044167962943375667006255177707806677885751456816266432523568877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52896800777137067341876458509027676873608769038346675044167962943375667006255177707806677885751456816266432523568877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53227463281426044589753085536044609927586912183080883824988389910031457612038633028383472475617337131827937135322652 : Int) * 52896800777137067341876458509027676873608769038346675044167962943375667006255177707806677885751456816266432523568877 = (53227463281426044589753085536044609927586912183080883824988389910031457612038633028383472475617337131827937135322652 : Int) * 52896800777137067341876458509027676873608769038346675044167962943375667006255177707806677885751456816266432523568877 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082P03LogY ^ 2) * q11EdgeS003G030082P03LogH1)) = q11EdgeS003G030082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P03LogY ^ 2) 0 5 q11EdgeS003G030082P03LogH1 q11EdgeS003G030082P03LogH0 q11EdgeS003G030082P03LogH1_exact hBridge32
theorem q11EdgeS003G030082P03LogP0_exact : (q11EdgeS003G030082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G030082P03LogP0 := by
  have hBridge1 : q11EdgeS003G030082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G030082P03LogP1_exact : (q11EdgeS003G030082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G030082P03LogP1 := by
  have hBridge1 : q11EdgeS003G030082P03LogP1 = N3.frac (1085412505658672664225) (58531241537595491602081) := rfl
  have hBridge2 : q11EdgeS003G030082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082P03LogY = N3.frac (-32945599185) (241932307759) := rfl
  have hInt4 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-32945599185 : Int) * (-32945599185 : Int) * (58531241537595491602081 : Int) = (1085412505658672664225 : Int) * 241932307759 * 241932307759 := rfl
  have hBridge8 : (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogY) = N3.frac (1085412505658672664225) (58531241537595491602081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P03LogY ^ 2) = (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogY) := pow_two q11EdgeS003G030082P03LogY
  have hBridge10 : (q11EdgeS003G030082P03LogY ^ 2) = N3.frac (1085412505658672664225) (58531241537595491602081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1085412505658672664225 : Int) * (58531241537595491602081 : Int) = (1085412505658672664225 : Int) * 1 * 58531241537595491602081 := rfl
  have hBridge15 : (q11EdgeS003G030082P03LogP0 * (q11EdgeS003G030082P03LogY ^ 2)) = N3.frac (1085412505658672664225) (58531241537595491602081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1085412505658672664225 : Int) * 58531241537595491602081 = (1085412505658672664225 : Int) * 58531241537595491602081 := rfl
  have hBridge19 : (q11EdgeS003G030082P03LogP0 * (q11EdgeS003G030082P03LogY ^ 2)) = q11EdgeS003G030082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P03LogY ^ 2) 0 q11EdgeS003G030082P03LogP0 q11EdgeS003G030082P03LogP1 q11EdgeS003G030082P03LogP0_exact hBridge19
theorem q11EdgeS003G030082P03LogP2_exact : (q11EdgeS003G030082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G030082P03LogP2 := by
  have hBridge1 : q11EdgeS003G030082P03LogP2 = N3.frac (1178120307440238118336811945847259594850625) (3425906235932343847958670815925142996043530561) := rfl
  have hBridge2 : q11EdgeS003G030082P03LogP1 = N3.frac (1085412505658672664225) (58531241537595491602081) := rfl
  have hBridge3 : q11EdgeS003G030082P03LogY = N3.frac (-32945599185) (241932307759) := rfl
  have hInt4 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-32945599185 : Int) * (-32945599185 : Int) * (58531241537595491602081 : Int) = (1085412505658672664225 : Int) * 241932307759 * 241932307759 := rfl
  have hBridge8 : (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogY) = N3.frac (1085412505658672664225) (58531241537595491602081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P03LogY ^ 2) = (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogY) := pow_two q11EdgeS003G030082P03LogY
  have hBridge10 : (q11EdgeS003G030082P03LogY ^ 2) = N3.frac (1085412505658672664225) (58531241537595491602081) := hBridge9.trans hBridge8
  have hInt11 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3425906235932343847958670815925142996043530561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1085412505658672664225 : Int) * (1085412505658672664225 : Int) * (3425906235932343847958670815925142996043530561 : Int) = (1178120307440238118336811945847259594850625 : Int) * 58531241537595491602081 * 58531241537595491602081 := rfl
  have hBridge15 : (q11EdgeS003G030082P03LogP1 * (q11EdgeS003G030082P03LogY ^ 2)) = N3.frac (1178120307440238118336811945847259594850625) (3425906235932343847958670815925142996043530561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3425906235932343847958670815925142996043530561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3425906235932343847958670815925142996043530561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1178120307440238118336811945847259594850625 : Int) * 3425906235932343847958670815925142996043530561 = (1178120307440238118336811945847259594850625 : Int) * 3425906235932343847958670815925142996043530561 := rfl
  have hBridge19 : (q11EdgeS003G030082P03LogP1 * (q11EdgeS003G030082P03LogY ^ 2)) = q11EdgeS003G030082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P03LogY ^ 2) 1 q11EdgeS003G030082P03LogP1 q11EdgeS003G030082P03LogP2 q11EdgeS003G030082P03LogP1_exact hBridge19
theorem q11EdgeS003G030082P03LogP3_exact : (q11EdgeS003G030082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G030082P03LogP3 := by
  have hBridge1 : q11EdgeS003G030082P03LogP3 = N3.frac (1278746514866074635499683219229307134496122884321080259656390625) (200522545380510624548419605727133683978338285483015090515185374697441) := rfl
  have hBridge2 : q11EdgeS003G030082P03LogP2 = N3.frac (1178120307440238118336811945847259594850625) (3425906235932343847958670815925142996043530561) := rfl
  have hBridge3 : q11EdgeS003G030082P03LogY = N3.frac (-32945599185) (241932307759) := rfl
  have hInt4 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-32945599185 : Int) * (-32945599185 : Int) * (58531241537595491602081 : Int) = (1085412505658672664225 : Int) * 241932307759 * 241932307759 := rfl
  have hBridge8 : (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogY) = N3.frac (1085412505658672664225) (58531241537595491602081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P03LogY ^ 2) = (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogY) := pow_two q11EdgeS003G030082P03LogY
  have hBridge10 : (q11EdgeS003G030082P03LogY ^ 2) = N3.frac (1085412505658672664225) (58531241537595491602081) := hBridge9.trans hBridge8
  have hInt11 : (3425906235932343847958670815925142996043530561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (200522545380510624548419605727133683978338285483015090515185374697441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1178120307440238118336811945847259594850625 : Int) * (1085412505658672664225 : Int) * (200522545380510624548419605727133683978338285483015090515185374697441 : Int) = (1278746514866074635499683219229307134496122884321080259656390625 : Int) * 3425906235932343847958670815925142996043530561 * 58531241537595491602081 := rfl
  have hBridge15 : (q11EdgeS003G030082P03LogP2 * (q11EdgeS003G030082P03LogY ^ 2)) = N3.frac (1278746514866074635499683219229307134496122884321080259656390625) (200522545380510624548419605727133683978338285483015090515185374697441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (200522545380510624548419605727133683978338285483015090515185374697441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (200522545380510624548419605727133683978338285483015090515185374697441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1278746514866074635499683219229307134496122884321080259656390625 : Int) * 200522545380510624548419605727133683978338285483015090515185374697441 = (1278746514866074635499683219229307134496122884321080259656390625 : Int) * 200522545380510624548419605727133683978338285483015090515185374697441 := rfl
  have hBridge19 : (q11EdgeS003G030082P03LogP2 * (q11EdgeS003G030082P03LogY ^ 2)) = q11EdgeS003G030082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P03LogY ^ 2) 2 q11EdgeS003G030082P03LogP2 q11EdgeS003G030082P03LogP3 q11EdgeS003G030082P03LogP2_exact hBridge19
theorem q11EdgeS003G030082P03LogP4_exact : (q11EdgeS003G030082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G030082P03LogP4 := by
  have hBridge1 : q11EdgeS003G030082P03LogP4 = N3.frac (1387967458803081183449944038922418536421101134138130612088450802497695221016062890625) (11736833537400120429640269792007350449795826463905137201282692333910954433244096421740974721) := rfl
  have hBridge2 : q11EdgeS003G030082P03LogP3 = N3.frac (1278746514866074635499683219229307134496122884321080259656390625) (200522545380510624548419605727133683978338285483015090515185374697441) := rfl
  have hBridge3 : q11EdgeS003G030082P03LogY = N3.frac (-32945599185) (241932307759) := rfl
  have hInt4 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-32945599185 : Int) * (-32945599185 : Int) * (58531241537595491602081 : Int) = (1085412505658672664225 : Int) * 241932307759 * 241932307759 := rfl
  have hBridge8 : (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogY) = N3.frac (1085412505658672664225) (58531241537595491602081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P03LogY ^ 2) = (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogY) := pow_two q11EdgeS003G030082P03LogY
  have hBridge10 : (q11EdgeS003G030082P03LogY ^ 2) = N3.frac (1085412505658672664225) (58531241537595491602081) := hBridge9.trans hBridge8
  have hInt11 : (200522545380510624548419605727133683978338285483015090515185374697441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11736833537400120429640269792007350449795826463905137201282692333910954433244096421740974721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1278746514866074635499683219229307134496122884321080259656390625 : Int) * (1085412505658672664225 : Int) * (11736833537400120429640269792007350449795826463905137201282692333910954433244096421740974721 : Int) = (1387967458803081183449944038922418536421101134138130612088450802497695221016062890625 : Int) * 200522545380510624548419605727133683978338285483015090515185374697441 * 58531241537595491602081 := rfl
  have hBridge15 : (q11EdgeS003G030082P03LogP3 * (q11EdgeS003G030082P03LogY ^ 2)) = N3.frac (1387967458803081183449944038922418536421101134138130612088450802497695221016062890625) (11736833537400120429640269792007350449795826463905137201282692333910954433244096421740974721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11736833537400120429640269792007350449795826463905137201282692333910954433244096421740974721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11736833537400120429640269792007350449795826463905137201282692333910954433244096421740974721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1387967458803081183449944038922418536421101134138130612088450802497695221016062890625 : Int) * 11736833537400120429640269792007350449795826463905137201282692333910954433244096421740974721 = (1387967458803081183449944038922418536421101134138130612088450802497695221016062890625 : Int) * 11736833537400120429640269792007350449795826463905137201282692333910954433244096421740974721 := rfl
  have hBridge19 : (q11EdgeS003G030082P03LogP3 * (q11EdgeS003G030082P03LogY ^ 2)) = q11EdgeS003G030082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P03LogY ^ 2) 3 q11EdgeS003G030082P03LogP3 q11EdgeS003G030082P03LogP4 q11EdgeS003G030082P03LogP3_exact hBridge19
theorem q11EdgeS003G030082P03LogP5_exact : (q11EdgeS003G030082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G030082P03LogP5 := by
  have hBridge1 : q11EdgeS003G030082P03LogP5 = N3.frac (1506517237232152872994196714138540421319447632328221244215040256533613508003569662999522621313123525390625) (686971438664117757686707253363995803553360636861645130443739778485398272808508801400086725788979958652810811994401) := rfl
  have hBridge2 : q11EdgeS003G030082P03LogP4 = N3.frac (1387967458803081183449944038922418536421101134138130612088450802497695221016062890625) (11736833537400120429640269792007350449795826463905137201282692333910954433244096421740974721) := rfl
  have hBridge3 : q11EdgeS003G030082P03LogY = N3.frac (-32945599185) (241932307759) := rfl
  have hInt4 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-32945599185 : Int) * (-32945599185 : Int) * (58531241537595491602081 : Int) = (1085412505658672664225 : Int) * 241932307759 * 241932307759 := rfl
  have hBridge8 : (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogY) = N3.frac (1085412505658672664225) (58531241537595491602081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P03LogY ^ 2) = (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogY) := pow_two q11EdgeS003G030082P03LogY
  have hBridge10 : (q11EdgeS003G030082P03LogY ^ 2) = N3.frac (1085412505658672664225) (58531241537595491602081) := hBridge9.trans hBridge8
  have hInt11 : (11736833537400120429640269792007350449795826463905137201282692333910954433244096421740974721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (686971438664117757686707253363995803553360636861645130443739778485398272808508801400086725788979958652810811994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1387967458803081183449944038922418536421101134138130612088450802497695221016062890625 : Int) * (1085412505658672664225 : Int) * (686971438664117757686707253363995803553360636861645130443739778485398272808508801400086725788979958652810811994401 : Int) = (1506517237232152872994196714138540421319447632328221244215040256533613508003569662999522621313123525390625 : Int) * 11736833537400120429640269792007350449795826463905137201282692333910954433244096421740974721 * 58531241537595491602081 := rfl
  have hBridge15 : (q11EdgeS003G030082P03LogP4 * (q11EdgeS003G030082P03LogY ^ 2)) = N3.frac (1506517237232152872994196714138540421319447632328221244215040256533613508003569662999522621313123525390625) (686971438664117757686707253363995803553360636861645130443739778485398272808508801400086725788979958652810811994401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (686971438664117757686707253363995803553360636861645130443739778485398272808508801400086725788979958652810811994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (686971438664117757686707253363995803553360636861645130443739778485398272808508801400086725788979958652810811994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1506517237232152872994196714138540421319447632328221244215040256533613508003569662999522621313123525390625 : Int) * 686971438664117757686707253363995803553360636861645130443739778485398272808508801400086725788979958652810811994401 = (1506517237232152872994196714138540421319447632328221244215040256533613508003569662999522621313123525390625 : Int) * 686971438664117757686707253363995803553360636861645130443739778485398272808508801400086725788979958652810811994401 := rfl
  have hBridge19 : (q11EdgeS003G030082P03LogP4 * (q11EdgeS003G030082P03LogY ^ 2)) = q11EdgeS003G030082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P03LogY ^ 2) 4 q11EdgeS003G030082P03LogP4 q11EdgeS003G030082P03LogP5 q11EdgeS003G030082P03LogP4_exact hBridge19
theorem q11EdgeS003G030082P03LogP6_exact : (q11EdgeS003G030082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G030082P03LogP6 := by
  have hBridge1 : q11EdgeS003G030082P03LogP6 = N3.frac (1635192649282132038768166403643457678413470204885028164668661330102356989010614769441477252941924764952140225191192402587890625) (40209291205878942812765485530831192812019523341918848459398708486772957160524785876678929125376599552952364175122345071522681342291948481) := rfl
  have hBridge2 : q11EdgeS003G030082P03LogP5 = N3.frac (1506517237232152872994196714138540421319447632328221244215040256533613508003569662999522621313123525390625) (686971438664117757686707253363995803553360636861645130443739778485398272808508801400086725788979958652810811994401) := rfl
  have hBridge3 : q11EdgeS003G030082P03LogY = N3.frac (-32945599185) (241932307759) := rfl
  have hInt4 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-32945599185 : Int) * (-32945599185 : Int) * (58531241537595491602081 : Int) = (1085412505658672664225 : Int) * 241932307759 * 241932307759 := rfl
  have hBridge8 : (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogY) = N3.frac (1085412505658672664225) (58531241537595491602081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P03LogY ^ 2) = (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogY) := pow_two q11EdgeS003G030082P03LogY
  have hBridge10 : (q11EdgeS003G030082P03LogY ^ 2) = N3.frac (1085412505658672664225) (58531241537595491602081) := hBridge9.trans hBridge8
  have hInt11 : (686971438664117757686707253363995803553360636861645130443739778485398272808508801400086725788979958652810811994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40209291205878942812765485530831192812019523341918848459398708486772957160524785876678929125376599552952364175122345071522681342291948481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1506517237232152872994196714138540421319447632328221244215040256533613508003569662999522621313123525390625 : Int) * (1085412505658672664225 : Int) * (40209291205878942812765485530831192812019523341918848459398708486772957160524785876678929125376599552952364175122345071522681342291948481 : Int) = (1635192649282132038768166403643457678413470204885028164668661330102356989010614769441477252941924764952140225191192402587890625 : Int) * 686971438664117757686707253363995803553360636861645130443739778485398272808508801400086725788979958652810811994401 * 58531241537595491602081 := rfl
  have hBridge15 : (q11EdgeS003G030082P03LogP5 * (q11EdgeS003G030082P03LogY ^ 2)) = N3.frac (1635192649282132038768166403643457678413470204885028164668661330102356989010614769441477252941924764952140225191192402587890625) (40209291205878942812765485530831192812019523341918848459398708486772957160524785876678929125376599552952364175122345071522681342291948481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40209291205878942812765485530831192812019523341918848459398708486772957160524785876678929125376599552952364175122345071522681342291948481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40209291205878942812765485530831192812019523341918848459398708486772957160524785876678929125376599552952364175122345071522681342291948481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1635192649282132038768166403643457678413470204885028164668661330102356989010614769441477252941924764952140225191192402587890625 : Int) * 40209291205878942812765485530831192812019523341918848459398708486772957160524785876678929125376599552952364175122345071522681342291948481 = (1635192649282132038768166403643457678413470204885028164668661330102356989010614769441477252941924764952140225191192402587890625 : Int) * 40209291205878942812765485530831192812019523341918848459398708486772957160524785876678929125376599552952364175122345071522681342291948481 := rfl
  have hBridge19 : (q11EdgeS003G030082P03LogP5 * (q11EdgeS003G030082P03LogY ^ 2)) = q11EdgeS003G030082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P03LogY ^ 2) 5 q11EdgeS003G030082P03LogP5 q11EdgeS003G030082P03LogP6 q11EdgeS003G030082P03LogP5_exact hBridge19
def q11EdgeS003G030082P03LogPositive : QI := ⟨((1222918604377 : Rat) / 1099511627776), ((305729651101 : Rat) / 274877906944)⟩
theorem q11EdgeS003G030082P03LogPositive_exact : logPos q11EdgeS003G030082P03LogArgument q11EdgeS003G030082P03LogK = q11EdgeS003G030082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G030082P03LogArgument q11EdgeS003G030082P03LogK q11EdgeS003G030082P03LogDown q11EdgeS003G030082P03LogUp q11EdgeS003G030082P03LogY q11EdgeS003G030082P03LogH0 q11EdgeS003G030082P03LogP6 q11EdgeS003G030082P03LogPositive
    q11EdgeS003G030082P03LogDown_exact q11EdgeS003G030082P03LogUp_exact q11EdgeS003G030082P03LogY_exact q11EdgeS003G030082P03LogH0_exact q11EdgeS003G030082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P03LogDown = N3.frac (104493354287) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G030082P03LogUp = N3.frac (835946834297) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G030082P03LogY = N3.frac (-32945599185) (241932307759) := rfl
  have hBridge7 : q11EdgeS003G030082P03LogH0 = N3.frac (53227463281426044589753085536044609927586912183080883824988389910031457612038633028383472475617337131827937135322652) (52896800777137067341876458509027676873608769038346675044167962943375667006255177707806677885751456816266432523568877) := rfl
  have hBridge8 : q11EdgeS003G030082P03LogP6 = N3.frac (1635192649282132038768166403643457678413470204885028164668661330102356989010614769441477252941924764952140225191192402587890625) (40209291205878942812765485530831192812019523341918848459398708486772957160524785876678929125376599552952364175122345071522681342291948481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (104493354287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104493354286 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G030082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (241932307759 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 241932307758 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-32945599185 : Int) * 1 < (0 : Int) * 241932307759 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32945599184 rfl
  have hBridge16 : q11EdgeS003G030082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G030082P03LogY) = N3.frac (32945599185) (241932307759) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-32945599185) (241932307759))
  have hInt18 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52896800777137067341876458509027676873608769038346675044167962943375667006255177707806677885751456816266432523568877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12797445085080835347081563428563078201234723655946438259320008528904869360509229831292321371131000891455568870633072571398016643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-32945599185 : Int) * (53227463281426044589753085536044609927586912183080883824988389910031457612038633028383472475617337131827937135322652 : Int) * (12797445085080835347081563428563078201234723655946438259320008528904869360509229831292321371131000891455568870633072571398016643 : Int) = (-1753610670904167320273942914187546588953950283035576136933617181254394613227542034488424612660168474582220723245717198443238620 : Int) * 241932307759 * 52896800777137067341876458509027676873608769038346675044167962943375667006255177707806677885751456816266432523568877 := rfl
  have hBridge22 : (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogH0) = N3.frac (-1753610670904167320273942914187546588953950283035576136933617181254394613227542034488424612660168474582220723245717198443238620) (12797445085080835347081563428563078201234723655946438259320008528904869360509229831292321371131000891455568870633072571398016643) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12797445085080835347081563428563078201234723655946438259320008528904869360509229831292321371131000891455568870633072571398016643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12797445085080835347081563428563078201234723655946438259320008528904869360509229831292321371131000891455568870633072571398016643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1753610670904167320273942914187546588953950283035576136933617181254394613227542034488424612660168474582220723245717198443238620 : Int) * (12797445085080835347081563428563078201234723655946438259320008528904869360509229831292321371131000891455568870633072571398016643 : Int) = (-3507221341808334640547885828375093177907900566071152273867234362508789226455084068976849225320336949164441446491434396886477240 : Int) * 1 * 12797445085080835347081563428563078201234723655946438259320008528904869360509229831292321371131000891455568870633072571398016643 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogH0)) = N3.frac (-3507221341808334640547885828375093177907900566071152273867234362508789226455084068976849225320336949164441446491434396886477240) (12797445085080835347081563428563078201234723655946438259320008528904869360509229831292321371131000891455568870633072571398016643) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (40209291205878942812765485530831192812019523341918848459398708486772957160524785876678929125376599552952364175122345071522681342291948481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9727926614791956622675540559338113622474575955473595031082131357709080252518605262664263301991160179821773186682345359321422209252262902333064564079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32945599185 : Int) * (1635192649282132038768166403643457678413470204885028164668661330102356989010614769441477252941924764952140225191192402587890625 : Int) * (9727926614791956622675540559338113622474575955473595031082131357709080252518605262664263301991160179821773186682345359321422209252262902333064564079 : Int) = (53872401613507400131502891471820280320520816075081966920609894512061228383727163904460095889719515388538547567064664887877801265869140625 : Int) * 241932307759 * 40209291205878942812765485530831192812019523341918848459398708486772957160524785876678929125376599552952364175122345071522681342291948481 := rfl
  have hBridge32 : ((-q11EdgeS003G030082P03LogY) * q11EdgeS003G030082P03LogP6) = N3.frac (53872401613507400131502891471820280320520816075081966920609894512061228383727163904460095889719515388538547567064664887877801265869140625) (9727926614791956622675540559338113622474575955473595031082131357709080252518605262664263301991160179821773186682345359321422209252262902333064564079) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (241932307759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-32945599185 : Int) * (-32945599185 : Int) * (58531241537595491602081 : Int) = (1085412505658672664225 : Int) * 241932307759 * 241932307759 := rfl
  have hBridge37 : (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogY) = N3.frac (1085412505658672664225) (58531241537595491602081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G030082P03LogY ^ 2) = (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogY) := pow_two q11EdgeS003G030082P03LogY
  have hBridge39 : (q11EdgeS003G030082P03LogY ^ 2) = N3.frac (1085412505658672664225) (58531241537595491602081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 58531241537595491602081 - (1085412505658672664225 : Int) * 1) * (58531241537595491602081 : Int) = (57445829031936818937856 : Int) * 1 * 58531241537595491602081 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G030082P03LogY ^ 2)) = N3.frac (57445829031936818937856) (58531241537595491602081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9727926614791956622675540559338113622474575955473595031082131357709080252518605262664263301991160179821773186682345359321422209252262902333064564079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (58531241537595491602081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (9547530420820179286688116275989233035165705258348168046511738593992901283507286243832238466375777128483334440412997907090243340817057397526237282304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (57445829031936818937856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (53872401613507400131502891471820280320520816075081966920609894512061228383727163904460095889719515388538547567064664887877801265869140625 : Int) * 58531241537595491602081 * (9547530420820179286688116275989233035165705258348168046511738593992901283507286243832238466375777128483334440412997907090243340817057397526237282304 : Int) = (53872401613507400131502891471820280320520816075081966920609894512061228383727163904460095889719515388538547567064664887877801265869140625 : Int) * 9727926614791956622675540559338113622474575955473595031082131357709080252518605262664263301991160179821773186682345359321422209252262902333064564079 * (57445829031936818937856 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G030082P03LogY) * q11EdgeS003G030082P03LogP6) / ((1 : Rat) - (q11EdgeS003G030082P03LogY ^ 2))) = N3.frac (53872401613507400131502891471820280320520816075081966920609894512061228383727163904460095889719515388538547567064664887877801265869140625) (9547530420820179286688116275989233035165705258348168046511738593992901283507286243832238466375777128483334440412997907090243340817057397526237282304) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (9547530420820179286688116275989233035165705258348168046511738593992901283507286243832238466375777128483334440412997907090243340817057397526237282304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4773765210410089643344058137994616517582852629174084023255869296996450641753643121916119233187888564241667220206498953545121670408528698763118641152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (53872401613507400131502891471820280320520816075081966920609894512061228383727163904460095889719515388538547567064664887877801265869140625 : Int) * (4773765210410089643344058137994616517582852629174084023255869296996450641753643121916119233187888564241667220206498953545121670408528698763118641152 : Int) = (53872401613507400131502891471820280320520816075081966920609894512061228383727163904460095889719515388538547567064664887877801265869140625 : Int) * 1 * 9547530420820179286688116275989233035165705258348168046511738593992901283507286243832238466375777128483334440412997907090243340817057397526237282304 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G030082P03LogY) * q11EdgeS003G030082P03LogP6) / ((1 : Rat) - (q11EdgeS003G030082P03LogY ^ 2)))) = N3.frac (53872401613507400131502891471820280320520816075081966920609894512061228383727163904460095889719515388538547567064664887877801265869140625) (4773765210410089643344058137994616517582852629174084023255869296996450641753643121916119233187888564241667220206498953545121670408528698763118641152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G030082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G030082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G030082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G030082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((835946834297 : Int) * 137438953472 - (104493354287 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS003G030082P03LogUp - q11EdgeS003G030082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (835946834296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (104493354287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (835946834296 : Int) = (1 : Int) * 1099511627776 * (104493354287 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G030082P03LogUp - q11EdgeS003G030082P03LogDown) / q11EdgeS003G030082P03LogDown) = N3.frac (1) (835946834296) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (12797445085080835347081563428563078201234723655946438259320008528904869360509229831292321371131000891455568870633072571398016643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4773765210410089643344058137994616517582852629174084023255869296996450641753643121916119233187888564241667220206498953545121670408528698763118641152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7501631044930140868112091359705825956201625560130703465116366038137279579898582048725330223580967743808334203181641212713762624927687955199186436096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3507221341808334640547885828375093177907900566071152273867234362508789226455084068976849225320336949164441446491434396886477240 : Int) * 4773765210410089643344058137994616517582852629174084023255869296996450641753643121916119233187888564241667220206498953545121670408528698763118641152 - (53872401613507400131502891471820280320520816075081966920609894512061228383727163904460095889719515388538547567064664887877801265869140625 : Int) * 12797445085080835347081563428563078201234723655946438259320008528904869360509229831292321371131000891455568870633072571398016643) * (7501631044930140868112091359705825956201625560130703465116366038137279579898582048725330223580967743808334203181641212713762624927687955199186436096 : Int) = (-2055869771295693728086608247651848351786701580095147445242900972565188240955679999886347986221365366203545933588413010177619780276928871391124143405 : Int) * 12797445085080835347081563428563078201234723655946438259320008528904869360509229831292321371131000891455568870633072571398016643 * 4773765210410089643344058137994616517582852629174084023255869296996450641753643121916119233187888564241667220206498953545121670408528698763118641152 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082P03LogY) * q11EdgeS003G030082P03LogP6) / ((1 : Rat) - (q11EdgeS003G030082P03LogY ^ 2))))) = N3.frac (-2055869771295693728086608247651848351786701580095147445242900972565188240955679999886347986221365366203545933588413010177619780276928871391124143405) (7501631044930140868112091359705825956201625560130703465116366038137279579898582048725330223580967743808334203181641212713762624927687955199186436096) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G030082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7501631044930140868112091359705825956201625560130703465116366038137279579898582048725330223580967743808334203181641212713762624927687955199186436096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3577056429352827486091657333233750322438061504426337940748389262264861860226908707010903465071185943512122251120396238667374908889621713256448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2055869771295693728086608247651848351786701580095147445242900972565188240955679999886347986221365366203545933588413010177619780276928871391124143405 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 7501631044930140868112091359705825956201625560130703465116366038137279579898582048725330223580967743808334203181641212713762624927687955199186436096) * (3577056429352827486091657333233750322438061504426337940748389262264861860226908707010903465071185943512122251120396238667374908889621713256448000000000000000000000 : Int) = (3978538058039128010060238536454159450786648215785801820703458495747081108413559217279776138960172093084796065995930872554209761835524655952591604324460117441601007 : Int) * 7501631044930140868112091359705825956201625560130703465116366038137279579898582048725330223580967743808334203181641212713762624927687955199186436096 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082P03LogY) * q11EdgeS003G030082P03LogP6) / ((1 : Rat) - (q11EdgeS003G030082P03LogY ^ 2))))) + ((q11EdgeS003G030082P03LogK : Rat) * L2.lo)) = N3.frac (3978538058039128010060238536454159450786648215785801820703458495747081108413559217279776138960172093084796065995930872554209761835524655952591604324460117441601007) (3577056429352827486091657333233750322438061504426337940748389262264861860226908707010903465071185943512122251120396238667374908889621713256448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (12797445085080835347081563428563078201234723655946438259320008528904869360509229831292321371131000891455568870633072571398016643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4773765210410089643344058137994616517582852629174084023255869296996450641753643121916119233187888564241667220206498953545121670408528698763118641152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (52511417314510986076784639517940781693411378920914924255814562266960957059290074341077311565066774206658339422271488488996338374493815686394305052672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3507221341808334640547885828375093177907900566071152273867234362508789226455084068976849225320336949164441446491434396886477240 : Int) * 4773765210410089643344058137994616517582852629174084023255869296996450641753643121916119233187888564241667220206498953545121670408528698763118641152 + (53872401613507400131502891471820280320520816075081966920609894512061228383727163904460095889719515388538547567064664887877801265869140625 : Int) * 12797445085080835347081563428563078201234723655946438259320008528904869360509229831292321371131000891455568870633072571398016643) * (52511417314510986076784639517940781693411378920914924255814562266960957059290074341077311565066774206658339422271488488996338374493815686394305052672 : Int) = (-14391088397884663261109094930669874850126864893614574163048503535702900007424412974762438297651435453850992196571043024767915834405190471888747910085 : Int) * 12797445085080835347081563428563078201234723655946438259320008528904869360509229831292321371131000891455568870633072571398016643 * 4773765210410089643344058137994616517582852629174084023255869296996450641753643121916119233187888564241667220206498953545121670408528698763118641152 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082P03LogY) * q11EdgeS003G030082P03LogP6) / ((1 : Rat) - (q11EdgeS003G030082P03LogY ^ 2))))) = N3.frac (-14391088397884663261109094930669874850126864893614574163048503535702900007424412974762438297651435453850992196571043024767915834405190471888747910085) (52511417314510986076784639517940781693411378920914924255814562266960957059290074341077311565066774206658339422271488488996338374493815686394305052672) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (52511417314510986076784639517940781693411378920914924255814562266960957059290074341077311565066774206658339422271488488996338374493815686394305052672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (835946834296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (52511417314510986076784639517940781693411378920914924255814562266960957059290074341077311565066774206658339422271488488996338374493815686394305052672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-14391088397884663261109094930669874850126864893614574163048503535702900007424412974762438297651435453850992196571043024767915834405190471888747910085 : Int) * 835946834296 + (1 : Int) * 52511417314510986076784639517940781693411378920914924255814562266960957059290074341077311565066774206658339422271488488996338374493815686394305052672) * (52511417314510986076784639517940781693411378920914924255814562266960957059290074341077311565066774206658339422271488488996338374493815686394305052672 : Int) = (-14391088397821846566123062787433216422732318547160409997423489240558371317332884420935535925043951890759644165301844722897693318393591493053377958853 : Int) * 52511417314510986076784639517940781693411378920914924255814562266960957059290074341077311565066774206658339422271488488996338374493815686394305052672 * 835946834296 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082P03LogY) * q11EdgeS003G030082P03LogP6) / ((1 : Rat) - (q11EdgeS003G030082P03LogY ^ 2))))) + ((q11EdgeS003G030082P03LogUp - q11EdgeS003G030082P03LogDown) / q11EdgeS003G030082P03LogDown)) = N3.frac (-14391088397821846566123062787433216422732318547160409997423489240558371317332884420935535925043951890759644165301844722897693318393591493053377958853) (52511417314510986076784639517940781693411378920914924255814562266960957059290074341077311565066774206658339422271488488996338374493815686394305052672) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G030082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (52511417314510986076784639517940781693411378920914924255814562266960957059290074341077311565066774206658339422271488488996338374493815686394305052672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (25039395005469792402641601332636252257066430530984365585238724835854033021588360949076324255498301604584855757842773670671624362227351992795136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-14391088397821846566123062787433216422732318547160409997423489240558371317332884420935535925043951890759644165301844722897693318393591493053377958853 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 52511417314510986076784639517940781693411378920914924255814562266960957059290074341077311565066774206658339422271488488996338374493815686394305052672) * (25039395005469792402641601332636252257066430530984365585238724835854033021588360949076324255498301604584855757842773670671624362227351992795136000000000000000000000 : Int) = (27849766406868993388397771525941914470520500157243196822122066528392150260243650665407105216137125777648017725332102225032141015796524527847532958544129810744766071 : Int) * 52511417314510986076784639517940781693411378920914924255814562266960957059290074341077311565066774206658339422271488488996338374493815686394305052672 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082P03LogY) * q11EdgeS003G030082P03LogP6) / ((1 : Rat) - (q11EdgeS003G030082P03LogY ^ 2))))) + ((q11EdgeS003G030082P03LogUp - q11EdgeS003G030082P03LogDown) / q11EdgeS003G030082P03LogDown)) + ((q11EdgeS003G030082P03LogK : Rat) * L2.hi)) = N3.frac (27849766406868993388397771525941914470520500157243196822122066528392150260243650665407105216137125777648017725332102225032141015796524527847532958544129810744766071) (25039395005469792402641601332636252257066430530984365585238724835854033021588360949076324255498301604584855757842773670671624362227351992795136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3577056429352827486091657333233750322438061504426337940748389262264861860226908707010903465071185943512122251120396238667374908889621713256448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1222918604377 : Int) * 3577056429352827486091657333233750322438061504426337940748389262264861860226908707010903465071185943512122251120396238667374908889621713256448000000000000000000000 ≤ (3978538058039128010060238536454159450786648215785801820703458495747081108413559217279776138960172093084796065995930872554209761835524655952591604324460117441601007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1432914430913612770421208310653820407386856330019832532052026477103583462291468526255109104648614598624583484104852135603279734365294700265568580606851826090770432 rfl
  have hInt115 : (3978538058039128010060238536454159450786648215785801820703458495747081108413559217279776138960172093084796065995930872554209761835524655952591604324460117441601007 : Int) * 1099511627776 < ((1222918604377 : Int)+1) * 3577056429352827486091657333233750322438061504426337940748389262264861860226908707010903465071185943512122251120396238667374908889621713256448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2144141998439214715670449022579929915051205174406505408696362785161278397935440180755794360422571344887538767015544103064095174524327012990879419393148173909229567 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082P03LogY) * q11EdgeS003G030082P03LogP6) / ((1 : Rat) - (q11EdgeS003G030082P03LogY ^ 2))))) + ((q11EdgeS003G030082P03LogK : Rat) * L2.lo))) = N3.frac (1222918604377) 1099511627776 := root129_rdn_cert (1222918604377 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (25039395005469792402641601332636252257066430530984365585238724835854033021588360949076324255498301604584855757842773670671624362227351992795136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1222918604404 : Int)-1) * 25039395005469792402641601332636252257066430530984365585238724835854033021588360949076324255498301604584855757842773670671624362227351992795136000000000000000000000 < (27849766406868993388397771525941914470520500157243196822122066528392150260243650665407105216137125777648017725332102225032141015796524527847532958544129810744766071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13322551647216210762707204051826274055980683280899981347469133321362819297828779447950468992134456389456888396784425448682565193882176588081487341424557597545988095 rfl
  have hInt119 : (27849766406868993388397771525941914470520500157243196822122066528392150260243650665407105216137125777648017725332102225032141015796524527847532958544129810744766071 : Int) * 1099511627776 ≤ (1222918604404 : Int) * 25039395005469792402641601332636252257066430530984365585238724835854033021588360949076324255498301604584855757842773670671624362227351992795136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11716843358253581639934397280809978201085747250084384237769591514491213723759581501125855263363845215127967361058348221989059168345175404713648658575442402454011904 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082P03LogY) * q11EdgeS003G030082P03LogP6) / ((1 : Rat) - (q11EdgeS003G030082P03LogY ^ 2))))) + ((q11EdgeS003G030082P03LogUp - q11EdgeS003G030082P03LogDown) / q11EdgeS003G030082P03LogDown)) + ((q11EdgeS003G030082P03LogK : Rat) * L2.hi))) = N3.frac (1222918604404) 1099511627776 := root129_rup_cert (1222918604404 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G030082P03LogPositive.lo = N3.frac (1222918604377) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G030082P03LogPositive.hi = N3.frac (305729651101) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1222918604377 : Int) * 1099511627776 = (1222918604377 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082P03LogY) * q11EdgeS003G030082P03LogP6) / ((1 : Rat) - (q11EdgeS003G030082P03LogY ^ 2))))) + ((q11EdgeS003G030082P03LogK : Rat) * L2.lo))) = q11EdgeS003G030082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1222918604404 : Int) * 274877906944 = (305729651101 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G030082P03LogY * q11EdgeS003G030082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082P03LogY) * q11EdgeS003G030082P03LogP6) / ((1 : Rat) - (q11EdgeS003G030082P03LogY ^ 2))))) + ((q11EdgeS003G030082P03LogUp - q11EdgeS003G030082P03LogDown) / q11EdgeS003G030082P03LogDown)) + ((q11EdgeS003G030082P03LogK : Rat) * L2.hi))) = q11EdgeS003G030082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G030082P03LogValue : QI := ⟨((1222918604377 : Rat) / 1099511627776), ((305729651101 : Rat) / 274877906944)⟩
theorem q11EdgeS003G030082P03LogValue_exact : logI q11EdgeS003G030082P03LogArgument = q11EdgeS003G030082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G030082P03LogArgument q11EdgeS003G030082P03LogK q11EdgeS003G030082P03LogPositive q11EdgeS003G030082P03LogValue q11EdgeS003G030082P03LogK_exact q11EdgeS003G030082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P03LogArgument = N3.frac (18994122894602184997716388361963421) (6245689954554198931944689626562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6245689954554198931944689626562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6245689954554198931944689626562499 rfl
  have hInt7 : (0 : Int) * 6245689954554198931944689626562500 < (18994122894602184997716388361963421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18994122894602184997716388361963420 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G030082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082P03LogPositive.lo = N3.frac (1222918604377) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G030082P03LogPositive.hi = N3.frac (305729651101) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G030082P03LogValue.lo = N3.frac (1222918604377) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G030082P03LogValue.hi = N3.frac (305729651101) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1222918604377 : Int) * 1099511627776 = (1222918604377 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G030082P03LogPositive.lo = q11EdgeS003G030082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (305729651101 : Int) * 274877906944 = (305729651101 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G030082P03LogPositive.hi = q11EdgeS003G030082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G030082P03AtanMagnitude : Rat := ((44596431482229113 : Rat) / 11027982519531250)
def q11EdgeS003G030082P03AtanReduced : Rat := ((11027982519531250 : Rat) / 44596431482229113)
def q11EdgeS003G030082P03AtanRatio : Rat := ((-484501404104113 : Rat) / 189413708448447702)
def q11EdgeS003G030082P03AtanDown : Rat := ((-2812441253 : Rat) / 1099511627776)
def q11EdgeS003G030082P03AtanUp : Rat := ((-703110313 : Rat) / 274877906944)
def q11EdgeS003G030082P03AtanIndex : Nat := 1
theorem q11EdgeS003G030082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G030082P03AtanArgument = q11EdgeS003G030082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G030082P03AtanArgument = N3.frac (44596431482229113) (11027982519531250) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11027982519531250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11027982519531249 rfl
  have hInt5 : (0 : Int) * 11027982519531250 ≤ (44596431482229113 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44596431482229113 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G030082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G030082P03AtanMagnitude = N3.frac (44596431482229113) (11027982519531250) := rfl
  have hInt8 : (11027982519531250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11027982519531250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (44596431482229113 : Int) * 11027982519531250 = (44596431482229113 : Int) * 11027982519531250 := rfl
  have hBridge11 : q11EdgeS003G030082P03AtanArgument = q11EdgeS003G030082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G030082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G030082P03AtanMagnitude = q11EdgeS003G030082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G030082P03AtanMagnitude = N3.frac (44596431482229113) (11027982519531250) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11027982519531250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11027982519531249 rfl
  have hInt5 : (1 : Int) * 11027982519531250 < (44596431482229113 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33568448962697862 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G030082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11027982519531250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44596431482229113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (44596431482229113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11027982519531250 * (44596431482229113 : Int) = (11027982519531250 : Int) * 1 * (44596431482229113 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G030082P03AtanMagnitude) = N3.frac (11027982519531250) (44596431482229113) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G030082P03AtanReduced = N3.frac (11027982519531250) (44596431482229113) := rfl
  have hInt14 : (44596431482229113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (44596431482229113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11027982519531250 : Int) * 44596431482229113 = (11027982519531250 : Int) * 44596431482229113 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G030082P03AtanMagnitude) = q11EdgeS003G030082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G030082P03AtanIndex_exact : atIdx q11EdgeS003G030082P03AtanReduced = q11EdgeS003G030082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G030082P03AtanReduced = N3.frac (11027982519531250) (44596431482229113) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (44596431482229113 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44596431482229112 rfl
  have hInt12 : (1 : Int) * 44596431482229113 ≤ (11027982519531250 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43627428674020887 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G030082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (44596431482229113 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44596431482229112 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (11027982519531250 : Int) * 8 < (3 : Int) * 44596431482229113 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45565434290437338 rfl
  have hBridge25 : q11EdgeS003G030082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G030082P03AtanIndex]
theorem q11EdgeS003G030082P03AtanRatio_exact : (q11EdgeS003G030082P03AtanReduced - (q11EdgeS003G030082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G030082P03AtanReduced * ((q11EdgeS003G030082P03AtanIndex : Rat) / 4)) = q11EdgeS003G030082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G030082P03AtanReduced = N3.frac (11027982519531250) (44596431482229113) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G030082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G030082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G030082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G030082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (44596431482229113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (178385725928916452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11027982519531250 : Int) * 4 - (1 : Int) * 44596431482229113) * (178385725928916452 : Int) = (-484501404104113 : Int) * 44596431482229113 * 4 := rfl
  have hBridge16 : (q11EdgeS003G030082P03AtanReduced - ((q11EdgeS003G030082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-484501404104113) (178385725928916452) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (44596431482229113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89192862964458226 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11027982519531250 : Int) * (1 : Int) * (89192862964458226 : Int) = (5513991259765625 : Int) * 44596431482229113 * 4 := rfl
  have hBridge22 : (q11EdgeS003G030082P03AtanReduced * ((q11EdgeS003G030082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (5513991259765625) (89192862964458226) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (89192862964458226 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89192862964458226 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 89192862964458226 + (5513991259765625 : Int) * 1) * (89192862964458226 : Int) = (94706854224223851 : Int) * 1 * 89192862964458226 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G030082P03AtanReduced * ((q11EdgeS003G030082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (94706854224223851) (89192862964458226) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (178385725928916452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (89192862964458226 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189413708448447702 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (94706854224223851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-484501404104113 : Int) * 89192862964458226 * (189413708448447702 : Int) = (-484501404104113 : Int) * 178385725928916452 * (94706854224223851 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G030082P03AtanReduced - ((q11EdgeS003G030082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082P03AtanReduced * ((q11EdgeS003G030082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-484501404104113) (189413708448447702) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G030082P03AtanRatio = N3.frac (-484501404104113) (189413708448447702) := rfl
  have hInt35 : (189413708448447702 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (189413708448447702 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-484501404104113 : Int) * 189413708448447702 = (-484501404104113 : Int) * 189413708448447702 := rfl
  have hBridge38 : ((q11EdgeS003G030082P03AtanReduced - ((q11EdgeS003G030082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082P03AtanReduced * ((q11EdgeS003G030082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G030082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G030082P03AtanDown_exact : rdn q11EdgeS003G030082P03AtanRatio = q11EdgeS003G030082P03AtanDown := by
  have hBridge1 : q11EdgeS003G030082P03AtanRatio = N3.frac (-484501404104113) (189413708448447702) := rfl
  have hInt2 : 0 < (189413708448447702 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-2812441253 : Int) * 189413708448447702 ≤ (-484501404104113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37858089311207918 rfl
  have hInt4 : (-484501404104113 : Int) * 1099511627776 < ((-2812441253 : Int)+1) * 189413708448447702 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151555619137239783 rfl
  have hBridge5 : (rdn q11EdgeS003G030082P03AtanRatio) = N3.frac (-2812441253) 1099511627776 := root129_rdn_cert (-2812441253 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082P03AtanDown = N3.frac (-2812441253) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-2812441253 : Int) * 1099511627776 = (-2812441253 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G030082P03AtanRatio) = q11EdgeS003G030082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G030082P03AtanUp_exact : rup q11EdgeS003G030082P03AtanRatio = q11EdgeS003G030082P03AtanUp := by
  have hBridge1 : q11EdgeS003G030082P03AtanRatio = N3.frac (-484501404104113) (189413708448447702) := rfl
  have hInt2 : 0 < (189413708448447702 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-2812441252 : Int)-1) * 189413708448447702 < (-484501404104113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37858089311207917 rfl
  have hInt4 : (-484501404104113 : Int) * 1099511627776 ≤ (-2812441252 : Int) * 189413708448447702 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151555619137239784 rfl
  have hBridge5 : (rup q11EdgeS003G030082P03AtanRatio) = N3.frac (-2812441252) 1099511627776 := root129_rup_cert (-2812441252 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082P03AtanUp = N3.frac (-703110313) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-2812441252 : Int) * 274877906944 = (-703110313 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G030082P03AtanRatio) = q11EdgeS003G030082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G030082P03AtanH0 : Rat := ((8947476313593143791492578519912106544620381794785121679205863442319224127136482228614800038103761587699571268054560557994973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G030082P03AtanH1 : Rat := ((2467055341545330601251726012561866227098414083774280473326796747034833221222878476814723232090924763 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G030082P03AtanH2 : Rat := ((1224419293609977172728292980175291657725611905141406575069776660138161565613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G030082P03AtanH3 : Rat := ((144687925795467711768987683148236094518176154599759 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G030082P03AtanH4 : Rat := ((13298112827328706735877855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G030082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082P03AtanP1 : Rat := ((7909825801576210009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G030082P03AtanP2 : Rat := ((62565344211280733193297302392471780081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G030082P03AtanP3 : Rat := ((494880973926885116217610291902508751600333555813719030729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G030082P03AtanP4 : Rat := ((3914422296276039550261276655611320372292255594863635301623381083948828366561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G030082P03AtanP5 : Rat := ((30962398477349413159320099797493819482515497628959389532381712533594915706537467588996569109049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G030082P03AtanP6 : Rat := ((244907178354822346205094140648788041619032363429361934335864363281882315908408344690264521597528284160543246271441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G030082P03AtanH6_exact : hsum (-q11EdgeS003G030082P03AtanDown ^ 2) 6 0 = q11EdgeS003G030082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G030082P03AtanDown = N3.frac (-2812441253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2812441253 : Int) * (-2812441253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7909825801576210009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanDown) = N3.frac (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P03AtanDown ^ 2) = (q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanDown) := pow_two q11EdgeS003G030082P03AtanDown
  have hBridge8 : (q11EdgeS003G030082P03AtanDown ^ 2) = N3.frac (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P03AtanDown ^ 2)) = N3.frac (-7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G030082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G030082P03AtanH5_exact : hsum (-q11EdgeS003G030082P03AtanDown ^ 2) 5 1 = q11EdgeS003G030082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G030082P03AtanDown = N3.frac (-2812441253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2812441253 : Int) * (-2812441253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7909825801576210009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanDown) = N3.frac (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P03AtanDown ^ 2) = (q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanDown) := pow_two q11EdgeS003G030082P03AtanDown
  have hBridge8 : (q11EdgeS003G030082P03AtanDown ^ 2) = N3.frac (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P03AtanDown ^ 2)) = N3.frac (-7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7909825801576210009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P03AtanDown ^ 2)) * q11EdgeS003G030082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082P03AtanDown ^ 2)) * q11EdgeS003G030082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082P03AtanDown ^ 2)) * q11EdgeS003G030082P03AtanH6)) = q11EdgeS003G030082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P03AtanDown ^ 2) 5 0 q11EdgeS003G030082P03AtanH6 q11EdgeS003G030082P03AtanH5 q11EdgeS003G030082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9b9799d6717680ae : q11EdgeS003G030082P03AtanH4 = N3.frac (13298112827328706735877855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G030082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P03AtanH4_exact : hsum (-q11EdgeS003G030082P03AtanDown ^ 2) 4 2 = q11EdgeS003G030082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G030082P03AtanDown = N3.frac (-2812441253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2812441253 : Int) * (-2812441253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7909825801576210009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanDown) = N3.frac (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P03AtanDown ^ 2) = (q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanDown) := pow_two q11EdgeS003G030082P03AtanDown
  have hBridge8 : (q11EdgeS003G030082P03AtanDown ^ 2) = N3.frac (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P03AtanDown ^ 2)) = N3.frac (-7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P03AtanH4 = N3.frac (13298112827328706735877855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9b9799d6717680ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7909825801576210009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7909825801576210009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P03AtanDown ^ 2)) * q11EdgeS003G030082P03AtanH5) = N3.frac (-7909825801576210009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7909825801576210009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298112827328706735877855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082P03AtanDown ^ 2)) * q11EdgeS003G030082P03AtanH5)) = N3.frac (13298112827328706735877855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298112827328706735877855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298112827328706735877855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082P03AtanDown ^ 2)) * q11EdgeS003G030082P03AtanH5)) = q11EdgeS003G030082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P03AtanDown ^ 2) 4 1 q11EdgeS003G030082P03AtanH5 q11EdgeS003G030082P03AtanH4 q11EdgeS003G030082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_409f1cc8e95e913f : q11EdgeS003G030082P03AtanH3 = N3.frac (144687925795467711768987683148236094518176154599759) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G030082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P03AtanH3_exact : hsum (-q11EdgeS003G030082P03AtanDown ^ 2) 3 3 = q11EdgeS003G030082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G030082P03AtanDown = N3.frac (-2812441253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2812441253 : Int) * (-2812441253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7909825801576210009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanDown) = N3.frac (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P03AtanDown ^ 2) = (q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanDown) := pow_two q11EdgeS003G030082P03AtanDown
  have hBridge8 : (q11EdgeS003G030082P03AtanDown ^ 2) = N3.frac (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P03AtanDown ^ 2)) = N3.frac (-7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P03AtanH3 = N3.frac (144687925795467711768987683148236094518176154599759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_409f1cc8e95e913f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P03AtanH4 = N3.frac (13298112827328706735877855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9b9799d6717680ae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7909825801576210009 : Int) * (13298112827328706735877855 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-105185755953876168159327239417775394452450695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P03AtanDown ^ 2)) * q11EdgeS003G030082P03AtanH4) = N3.frac (-105185755953876168159327239417775394452450695) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-105185755953876168159327239417775394452450695 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144687925795467711768987683148236094518176154599759 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082P03AtanDown ^ 2)) * q11EdgeS003G030082P03AtanH4)) = N3.frac (144687925795467711768987683148236094518176154599759) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144687925795467711768987683148236094518176154599759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144687925795467711768987683148236094518176154599759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082P03AtanDown ^ 2)) * q11EdgeS003G030082P03AtanH4)) = q11EdgeS003G030082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P03AtanDown ^ 2) 3 2 q11EdgeS003G030082P03AtanH4 q11EdgeS003G030082P03AtanH3 q11EdgeS003G030082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6245610bf7200d3a : q11EdgeS003G030082P03AtanH2 = N3.frac (1224419293609977172728292980175291657725611905141406575069776660138161565613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G030082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P03AtanH2_exact : hsum (-q11EdgeS003G030082P03AtanDown ^ 2) 2 4 = q11EdgeS003G030082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G030082P03AtanDown = N3.frac (-2812441253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2812441253 : Int) * (-2812441253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7909825801576210009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanDown) = N3.frac (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P03AtanDown ^ 2) = (q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanDown) := pow_two q11EdgeS003G030082P03AtanDown
  have hBridge8 : (q11EdgeS003G030082P03AtanDown ^ 2) = N3.frac (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P03AtanDown ^ 2)) = N3.frac (-7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P03AtanH2 = N3.frac (1224419293609977172728292980175291657725611905141406575069776660138161565613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6245610bf7200d3a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P03AtanH3 = N3.frac (144687925795467711768987683148236094518176154599759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_409f1cc8e95e913f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7909825801576210009 : Int) * (144687925795467711768987683148236094518176154599759 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1144456288633534586437567910174748566887078679472581699287471524787831 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P03AtanDown ^ 2)) * q11EdgeS003G030082P03AtanH3) = N3.frac (-1144456288633534586437567910174748566887078679472581699287471524787831) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1144456288633534586437567910174748566887078679472581699287471524787831 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224419293609977172728292980175291657725611905141406575069776660138161565613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082P03AtanDown ^ 2)) * q11EdgeS003G030082P03AtanH3)) = N3.frac (1224419293609977172728292980175291657725611905141406575069776660138161565613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224419293609977172728292980175291657725611905141406575069776660138161565613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224419293609977172728292980175291657725611905141406575069776660138161565613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082P03AtanDown ^ 2)) * q11EdgeS003G030082P03AtanH3)) = q11EdgeS003G030082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P03AtanDown ^ 2) 2 3 q11EdgeS003G030082P03AtanH3 q11EdgeS003G030082P03AtanH2 q11EdgeS003G030082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d74a8629065b569d : q11EdgeS003G030082P03AtanH1 = N3.frac (2467055341545330601251726012561866227098414083774280473326796747034833221222878476814723232090924763) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G030082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P03AtanH1_exact : hsum (-q11EdgeS003G030082P03AtanDown ^ 2) 1 5 = q11EdgeS003G030082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G030082P03AtanDown = N3.frac (-2812441253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2812441253 : Int) * (-2812441253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7909825801576210009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanDown) = N3.frac (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P03AtanDown ^ 2) = (q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanDown) := pow_two q11EdgeS003G030082P03AtanDown
  have hBridge8 : (q11EdgeS003G030082P03AtanDown ^ 2) = N3.frac (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P03AtanDown ^ 2)) = N3.frac (-7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P03AtanH1 = N3.frac (2467055341545330601251726012561866227098414083774280473326796747034833221222878476814723232090924763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d74a8629065b569d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P03AtanH2 = N3.frac (1224419293609977172728292980175291657725611905141406575069776660138161565613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6245610bf7200d3a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7909825801576210009 : Int) * (1224419293609977172728292980175291657725611905141406575069776660138161565613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-9684943320543914524058063966465267709639547653475962036309999830562053761358461797978320820517 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P03AtanDown ^ 2)) * q11EdgeS003G030082P03AtanH2) = N3.frac (-9684943320543914524058063966465267709639547653475962036309999830562053761358461797978320820517) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-9684943320543914524058063966465267709639547653475962036309999830562053761358461797978320820517 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467055341545330601251726012561866227098414083774280473326796747034833221222878476814723232090924763 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082P03AtanDown ^ 2)) * q11EdgeS003G030082P03AtanH2)) = N3.frac (2467055341545330601251726012561866227098414083774280473326796747034833221222878476814723232090924763) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467055341545330601251726012561866227098414083774280473326796747034833221222878476814723232090924763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467055341545330601251726012561866227098414083774280473326796747034833221222878476814723232090924763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082P03AtanDown ^ 2)) * q11EdgeS003G030082P03AtanH2)) = q11EdgeS003G030082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P03AtanDown ^ 2) 1 4 q11EdgeS003G030082P03AtanH2 q11EdgeS003G030082P03AtanH1 q11EdgeS003G030082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5fd3e3e3db4cc7dc : q11EdgeS003G030082P03AtanH0 = N3.frac (8947476313593143791492578519912106544620381794785121679205863442319224127136482228614800038103761587699571268054560557994973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G030082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P03AtanH0_exact : hsum (-q11EdgeS003G030082P03AtanDown ^ 2) 0 6 = q11EdgeS003G030082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G030082P03AtanDown = N3.frac (-2812441253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2812441253 : Int) * (-2812441253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7909825801576210009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanDown) = N3.frac (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P03AtanDown ^ 2) = (q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanDown) := pow_two q11EdgeS003G030082P03AtanDown
  have hBridge8 : (q11EdgeS003G030082P03AtanDown ^ 2) = N3.frac (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P03AtanDown ^ 2)) = N3.frac (-7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P03AtanH0 = N3.frac (8947476313593143791492578519912106544620381794785121679205863442319224127136482228614800038103761587699571268054560557994973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5fd3e3e3db4cc7dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P03AtanH1 = N3.frac (2467055341545330601251726012561866227098414083774280473326796747034833221222878476814723232090924763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d74a8629065b569d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7909825801576210009 : Int) * (2467055341545330601251726012561866227098414083774280473326796747034833221222878476814723232090924763 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-19513977994471665181411078329599932048777368137792752371228094119883151872510776921111011915998225833222831009506552867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P03AtanDown ^ 2)) * q11EdgeS003G030082P03AtanH1) = N3.frac (-19513977994471665181411078329599932048777368137792752371228094119883151872510776921111011915998225833222831009506552867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-19513977994471665181411078329599932048777368137792752371228094119883151872510776921111011915998225833222831009506552867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947476313593143791492578519912106544620381794785121679205863442319224127136482228614800038103761587699571268054560557994973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082P03AtanDown ^ 2)) * q11EdgeS003G030082P03AtanH1)) = N3.frac (8947476313593143791492578519912106544620381794785121679205863442319224127136482228614800038103761587699571268054560557994973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947476313593143791492578519912106544620381794785121679205863442319224127136482228614800038103761587699571268054560557994973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947476313593143791492578519912106544620381794785121679205863442319224127136482228614800038103761587699571268054560557994973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082P03AtanDown ^ 2)) * q11EdgeS003G030082P03AtanH1)) = q11EdgeS003G030082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P03AtanDown ^ 2) 0 5 q11EdgeS003G030082P03AtanH1 q11EdgeS003G030082P03AtanH0 q11EdgeS003G030082P03AtanH1_exact hBridge33
theorem q11EdgeS003G030082P03AtanP0_exact : (q11EdgeS003G030082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G030082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G030082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8e9a0359a9058e3b : q11EdgeS003G030082P03AtanP1 = N3.frac (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G030082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P03AtanP1_exact : (q11EdgeS003G030082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G030082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G030082P03AtanP1 = N3.frac (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8e9a0359a9058e3b
  have hBridge2 : q11EdgeS003G030082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082P03AtanDown = N3.frac (-2812441253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2812441253 : Int) * (-2812441253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7909825801576210009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanDown) = N3.frac (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P03AtanDown ^ 2) = (q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanDown) := pow_two q11EdgeS003G030082P03AtanDown
  have hBridge10 : (q11EdgeS003G030082P03AtanDown ^ 2) = N3.frac (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7909825801576210009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7909825801576210009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P03AtanP0 * (q11EdgeS003G030082P03AtanDown ^ 2)) = N3.frac (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7909825801576210009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7909825801576210009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P03AtanP0 * (q11EdgeS003G030082P03AtanDown ^ 2)) = q11EdgeS003G030082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P03AtanDown ^ 2) 0 q11EdgeS003G030082P03AtanP0 q11EdgeS003G030082P03AtanP1 q11EdgeS003G030082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_21d12d7c0eba44ac : q11EdgeS003G030082P03AtanP2 = N3.frac (62565344211280733193297302392471780081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G030082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P03AtanP2_exact : (q11EdgeS003G030082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G030082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G030082P03AtanP2 = N3.frac (62565344211280733193297302392471780081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_21d12d7c0eba44ac
  have hBridge2 : q11EdgeS003G030082P03AtanP1 = N3.frac (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8e9a0359a9058e3b
  have hBridge3 : q11EdgeS003G030082P03AtanDown = N3.frac (-2812441253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2812441253 : Int) * (-2812441253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7909825801576210009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanDown) = N3.frac (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P03AtanDown ^ 2) = (q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanDown) := pow_two q11EdgeS003G030082P03AtanDown
  have hBridge10 : (q11EdgeS003G030082P03AtanDown ^ 2) = N3.frac (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7909825801576210009 : Int) * (7909825801576210009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (62565344211280733193297302392471780081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P03AtanP1 * (q11EdgeS003G030082P03AtanDown ^ 2)) = N3.frac (62565344211280733193297302392471780081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62565344211280733193297302392471780081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (62565344211280733193297302392471780081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P03AtanP1 * (q11EdgeS003G030082P03AtanDown ^ 2)) = q11EdgeS003G030082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P03AtanDown ^ 2) 1 q11EdgeS003G030082P03AtanP1 q11EdgeS003G030082P03AtanP2 q11EdgeS003G030082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cf991d9c93d4439f : q11EdgeS003G030082P03AtanP3 = N3.frac (494880973926885116217610291902508751600333555813719030729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G030082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P03AtanP3_exact : (q11EdgeS003G030082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G030082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G030082P03AtanP3 = N3.frac (494880973926885116217610291902508751600333555813719030729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cf991d9c93d4439f
  have hBridge2 : q11EdgeS003G030082P03AtanP2 = N3.frac (62565344211280733193297302392471780081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_21d12d7c0eba44ac
  have hBridge3 : q11EdgeS003G030082P03AtanDown = N3.frac (-2812441253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2812441253 : Int) * (-2812441253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7909825801576210009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanDown) = N3.frac (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P03AtanDown ^ 2) = (q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanDown) := pow_two q11EdgeS003G030082P03AtanDown
  have hBridge10 : (q11EdgeS003G030082P03AtanDown ^ 2) = N3.frac (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62565344211280733193297302392471780081 : Int) * (7909825801576210009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (494880973926885116217610291902508751600333555813719030729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P03AtanP2 * (q11EdgeS003G030082P03AtanDown ^ 2)) = N3.frac (494880973926885116217610291902508751600333555813719030729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (494880973926885116217610291902508751600333555813719030729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (494880973926885116217610291902508751600333555813719030729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P03AtanP2 * (q11EdgeS003G030082P03AtanDown ^ 2)) = q11EdgeS003G030082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P03AtanDown ^ 2) 2 q11EdgeS003G030082P03AtanP2 q11EdgeS003G030082P03AtanP3 q11EdgeS003G030082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a3096e3aad221e4a : q11EdgeS003G030082P03AtanP4 = N3.frac (3914422296276039550261276655611320372292255594863635301623381083948828366561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G030082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P03AtanP4_exact : (q11EdgeS003G030082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G030082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G030082P03AtanP4 = N3.frac (3914422296276039550261276655611320372292255594863635301623381083948828366561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a3096e3aad221e4a
  have hBridge2 : q11EdgeS003G030082P03AtanP3 = N3.frac (494880973926885116217610291902508751600333555813719030729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cf991d9c93d4439f
  have hBridge3 : q11EdgeS003G030082P03AtanDown = N3.frac (-2812441253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2812441253 : Int) * (-2812441253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7909825801576210009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanDown) = N3.frac (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P03AtanDown ^ 2) = (q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanDown) := pow_two q11EdgeS003G030082P03AtanDown
  have hBridge10 : (q11EdgeS003G030082P03AtanDown ^ 2) = N3.frac (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (494880973926885116217610291902508751600333555813719030729 : Int) * (7909825801576210009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3914422296276039550261276655611320372292255594863635301623381083948828366561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P03AtanP3 * (q11EdgeS003G030082P03AtanDown ^ 2)) = N3.frac (3914422296276039550261276655611320372292255594863635301623381083948828366561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3914422296276039550261276655611320372292255594863635301623381083948828366561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3914422296276039550261276655611320372292255594863635301623381083948828366561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P03AtanP3 * (q11EdgeS003G030082P03AtanDown ^ 2)) = q11EdgeS003G030082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P03AtanDown ^ 2) 3 q11EdgeS003G030082P03AtanP3 q11EdgeS003G030082P03AtanP4 q11EdgeS003G030082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cb0216e2bfb1661b : q11EdgeS003G030082P03AtanP5 = N3.frac (30962398477349413159320099797493819482515497628959389532381712533594915706537467588996569109049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G030082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P03AtanP5_exact : (q11EdgeS003G030082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G030082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G030082P03AtanP5 = N3.frac (30962398477349413159320099797493819482515497628959389532381712533594915706537467588996569109049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cb0216e2bfb1661b
  have hBridge2 : q11EdgeS003G030082P03AtanP4 = N3.frac (3914422296276039550261276655611320372292255594863635301623381083948828366561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a3096e3aad221e4a
  have hBridge3 : q11EdgeS003G030082P03AtanDown = N3.frac (-2812441253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2812441253 : Int) * (-2812441253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7909825801576210009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanDown) = N3.frac (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P03AtanDown ^ 2) = (q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanDown) := pow_two q11EdgeS003G030082P03AtanDown
  have hBridge10 : (q11EdgeS003G030082P03AtanDown ^ 2) = N3.frac (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3914422296276039550261276655611320372292255594863635301623381083948828366561 : Int) * (7909825801576210009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (30962398477349413159320099797493819482515497628959389532381712533594915706537467588996569109049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P03AtanP4 * (q11EdgeS003G030082P03AtanDown ^ 2)) = N3.frac (30962398477349413159320099797493819482515497628959389532381712533594915706537467588996569109049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30962398477349413159320099797493819482515497628959389532381712533594915706537467588996569109049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (30962398477349413159320099797493819482515497628959389532381712533594915706537467588996569109049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P03AtanP4 * (q11EdgeS003G030082P03AtanDown ^ 2)) = q11EdgeS003G030082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P03AtanDown ^ 2) 4 q11EdgeS003G030082P03AtanP4 q11EdgeS003G030082P03AtanP5 q11EdgeS003G030082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_31abf64f45f6c94e : q11EdgeS003G030082P03AtanP6 = N3.frac (244907178354822346205094140648788041619032363429361934335864363281882315908408344690264521597528284160543246271441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G030082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P03AtanP6_exact : (q11EdgeS003G030082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G030082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G030082P03AtanP6 = N3.frac (244907178354822346205094140648788041619032363429361934335864363281882315908408344690264521597528284160543246271441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_31abf64f45f6c94e
  have hBridge2 : q11EdgeS003G030082P03AtanP5 = N3.frac (30962398477349413159320099797493819482515497628959389532381712533594915706537467588996569109049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cb0216e2bfb1661b
  have hBridge3 : q11EdgeS003G030082P03AtanDown = N3.frac (-2812441253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2812441253 : Int) * (-2812441253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7909825801576210009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanDown) = N3.frac (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P03AtanDown ^ 2) = (q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanDown) := pow_two q11EdgeS003G030082P03AtanDown
  have hBridge10 : (q11EdgeS003G030082P03AtanDown ^ 2) = N3.frac (7909825801576210009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30962398477349413159320099797493819482515497628959389532381712533594915706537467588996569109049 : Int) * (7909825801576210009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (244907178354822346205094140648788041619032363429361934335864363281882315908408344690264521597528284160543246271441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P03AtanP5 * (q11EdgeS003G030082P03AtanDown ^ 2)) = N3.frac (244907178354822346205094140648788041619032363429361934335864363281882315908408344690264521597528284160543246271441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (244907178354822346205094140648788041619032363429361934335864363281882315908408344690264521597528284160543246271441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (244907178354822346205094140648788041619032363429361934335864363281882315908408344690264521597528284160543246271441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P03AtanP5 * (q11EdgeS003G030082P03AtanDown ^ 2)) = q11EdgeS003G030082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P03AtanDown ^ 2) 5 q11EdgeS003G030082P03AtanP5 q11EdgeS003G030082P03AtanP6 q11EdgeS003G030082P03AtanP5_exact hBridge19
def q11EdgeS003G030082P03AtanSeries : QI := ⟨((-395482273720111983300108718605182388714578138350627435458153053656603881895513766499623487236683922434497599937737314937298679335926839518367286870688672977117 : Rat) / (45045 * 2 ^ 520)), ((-395482273579492819851124848542593568204277644856088814680323257162941328687813960299921878028062277670053832835261548764840117245397578045069864989075033878307 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G030082P03AtanShifted : QI := ⟨((3574491317708418250696132339695961810947752553357587968777193289661596552446014169885503586963960702442477280524305486869999384932194434435058975813370639274841570063032190899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3574491317721828739183205158515310349834934809578325423978316671237049141993540854905827760119246448218873504175816773281419336794258654551061972432696360569182409172870035533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G030082P03AtanPositive : QI := ⟨((19586881660738668190789763469350088107094498004353601133909465655435568012191160797702778187580640903267803321822036321128809878665473440856041799545918583574302510559275976627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19586881660752078679350561228135777501249052325521138191016388357493025528459824912561047534165450931706557996127957783919660675870800632671349891825799008633686941431745542221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G030082P03AtanValue : QI := ⟨((182570546579 : Rat) / 137438953472), ((730282186317 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_30b2ffd17f25d8d4 : q11EdgeS003G030082P03AtanSeries.lo = N3.frac (-395482273720111983300108718605182388714578138350627435458153053656603881895513766499623487236683922434497599937737314937298679335926839518367286870688672977117) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c2ec64f03c39c49a : q11EdgeS003G030082P03AtanSeries.hi = N3.frac (-395482273579492819851124848542593568204277644856088814680323257162941328687813960299921878028062277670053832835261548764840117245397578045069864989075033878307) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P03AtanSeries_exact : atser q11EdgeS003G030082P03AtanRatio = q11EdgeS003G030082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G030082P03AtanRatio q11EdgeS003G030082P03AtanDown q11EdgeS003G030082P03AtanUp q11EdgeS003G030082P03AtanH0 q11EdgeS003G030082P03AtanP6 q11EdgeS003G030082P03AtanSeries
    q11EdgeS003G030082P03AtanDown_exact q11EdgeS003G030082P03AtanUp_exact q11EdgeS003G030082P03AtanH0_exact q11EdgeS003G030082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P03AtanDown = N3.frac (-2812441253) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G030082P03AtanUp = N3.frac (-703110313) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G030082P03AtanH0 = N3.frac (8947476313593143791492578519912106544620381794785121679205863442319224127136482228614800038103761587699571268054560557994973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5fd3e3e3db4cc7dc
  have hBridge7 : q11EdgeS003G030082P03AtanP6 = N3.frac (244907178354822346205094140648788041619032363429361934335864363281882315908408344690264521597528284160543246271441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_31abf64f45f6c94e
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-2812441253 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2812441252 rfl
  have hBridge11 : q11EdgeS003G030082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-2812441253 : Int) * (8947476313593143791492578519912106544620381794785121679205863442319224127136482228614800038103761587699571268054560557994973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-25164251494589722257154558272742490380221646984263856481223202624663171930111559381057640673508990983723051604690167168091761031821169 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanH0) = N3.frac (-25164251494589722257154558272742490380221646984263856481223202624663171930111559381057640673508990983723051604690167168091761031821169) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G030082P03AtanDown) = N3.frac (2812441253) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-2812441253) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (2812441253 : Int) * (244907178354822346205094140648788041619032363429361934335864363281882315908408344690264521597528284160543246271441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (688787051560931037953454759909235672702447528850826055594062092706544292751985798176343448023198009207418300704339104155573 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G030082P03AtanDown) * q11EdgeS003G030082P03AtanP6) = N3.frac (688787051560931037953454759909235672702447528850826055594062092706544292751985798176343448023198009207418300704339104155573) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (688787051560931037953454759909235672702447528850826055594062092706544292751985798176343448023198009207418300704339104155573 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (688787051560931037953454759909235672702447528850826055594062092706544292751985798176343448023198009207418300704339104155573 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G030082P03AtanDown) * q11EdgeS003G030082P03AtanP6) / (13 : Rat)) = N3.frac (688787051560931037953454759909235672702447528850826055594062092706544292751985798176343448023198009207418300704339104155573) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-25164251494589722257154558272742490380221646984263856481223202624663171930111559381057640673508990983723051604690167168091761031821169 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (688787051560931037953454759909235672702447528850826055594062092706544292751985798176343448023198009207418300704339104155573 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-395482273720111983300108718605182388714578138350627435458153053656603881895513766499623487236683922434497599937737314937298679335926839518367286870688672977117 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanH0) - (((-q11EdgeS003G030082P03AtanDown) * q11EdgeS003G030082P03AtanP6) / (13 : Rat))) = N3.frac (-395482273720111983300108718605182388714578138350627435458153053656603881895513766499623487236683922434497599937737314937298679335926839518367286870688672977117) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-25164251494589722257154558272742490380221646984263856481223202624663171930111559381057640673508990983723051604690167168091761031821169 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (688787051560931037953454759909235672702447528850826055594062092706544292751985798176343448023198009207418300704339104155573 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-395482273720111983300108718605177615420310821098534418016666882653392053934138830275058220386381466082548828676155952877203878573723032109543405800696874856227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanH0) + (((-q11EdgeS003G030082P03AtanDown) * q11EdgeS003G030082P03AtanP6) / (13 : Rat))) = N3.frac (-395482273720111983300108718605177615420310821098534418016666882653392053934138830275058220386381466082548828676155952877203878573723032109543405800696874856227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-703110313 : Int) * 1099511627776 - (-2812441253 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G030082P03AtanUp - q11EdgeS003G030082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-395482273720111983300108718605177615420310821098534418016666882653392053934138830275058220386381466082548828676155952877203878573723032109543405800696874856227 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-395482273579492819851124848542593568204277644856088814680323257162941328687813960299921878028062277670053832835261548764840117245397578045069864989075033878307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanH0) + (((-q11EdgeS003G030082P03AtanDown) * q11EdgeS003G030082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G030082P03AtanUp - q11EdgeS003G030082P03AtanDown)) = N3.frac (-395482273579492819851124848542593568204277644856088814680323257162941328687813960299921878028062277670053832835261548764840117245397578045069864989075033878307) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G030082P03AtanSeries.lo = N3.frac (-395482273720111983300108718605182388714578138350627435458153053656603881895513766499623487236683922434497599937737314937298679335926839518367286870688672977117) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30b2ffd17f25d8d4
  have hBridge53 : q11EdgeS003G030082P03AtanSeries.hi = N3.frac (-395482273579492819851124848542593568204277644856088814680323257162941328687813960299921878028062277670053832835261548764840117245397578045069864989075033878307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2ec64f03c39c49a
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-395482273720111983300108718605182388714578138350627435458153053656603881895513766499623487236683922434497599937737314937298679335926839518367286870688672977117 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-395482273720111983300108718605182388714578138350627435458153053656603881895513766499623487236683922434497599937737314937298679335926839518367286870688672977117 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanH0) - (((-q11EdgeS003G030082P03AtanDown) * q11EdgeS003G030082P03AtanP6) / (13 : Rat))) = q11EdgeS003G030082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-395482273579492819851124848542593568204277644856088814680323257162941328687813960299921878028062277670053832835261548764840117245397578045069864989075033878307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-395482273579492819851124848542593568204277644856088814680323257162941328687813960299921878028062277670053832835261548764840117245397578045069864989075033878307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G030082P03AtanDown * q11EdgeS003G030082P03AtanH0) + (((-q11EdgeS003G030082P03AtanDown) * q11EdgeS003G030082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G030082P03AtanUp - q11EdgeS003G030082P03AtanDown)) = q11EdgeS003G030082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2861f86bf1e452c4 : q11EdgeS003G030082P03AtanShifted.lo = N3.frac (3574491317708418250696132339695961810947752553357587968777193289661596552446014169885503586963960702442477280524305486869999384932194434435058975813370639274841570063032190899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ae398d1366454a0b : q11EdgeS003G030082P03AtanShifted.hi = N3.frac (3574491317721828739183205158515310349834934809578325423978316671237049141993540854905827760119246448218873504175816773281419336794258654551061972432696360569182409172870035533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P03AtanShifted_exact : atanS q11EdgeS003G030082P03AtanReduced = q11EdgeS003G030082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G030082P03AtanReduced q11EdgeS003G030082P03AtanRatio q11EdgeS003G030082P03AtanIndex q11EdgeS003G030082P03AtanSeries q11EdgeS003G030082P03AtanShifted
    q11EdgeS003G030082P03AtanIndex_exact q11EdgeS003G030082P03AtanRatio_exact q11EdgeS003G030082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G030082P03AtanSeries.lo = N3.frac (-395482273720111983300108718605182388714578138350627435458153053656603881895513766499623487236683922434497599937737314937298679335926839518367286870688672977117) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30b2ffd17f25d8d4
  have hBridge9 : q11EdgeS003G030082P03AtanSeries.hi = N3.frac (-395482273579492819851124848542593568204277644856088814680323257162941328687813960299921878028062277670053832835261548764840117245397578045069864989075033878307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2ec64f03c39c49a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-395482273720111983300108718605182388714578138350627435458153053656603881895513766499623487236683922434497599937737314937298679335926839518367286870688672977117 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3574491317708418250696132339695961810947752553357587968777193289661596552446014169885503586963960702442477280524305486869999384932194434435058975813370639274841570063032190899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G030082P03AtanSeries.lo) = N3.frac (3574491317708418250696132339695961810947752553357587968777193289661596552446014169885503586963960702442477280524305486869999384932194434435058975813370639274841570063032190899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-395482273579492819851124848542593568204277644856088814680323257162941328687813960299921878028062277670053832835261548764840117245397578045069864989075033878307 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3574491317721828739183205158515310349834934809578325423978316671237049141993540854905827760119246448218873504175816773281419336794258654551061972432696360569182409172870035533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G030082P03AtanSeries.hi) = N3.frac (3574491317721828739183205158515310349834934809578325423978316671237049141993540854905827760119246448218873504175816773281419336794258654551061972432696360569182409172870035533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G030082P03AtanShifted.lo = N3.frac (3574491317708418250696132339695961810947752553357587968777193289661596552446014169885503586963960702442477280524305486869999384932194434435058975813370639274841570063032190899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2861f86bf1e452c4
  have hBridge21 : q11EdgeS003G030082P03AtanShifted.hi = N3.frac (3574491317721828739183205158515310349834934809578325423978316671237049141993540854905827760119246448218873504175816773281419336794258654551061972432696360569182409172870035533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae398d1366454a0b
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3574491317708418250696132339695961810947752553357587968777193289661596552446014169885503586963960702442477280524305486869999384932194434435058975813370639274841570063032190899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3574491317708418250696132339695961810947752553357587968777193289661596552446014169885503586963960702442477280524305486869999384932194434435058975813370639274841570063032190899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G030082P03AtanSeries.lo) = q11EdgeS003G030082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3574491317721828739183205158515310349834934809578325423978316671237049141993540854905827760119246448218873504175816773281419336794258654551061972432696360569182409172870035533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3574491317721828739183205158515310349834934809578325423978316671237049141993540854905827760119246448218873504175816773281419336794258654551061972432696360569182409172870035533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G030082P03AtanSeries.hi) = q11EdgeS003G030082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G030082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7f7923dbcbacaf4f : q11EdgeS003G030082P03AtanPositive.lo = N3.frac (19586881660738668190789763469350088107094498004353601133909465655435568012191160797702778187580640903267803321822036321128809878665473440856041799545918583574302510559275976627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_54eaac03a3dd46ac : q11EdgeS003G030082P03AtanPositive.hi = N3.frac (19586881660752078679350561228135777501249052325521138191016388357493025528459824912561047534165450931706557996127957783919660675870800632671349891825799008633686941431745542221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P03AtanPositive_exact : atanP q11EdgeS003G030082P03AtanMagnitude = q11EdgeS003G030082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G030082P03AtanMagnitude q11EdgeS003G030082P03AtanReduced q11EdgeS003G030082P03AtanShifted q11EdgeS003G030082P03AtanPositive
    q11EdgeS003G030082P03AtanReduced_exact q11EdgeS003G030082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P03AtanMagnitude = N3.frac (44596431482229113) (11027982519531250) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11027982519531250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11027982519531249 rfl
  have hInt7 : (1 : Int) * 11027982519531250 < (44596431482229113 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33568448962697862 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G030082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G030082P03AtanShifted.lo = N3.frac (3574491317708418250696132339695961810947752553357587968777193289661596552446014169885503586963960702442477280524305486869999384932194434435058975813370639274841570063032190899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2861f86bf1e452c4
  have hBridge24 : q11EdgeS003G030082P03AtanShifted.hi = N3.frac (3574491317721828739183205158515310349834934809578325423978316671237049141993540854905827760119246448218873504175816773281419336794258654551061972432696360569182409172870035533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae398d1366454a0b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3574491317721828739183205158515310349834934809578325423978316671237049141993540854905827760119246448218873504175816773281419336794258654551061972432696360569182409172870035533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19586881660738668190789763469350088107094498004353601133909465655435568012191160797702778187580640903267803321822036321128809878665473440856041799545918583574302510559275976627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G030082P03AtanShifted.hi) = N3.frac (19586881660738668190789763469350088107094498004353601133909465655435568012191160797702778187580640903267803321822036321128809878665473440856041799545918583574302510559275976627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3574491317708418250696132339695961810947752553357587968777193289661596552446014169885503586963960702442477280524305486869999384932194434435058975813370639274841570063032190899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19586881660752078679350561228135777501249052325521138191016388357493025528459824912561047534165450931706557996127957783919660675870800632671349891825799008633686941431745542221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G030082P03AtanShifted.lo) = N3.frac (19586881660752078679350561228135777501249052325521138191016388357493025528459824912561047534165450931706557996127957783919660675870800632671349891825799008633686941431745542221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G030082P03AtanPositive.lo = N3.frac (19586881660738668190789763469350088107094498004353601133909465655435568012191160797702778187580640903267803321822036321128809878665473440856041799545918583574302510559275976627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f7923dbcbacaf4f
  have hBridge46 : q11EdgeS003G030082P03AtanPositive.hi = N3.frac (19586881660752078679350561228135777501249052325521138191016388357493025528459824912561047534165450931706557996127957783919660675870800632671349891825799008633686941431745542221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54eaac03a3dd46ac
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19586881660738668190789763469350088107094498004353601133909465655435568012191160797702778187580640903267803321822036321128809878665473440856041799545918583574302510559275976627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19586881660738668190789763469350088107094498004353601133909465655435568012191160797702778187580640903267803321822036321128809878665473440856041799545918583574302510559275976627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G030082P03AtanShifted.hi) = q11EdgeS003G030082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19586881660752078679350561228135777501249052325521138191016388357493025528459824912561047534165450931706557996127957783919660675870800632671349891825799008633686941431745542221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19586881660752078679350561228135777501249052325521138191016388357493025528459824912561047534165450931706557996127957783919660675870800632671349891825799008633686941431745542221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G030082P03AtanShifted.lo) = q11EdgeS003G030082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G030082P03AtanValue_exact : atanI q11EdgeS003G030082P03AtanArgument = q11EdgeS003G030082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G030082P03AtanArgument q11EdgeS003G030082P03AtanMagnitude q11EdgeS003G030082P03AtanPositive q11EdgeS003G030082P03AtanValue
    q11EdgeS003G030082P03AtanMagnitude_exact q11EdgeS003G030082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P03AtanArgument = N3.frac (44596431482229113) (11027982519531250) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11027982519531250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11027982519531249 rfl
  have hInt7 : (0 : Int) * 11027982519531250 ≤ (44596431482229113 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44596431482229113 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G030082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082P03AtanPositive.lo = N3.frac (19586881660738668190789763469350088107094498004353601133909465655435568012191160797702778187580640903267803321822036321128809878665473440856041799545918583574302510559275976627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f7923dbcbacaf4f
  have hBridge10 : q11EdgeS003G030082P03AtanPositive.hi = N3.frac (19586881660752078679350561228135777501249052325521138191016388357493025528459824912561047534165450931706557996127957783919660675870800632671349891825799008633686941431745542221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54eaac03a3dd46ac
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1460564372632 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19586881660738668190789763469350088107094498004353601133909465655435568012191160797702778187580640903267803321822036321128809878665473440856041799545918583574302510559275976627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 556358949687231514192656686262898162124789033991328480066195750345866569659254151831725293333824425906948073028812697338450783821794919004722441972696284872957197164899991552 rfl
  have hInt13 : (19586881660738668190789763469350088107094498004353601133909465655435568012191160797702778187580640903267803321822036321128809878665473440856041799545918583574302510559275976627 : Int) * 1099511627776 < ((1460564372632 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14188629043580939539281756303097022219035075062409656864161290217243168116245602380639964837548210849979220995623781642522568348289145834003995910553647907127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G030082P03AtanPositive.lo) = N3.frac (1460564372632) 1099511627776 := root129_rdn_cert (1460564372632 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1460564372634 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19586881660752078679350561228135777501249052325521138191016388357493025528459824912561047534165450931706557996127957783919660675870800632671349891825799008633686941431745542221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 556359063173231764304194598116258771698287406023592553242087775281714552568354417068415966875793018453209553159594232654004023235239063592549221128909146013317128443444330495 rfl
  have hInt17 : (19586881660752078679350561228135777501249052325521138191016388357493025528459824912561047534165450931706557996127957783919660675870800632671349891825799008633686941431745542221 : Int) * 1099511627776 ≤ (1460564372634 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14188628930094939289170218391243661609461576690377392790985398192307320133336502115403274164006242257432959515493000107207015108875701689416169131397435045986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G030082P03AtanPositive.hi) = N3.frac (1460564372634) 1099511627776 := root129_rup_cert (1460564372634 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G030082P03AtanValue.lo = N3.frac (182570546579) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G030082P03AtanValue.hi = N3.frac (730282186317) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1460564372632 : Int) * 137438953472 = (182570546579 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G030082P03AtanPositive.lo) = q11EdgeS003G030082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1460564372634 : Int) * 549755813888 = (730282186317 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G030082P03AtanPositive.hi) = q11EdgeS003G030082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G030082P03 : EV := ⟨⟨((-1678062367 : Rat) / 8589934592), ((-26848997869 : Rat) / 137438953472)⟩, ⟨((1222918604377 : Rat) / 2199023255552), ((305729651101 : Rat) / 549755813888)⟩, ⟨((182570546579 : Rat) / 137438953472), ((730282186317 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G030082P03AtU_exact : edge q11EdgeS003G030082P03U q11EdgeS003G030082Y = q11EdgeS003G030082P03 := by
  refine q11Edge082_exact q11EdgeS003G030082P03U q11EdgeS003G030082Y q11EdgeS003G030082P03LogArgument q11EdgeS003G030082P03AtanArgument q11EdgeS003G030082P03LogValue q11EdgeS003G030082P03AtanValue q11EdgeS003G030082P03
    q11EdgeS003G030082P03LogArgument_exact q11EdgeS003G030082P03AtanArgument_exact q11EdgeS003G030082P03LogValue_exact q11EdgeS003G030082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P03U = N3.frac (133789294446687339) (79029677682211250) := rfl
  have hBridge5 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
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
  have hInt17 : 0 < (79029677682211250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79029677682211249 rfl
  have hInt18 : (0 : Int) * 79029677682211250 ≤ (133789294446687339 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133789294446687339 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G030082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63223742145769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63223742145768 rfl
  have hInt22 : (0 : Int) * 63223742145769 ≤ (26467158046875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26467158046875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G030082P03LogValue.lo = N3.frac (1222918604377) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G030082P03LogValue.hi = N3.frac (305729651101) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1222918604377 : Int) * (2199023255552 : Int) = (1222918604377 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P03LogValue.lo) = N3.frac (1222918604377) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (305729651101 : Int) * (549755813888 : Int) = (305729651101 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P03LogValue.hi) = N3.frac (305729651101) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G030082P03AtanValue.lo = N3.frac (182570546579) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G030082P03AtanValue.hi = N3.frac (730282186317) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1222918604377 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-976104651175 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P03LogValue.lo) - (1 : Rat)) = N3.frac (-976104651175) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (79029677682211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6951523964078456826127974400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (133789294446687339 : Int) * (-976104651175 : Int) * (6951523964078456826127974400 : Int) = (-5223694103473324386755358933 : Int) * 79029677682211250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P03LogValue.lo) - (1 : Rat))) = N3.frac (-5223694103473324386755358933) (6951523964078456826127974400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8689404955098071032659968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26467158046875 : Int) * (182570546579 : Int) * (8689404955098071032659968 : Int) = (4832123511010746852890625 : Int) * 63223742145769 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G030082Y * q11EdgeS003G030082P03AtanValue.lo) = N3.frac (4832123511010746852890625) (8689404955098071032659968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6951523964078456826127974400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8689404955098071032659968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6951523964078456826127974400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5223694103473324386755358933 : Int) * 8689404955098071032659968 + (4832123511010746852890625 : Int) * 6951523964078456826127974400) * (6951523964078456826127974400 : Int) = (-1357995294664726904442858933 : Int) * 6951523964078456826127974400 * 8689404955098071032659968 := rfl
  have hBridge57 : ((q11EdgeS003G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P03AtanValue.lo)) = N3.frac (-1357995294664726904442858933) (6951523964078456826127974400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((305729651101 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-244026162787 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P03LogValue.hi) - (1 : Rat)) = N3.frac (-244026162787) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (79029677682211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43447024775490355163299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (133789294446687339 : Int) * (-244026162787 : Int) * (43447024775490355163299840000 : Int) = (-32648088145805199679705853793 : Int) * 79029677682211250 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P03LogValue.hi) - (1 : Rat))) = N3.frac (-32648088145805199679705853793) (43447024775490355163299840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (34757619820392284130639872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26467158046875 : Int) * (730282186317 : Int) * (34757619820392284130639872 : Int) = (19328494044069454569609375 : Int) * 63223742145769 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G030082Y * q11EdgeS003G030082P03AtanValue.hi) = N3.frac (19328494044069454569609375) (34757619820392284130639872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43447024775490355163299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (34757619820392284130639872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (36175707556611453091840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-32648088145805199679705853793 : Int) * 34757619820392284130639872 + (19328494044069454569609375 : Int) * 43447024775490355163299840000) * (36175707556611453091840000 : Int) = (-7067002989773839690003443 : Int) * 43447024775490355163299840000 * 34757619820392284130639872 := rfl
  have hBridge77 : ((q11EdgeS003G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P03AtanValue.hi)) = N3.frac (-7067002989773839690003443) (36175707556611453091840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6951523964078456826127974400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-214791982976 : Int) * 6951523964078456826127974400 ≤ (-1357995294664726904442858933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 633287251561437520191291392 rfl
  have hInt80 : (-1357995294664726904442858933 : Int) * 1099511627776 < ((-214791982976 : Int)+1) * 6951523964078456826127974400 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6318236712517019305936683007 rfl
  have hBridge81 : (rdn ((q11EdgeS003G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P03AtanValue.lo))) = N3.frac (-214791982976) 1099511627776 := root129_rdn_cert (-214791982976 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (36175707556611453091840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-214791982952 : Int)-1) * 36175707556611453091840000 < (-7067002989773839690003443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28307355289695575429087231 rfl
  have hInt84 : (-7067002989773839690003443 : Int) * 1099511627776 ≤ (-214791982952 : Int) * 36175707556611453091840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7868352266915877662752768 rfl
  have hBridge85 : (rup ((q11EdgeS003G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P03AtanValue.hi))) = N3.frac (-214791982952) 1099511627776 := root129_rup_cert (-214791982952 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G030082P03.g.lo = N3.frac (-1678062367) (8589934592) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-214791982976 : Int) * 8589934592 = (-1678062367 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P03AtanValue.lo))) = q11EdgeS003G030082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G030082P03.g.hi = N3.frac (-26848997869) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-214791982952 : Int) * 137438953472 = (-26848997869 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G030082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P03AtanValue.hi))) = q11EdgeS003G030082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G030082P03.l.lo = N3.frac (1222918604377) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1222918604377 : Int) * 2199023255552 = (1222918604377 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P03LogValue.lo) = q11EdgeS003G030082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G030082P03.l.hi = N3.frac (305729651101) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (305729651101 : Int) * 549755813888 = (305729651101 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P03LogValue.hi) = q11EdgeS003G030082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G030082P03.a.lo = N3.frac (182570546579) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (182570546579 : Int) * 137438953472 = (182570546579 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G030082P03AtanValue.lo = q11EdgeS003G030082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G030082P03.a.hi = N3.frac (730282186317) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (730282186317 : Int) * 549755813888 = (730282186317 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G030082P03AtanValue.hi = q11EdgeS003G030082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G030082P03_exact : edge (q11EdgeS003G030082X - pinnedEdge 3) q11EdgeS003G030082Y = q11EdgeS003G030082P03 := by
  rw [q11EdgeS003G030082P03U_exact]
  exact q11EdgeS003G030082P03AtU_exact

end Li2Lean.P0.Q11Data
end
