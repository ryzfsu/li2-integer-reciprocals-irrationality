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
def q11EdgeS003G030082F03U : Rat := ((1839146859543234981 : Rat) / 316118710728845000)
def q11EdgeS003G030082F03LogArgument : Rat := ((3399973932344700200922685243207070361 : Rat) / 99931039272867182911115034025000000)
def q11EdgeS003G030082F03AtanArgument : Rat := ((613048953181078327 : Rat) / 44111930078125000)
theorem q11EdgeS003G030082F03U_exact : q11EdgeS003G030082X + frequencyEdge 3 = q11EdgeS003G030082F03U := by
  have hBridge1 : q11EdgeS003G030082X = N3.frac (732731371992277481) (316118710728845000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((732731371992277481 : Int) * 2 + (7 : Int) * 316118710728845000) * (316118710728845000 : Int) = (1839146859543234981 : Int) * 316118710728845000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G030082X + frequencyEdge 3) = N3.frac (1839146859543234981) (316118710728845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G030082F03U = N3.frac (1839146859543234981) (316118710728845000) := rfl
  have hInt9 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1839146859543234981 : Int) * 316118710728845000 = (1839146859543234981 : Int) * 316118710728845000 := rfl
  have hBridge12 : (q11EdgeS003G030082X + frequencyEdge 3) = q11EdgeS003G030082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G030082F03LogArgument_exact : q11EdgeS003G030082F03U ^ 2 + q11EdgeS003G030082Y ^ 2 = q11EdgeS003G030082F03LogArgument := by
  have hBridge1 : q11EdgeS003G030082F03U = N3.frac (1839146859543234981) (316118710728845000) := rfl
  have hInt2 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1839146859543234981 : Int) * (1839146859543234981 : Int) * (99931039272867182911115034025000000 : Int) = (3382461170967743699305253602582070361 : Int) * 316118710728845000 * 316118710728845000 := rfl
  have hBridge6 : (q11EdgeS003G030082F03U * q11EdgeS003G030082F03U) = N3.frac (3382461170967743699305253602582070361) (99931039272867182911115034025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F03U ^ 2) = (q11EdgeS003G030082F03U * q11EdgeS003G030082F03U) := pow_two q11EdgeS003G030082F03U
  have hBridge8 : (q11EdgeS003G030082F03U ^ 2) = N3.frac (3382461170967743699305253602582070361) (99931039272867182911115034025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
  have hInt10 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3997241570914687316444601361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26467158046875 : Int) * (26467158046875 : Int) * (3997241570914687316444601361 : Int) = (700510455078260064697265625 : Int) * 63223742145769 * 63223742145769 := rfl
  have hBridge14 : (q11EdgeS003G030082Y * q11EdgeS003G030082Y) = N3.frac (700510455078260064697265625) (3997241570914687316444601361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G030082Y ^ 2) = (q11EdgeS003G030082Y * q11EdgeS003G030082Y) := pow_two q11EdgeS003G030082Y
  have hBridge16 : (q11EdgeS003G030082Y ^ 2) = N3.frac (700510455078260064697265625) (3997241570914687316444601361) := hBridge15.trans hBridge14
  have hInt17 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3997241570914687316444601361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3382461170967743699305253602582070361 : Int) * 3997241570914687316444601361 + (700510455078260064697265625 : Int) * 99931039272867182911115034025000000) * (99931039272867182911115034025000000 : Int) = (3399973932344700200922685243207070361 : Int) * 99931039272867182911115034025000000 * 3997241570914687316444601361 := rfl
  have hBridge21 : ((q11EdgeS003G030082F03U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = N3.frac (3399973932344700200922685243207070361) (99931039272867182911115034025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G030082F03LogArgument = N3.frac (3399973932344700200922685243207070361) (99931039272867182911115034025000000) := rfl
  have hInt23 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3399973932344700200922685243207070361 : Int) * 99931039272867182911115034025000000 = (3399973932344700200922685243207070361 : Int) * 99931039272867182911115034025000000 := rfl
  have hBridge26 : ((q11EdgeS003G030082F03U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = q11EdgeS003G030082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G030082F03AtanArgument_exact : q11EdgeS003G030082F03U / q11EdgeS003G030082Y = q11EdgeS003G030082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G030082F03U = N3.frac (1839146859543234981) (316118710728845000) := rfl
  have hBridge2 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44111930078125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26467158046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1839146859543234981 : Int) * 63223742145769 * (44111930078125000 : Int) = (613048953181078327 : Int) * 316118710728845000 * (26467158046875 : Int) := rfl
  have hBridge8 : (q11EdgeS003G030082F03U / q11EdgeS003G030082Y) = N3.frac (613048953181078327) (44111930078125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G030082F03AtanArgument = N3.frac (613048953181078327) (44111930078125000) := rfl
  have hInt10 : (44111930078125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (44111930078125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (613048953181078327 : Int) * 44111930078125000 = (613048953181078327 : Int) * 44111930078125000 := rfl
  have hBridge13 : (q11EdgeS003G030082F03U / q11EdgeS003G030082Y) = q11EdgeS003G030082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G030082F03LogK : Int := 5
def q11EdgeS003G030082F03LogDown : Rat := ((584514159081 : Rat) / 549755813888)
def q11EdgeS003G030082F03LogUp : Rat := ((1169028318163 : Rat) / 1099511627776)
def q11EdgeS003G030082F03LogY : Rat := ((34758345193 : Rat) / 1134269972969)
theorem q11EdgeS003G030082F03LogK_exact : logRed q11EdgeS003G030082F03LogArgument = q11EdgeS003G030082F03LogK := by
  have hBridge1 : q11EdgeS003G030082F03LogArgument = N3.frac (3399973932344700200922685243207070361) (99931039272867182911115034025000000) := rfl
  have hInt2 : (99931039272867182911115034025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-18004968160716962306437342569636759 : Int) * 3399973932344700200922685243207070361 + (612586668212057476664374748211295453 : Int) * 99931039272867182911115034025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G030082F03LogArgument.num = (3399973932344700200922685243207070361 : Int) ∧ q11EdgeS003G030082F03LogArgument.den = (99931039272867182911115034025000000 : Nat) := N3.canonical hInt2 (-18004968160716962306437342569636759) (612586668212057476664374748211295453) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 121 ≤ 3399973932344700200922685243207070361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3399973932344700200922685243207070361 : Nat) < 2 ^ (121 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3399973932344700200922685243207070361 = 121 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 116 ≤ 99931039272867182911115034025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99931039272867182911115034025000000 : Nat) < 2 ^ (116 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99931039272867182911115034025000000 = 116 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3197793256731749853155681088800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3399973932344700200922685243207070361 : Int) * 1 * (3197793256731749853155681088800000000 : Int) = (3399973932344700200922685243207070361 : Int) * 99931039272867182911115034025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G030082F03LogArgument / pow2z (5 : Int)) = N3.frac (3399973932344700200922685243207070361) (3197793256731749853155681088800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3197793256731749853155681088800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3197793256731749853155681088799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3399973932344700200922685243207070361 : Int) * 3 ≤ (4 : Int) * 3197793256731749853155681088800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2591251229892898809854668625578788917 rfl
  have hBridge42 : (q11EdgeS003G030082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3197793256731749853155681088800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3197793256731749853155681088799999999 rfl
  have hInt45 : (2 : Int) * 3197793256731749853155681088800000000 ≤ (3399973932344700200922685243207070361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3804335283570600896456693552021211083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G030082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (121 : Int) - 116 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G030082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G030082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3399973932344700200922685243207070361 : Int) - (Nat.log2 99931039272867182911115034025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G030082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G030082F03LogDown_exact : rdn (q11EdgeS003G030082F03LogArgument / pow2z q11EdgeS003G030082F03LogK) = q11EdgeS003G030082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G030082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G030082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G030082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F03LogArgument = N3.frac (3399973932344700200922685243207070361) (99931039272867182911115034025000000) := rfl
  have hInt10 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3197793256731749853155681088800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3399973932344700200922685243207070361 : Int) * 1 * (3197793256731749853155681088800000000 : Int) = (3399973932344700200922685243207070361 : Int) * 99931039272867182911115034025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F03LogArgument / pow2z q11EdgeS003G030082F03LogK) = N3.frac (3399973932344700200922685243207070361) (3197793256731749853155681088800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3197793256731749853155681088800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1169028318162 : Int) * 3197793256731749853155681088800000000 ≤ (3399973932344700200922685243207070361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1386798621339577288007404469673947136 rfl
  have hInt18 : (3399973932344700200922685243207070361 : Int) * 1099511627776 < ((1169028318162 : Int)+1) * 3197793256731749853155681088800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1810994635392172565148276619126052863 rfl
  have hBridge19 : (rdn (q11EdgeS003G030082F03LogArgument / pow2z q11EdgeS003G030082F03LogK)) = N3.frac (1169028318162) 1099511627776 := root129_rdn_cert (1169028318162 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G030082F03LogDown = N3.frac (584514159081) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1169028318162 : Int) * 549755813888 = (584514159081 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G030082F03LogArgument / pow2z q11EdgeS003G030082F03LogK)) = q11EdgeS003G030082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G030082F03LogUp_exact : rup (q11EdgeS003G030082F03LogArgument / pow2z q11EdgeS003G030082F03LogK) = q11EdgeS003G030082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G030082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G030082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G030082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F03LogArgument = N3.frac (3399973932344700200922685243207070361) (99931039272867182911115034025000000) := rfl
  have hInt10 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3197793256731749853155681088800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3399973932344700200922685243207070361 : Int) * 1 * (3197793256731749853155681088800000000 : Int) = (3399973932344700200922685243207070361 : Int) * 99931039272867182911115034025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F03LogArgument / pow2z q11EdgeS003G030082F03LogK) = N3.frac (3399973932344700200922685243207070361) (3197793256731749853155681088800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3197793256731749853155681088800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1169028318163 : Int)-1) * 3197793256731749853155681088800000000 < (3399973932344700200922685243207070361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1386798621339577288007404469673947135 rfl
  have hInt18 : (3399973932344700200922685243207070361 : Int) * 1099511627776 ≤ (1169028318163 : Int) * 3197793256731749853155681088800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1810994635392172565148276619126052864 rfl
  have hBridge19 : (rup (q11EdgeS003G030082F03LogArgument / pow2z q11EdgeS003G030082F03LogK)) = N3.frac (1169028318163) 1099511627776 := root129_rup_cert (1169028318163 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G030082F03LogUp = N3.frac (1169028318163) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1169028318163 : Int) * 1099511627776 = (1169028318163 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G030082F03LogArgument / pow2z q11EdgeS003G030082F03LogK)) = q11EdgeS003G030082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G030082F03LogY_exact : logCoordinate q11EdgeS003G030082F03LogDown = q11EdgeS003G030082F03LogY := by
  have hBridge1 : q11EdgeS003G030082F03LogDown = N3.frac (584514159081) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((584514159081 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (34758345193 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G030082F03LogDown - (1 : Rat)) = N3.frac (34758345193) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((584514159081 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1134269972969 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G030082F03LogDown + (1 : Rat)) = N3.frac (1134269972969) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34758345193 : Int) * 549755813888 * (1134269972969 : Int) = (34758345193 : Int) * 549755813888 * (1134269972969 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G030082F03LogDown - (1 : Rat)) / (q11EdgeS003G030082F03LogDown + (1 : Rat))) = N3.frac (34758345193) (1134269972969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G030082F03LogDown = ((q11EdgeS003G030082F03LogDown - (1 : Rat)) / (q11EdgeS003G030082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G030082F03LogDown = N3.frac (34758345193) (1134269972969) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G030082F03LogY = N3.frac (34758345193) (1134269972969) := rfl
  have hInt23 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34758345193 : Int) * 1134269972969 = (34758345193 : Int) * 1134269972969 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G030082F03LogDown = q11EdgeS003G030082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G030082F03LogH0 : Rat := ((158676591511694166107974430520586098668797640474999419966918629977935184829842073039049526613625045499899386011159897361884 : Rat) / 158626911039652062452921705276547143552875418636431500300611130824239163141008440178396653624052900707949144141738791786045)
def q11EdgeS003G030082F03LogH1 : Rat := ((41121365693176649642938806130067120821599832381965024644780296275560580941377934093614853442228911 : Rat) / 123294583128106966101915985771681510526176525025998762563751824247617238823941238545016265795604845)
def q11EdgeS003G030082F03LogH2 : Rat := ((19179290505530620225234132516785795216999615877642107133614026083953876704 : Rat) / 95832126649265315866739395283839591203155589604368123363187713254623455645)
def q11EdgeS003G030082F03LogH3 : Rat := ((2129744634050316772606967009068915658642364266635 : Rat) / 14897323572729181308773853254395888657215171163689)
def q11EdgeS003G030082F03LogH4 : Rat := ((1287556851855914328480892 : Rat) / 11579115344211863916074649)
def q11EdgeS003G030082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082F03LogP1 : Rat := ((1208142560555746207249 : Rat) / 1286568371579095990674961)
def q11EdgeS003G030082F03LogP2 : Rat := ((1459608446626194891381048681751648460148001 : Rat) / 1655258174747686812085983694932876517468352351521)
def q11EdgeS003G030082F03LogP3 : Rat := ((1763415086115766317413134350793779179382973776503362680959059249 : Rat) / 2129602814428118130371986561863102026736790880097069408070838072324965681)
def q11EdgeS003G030082F03LogP4 : Rat := ((2130456817462533620995782562435467690325365830242951730320911099316223047478824296001 : Rat) / 2739879625069043691153688572704033567248367222799972501416707205502605307198694189889250351013441)
def q11EdgeS003G030082F03LogP5 : Rat := ((2573895554602631368968492666210698363885176416302049236362277561400744179191166446692922956704228267911249 : Rat) / 3525042467547823610064926783923269856730564858587366673346914018316425847577965337297703413867842237954425425371973150801)
def q11EdgeS003G030082F03LogP6 : Rat := ((3109632765940675537167373057716531133359115934079539967157892857556044751036994857645295856069275574576800116630649283092444001 : Rat) / 4535208147220161746512488031380899600453841304746772467919208179134253549351412351683195868916257142577992515641487797040690764722016757827793761)
theorem q11EdgeS003G030082F03LogH6_exact : hsum (q11EdgeS003G030082F03LogY ^ 2) 6 0 = q11EdgeS003G030082F03LogH6 := by
  have hBridge1 : q11EdgeS003G030082F03LogY = N3.frac (34758345193) (1134269972969) := rfl
  have hInt2 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34758345193 : Int) * (34758345193 : Int) * (1286568371579095990674961 : Int) = (1208142560555746207249 : Int) * 1134269972969 * 1134269972969 := rfl
  have hBridge6 : (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogY) = N3.frac (1208142560555746207249) (1286568371579095990674961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F03LogY ^ 2) = (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogY) := pow_two q11EdgeS003G030082F03LogY
  have hBridge8 : (q11EdgeS003G030082F03LogY ^ 2) = N3.frac (1208142560555746207249) (1286568371579095990674961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G030082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G030082F03LogH5_exact : hsum (q11EdgeS003G030082F03LogY ^ 2) 5 1 = q11EdgeS003G030082F03LogH5 := by
  have hBridge1 : q11EdgeS003G030082F03LogY = N3.frac (34758345193) (1134269972969) := rfl
  have hInt2 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34758345193 : Int) * (34758345193 : Int) * (1286568371579095990674961 : Int) = (1208142560555746207249 : Int) * 1134269972969 * 1134269972969 := rfl
  have hBridge6 : (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogY) = N3.frac (1208142560555746207249) (1286568371579095990674961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F03LogY ^ 2) = (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogY) := pow_two q11EdgeS003G030082F03LogY
  have hBridge8 : (q11EdgeS003G030082F03LogY ^ 2) = N3.frac (1208142560555746207249) (1286568371579095990674961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1208142560555746207249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1286568371579095990674961 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G030082F03LogY ^ 2) * q11EdgeS003G030082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082F03LogY ^ 2) * q11EdgeS003G030082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082F03LogY ^ 2) * q11EdgeS003G030082F03LogH6)) = q11EdgeS003G030082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082F03LogY ^ 2) 5 0 q11EdgeS003G030082F03LogH6 q11EdgeS003G030082F03LogH5 q11EdgeS003G030082F03LogH6_exact hBridge32
theorem q11EdgeS003G030082F03LogH4_exact : hsum (q11EdgeS003G030082F03LogY ^ 2) 4 2 = q11EdgeS003G030082F03LogH4 := by
  have hBridge1 : q11EdgeS003G030082F03LogY = N3.frac (34758345193) (1134269972969) := rfl
  have hInt2 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34758345193 : Int) * (34758345193 : Int) * (1286568371579095990674961 : Int) = (1208142560555746207249 : Int) * 1134269972969 * 1134269972969 := rfl
  have hBridge6 : (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogY) = N3.frac (1208142560555746207249) (1286568371579095990674961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F03LogY ^ 2) = (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogY) := pow_two q11EdgeS003G030082F03LogY
  have hBridge8 : (q11EdgeS003G030082F03LogY ^ 2) = N3.frac (1208142560555746207249) (1286568371579095990674961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F03LogH4 = N3.frac (1287556851855914328480892) (11579115344211863916074649) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1208142560555746207249 : Int) * (1 : Int) * (1286568371579095990674961 : Int) = (109831141868704200659 : Int) * 1286568371579095990674961 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G030082F03LogY ^ 2) * q11EdgeS003G030082F03LogH5) = N3.frac (109831141868704200659) (1286568371579095990674961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11579115344211863916074649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1286568371579095990674961 + (109831141868704200659 : Int) * 9) * (11579115344211863916074649 : Int) = (1287556851855914328480892 : Int) * 9 * 1286568371579095990674961 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082F03LogY ^ 2) * q11EdgeS003G030082F03LogH5)) = N3.frac (1287556851855914328480892) (11579115344211863916074649) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11579115344211863916074649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11579115344211863916074649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1287556851855914328480892 : Int) * 11579115344211863916074649 = (1287556851855914328480892 : Int) * 11579115344211863916074649 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082F03LogY ^ 2) * q11EdgeS003G030082F03LogH5)) = q11EdgeS003G030082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082F03LogY ^ 2) 4 1 q11EdgeS003G030082F03LogH5 q11EdgeS003G030082F03LogH4 q11EdgeS003G030082F03LogH5_exact hBridge32
theorem q11EdgeS003G030082F03LogH3_exact : hsum (q11EdgeS003G030082F03LogY ^ 2) 3 3 = q11EdgeS003G030082F03LogH3 := by
  have hBridge1 : q11EdgeS003G030082F03LogY = N3.frac (34758345193) (1134269972969) := rfl
  have hInt2 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34758345193 : Int) * (34758345193 : Int) * (1286568371579095990674961 : Int) = (1208142560555746207249 : Int) * 1134269972969 * 1134269972969 := rfl
  have hBridge6 : (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogY) = N3.frac (1208142560555746207249) (1286568371579095990674961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F03LogY ^ 2) = (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogY) := pow_two q11EdgeS003G030082F03LogY
  have hBridge8 : (q11EdgeS003G030082F03LogY ^ 2) = N3.frac (1208142560555746207249) (1286568371579095990674961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F03LogH3 = N3.frac (2129744634050316772606967009068915658642364266635) (14897323572729181308773853254395888657215171163689) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082F03LogH4 = N3.frac (1287556851855914328480892) (11579115344211863916074649) := rfl
  have hInt19 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11579115344211863916074649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14897323572729181308773853254395888657215171163689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1208142560555746207249 : Int) * (1287556851855914328480892 : Int) * (14897323572729181308773853254395888657215171163689 : Int) = (1555552231862299924987972726645850468768386108 : Int) * 1286568371579095990674961 * 11579115344211863916074649 := rfl
  have hBridge23 : ((q11EdgeS003G030082F03LogY ^ 2) * q11EdgeS003G030082F03LogH4) = N3.frac (1555552231862299924987972726645850468768386108) (14897323572729181308773853254395888657215171163689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14897323572729181308773853254395888657215171163689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14897323572729181308773853254395888657215171163689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14897323572729181308773853254395888657215171163689 + (1555552231862299924987972726645850468768386108 : Int) * 7) * (14897323572729181308773853254395888657215171163689 : Int) = (2129744634050316772606967009068915658642364266635 : Int) * 7 * 14897323572729181308773853254395888657215171163689 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082F03LogY ^ 2) * q11EdgeS003G030082F03LogH4)) = N3.frac (2129744634050316772606967009068915658642364266635) (14897323572729181308773853254395888657215171163689) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14897323572729181308773853254395888657215171163689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14897323572729181308773853254395888657215171163689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2129744634050316772606967009068915658642364266635 : Int) * 14897323572729181308773853254395888657215171163689 = (2129744634050316772606967009068915658642364266635 : Int) * 14897323572729181308773853254395888657215171163689 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082F03LogY ^ 2) * q11EdgeS003G030082F03LogH4)) = q11EdgeS003G030082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082F03LogY ^ 2) 3 2 q11EdgeS003G030082F03LogH4 q11EdgeS003G030082F03LogH3 q11EdgeS003G030082F03LogH4_exact hBridge32
theorem q11EdgeS003G030082F03LogH2_exact : hsum (q11EdgeS003G030082F03LogY ^ 2) 2 4 = q11EdgeS003G030082F03LogH2 := by
  have hBridge1 : q11EdgeS003G030082F03LogY = N3.frac (34758345193) (1134269972969) := rfl
  have hInt2 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34758345193 : Int) * (34758345193 : Int) * (1286568371579095990674961 : Int) = (1208142560555746207249 : Int) * 1134269972969 * 1134269972969 := rfl
  have hBridge6 : (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogY) = N3.frac (1208142560555746207249) (1286568371579095990674961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F03LogY ^ 2) = (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogY) := pow_two q11EdgeS003G030082F03LogY
  have hBridge8 : (q11EdgeS003G030082F03LogY ^ 2) = N3.frac (1208142560555746207249) (1286568371579095990674961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F03LogH2 = N3.frac (19179290505530620225234132516785795216999615877642107133614026083953876704) (95832126649265315866739395283839591203155589604368123363187713254623455645) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082F03LogH3 = N3.frac (2129744634050316772606967009068915658642364266635) (14897323572729181308773853254395888657215171163689) := rfl
  have hInt19 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14897323572729181308773853254395888657215171163689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19166425329853063173347879056767918240631117920873624672637542650924691129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1208142560555746207249 : Int) * (2129744634050316772606967009068915658642364266635 : Int) * (19166425329853063173347879056767918240631117920873624672637542650924691129 : Int) = (2573035135511410377250692003575395273699591353696492195296686605837115 : Int) * 1286568371579095990674961 * 14897323572729181308773853254395888657215171163689 := rfl
  have hBridge23 : ((q11EdgeS003G030082F03LogY ^ 2) * q11EdgeS003G030082F03LogH3) = N3.frac (2573035135511410377250692003575395273699591353696492195296686605837115) (19166425329853063173347879056767918240631117920873624672637542650924691129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19166425329853063173347879056767918240631117920873624672637542650924691129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95832126649265315866739395283839591203155589604368123363187713254623455645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19166425329853063173347879056767918240631117920873624672637542650924691129 + (2573035135511410377250692003575395273699591353696492195296686605837115 : Int) * 5) * (95832126649265315866739395283839591203155589604368123363187713254623455645 : Int) = (19179290505530620225234132516785795216999615877642107133614026083953876704 : Int) * 5 * 19166425329853063173347879056767918240631117920873624672637542650924691129 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082F03LogY ^ 2) * q11EdgeS003G030082F03LogH3)) = N3.frac (19179290505530620225234132516785795216999615877642107133614026083953876704) (95832126649265315866739395283839591203155589604368123363187713254623455645) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95832126649265315866739395283839591203155589604368123363187713254623455645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95832126649265315866739395283839591203155589604368123363187713254623455645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19179290505530620225234132516785795216999615877642107133614026083953876704 : Int) * 95832126649265315866739395283839591203155589604368123363187713254623455645 = (19179290505530620225234132516785795216999615877642107133614026083953876704 : Int) * 95832126649265315866739395283839591203155589604368123363187713254623455645 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082F03LogY ^ 2) * q11EdgeS003G030082F03LogH3)) = q11EdgeS003G030082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082F03LogY ^ 2) 2 3 q11EdgeS003G030082F03LogH3 q11EdgeS003G030082F03LogH2 q11EdgeS003G030082F03LogH3_exact hBridge32
theorem q11EdgeS003G030082F03LogH1_exact : hsum (q11EdgeS003G030082F03LogY ^ 2) 1 5 = q11EdgeS003G030082F03LogH1 := by
  have hBridge1 : q11EdgeS003G030082F03LogY = N3.frac (34758345193) (1134269972969) := rfl
  have hInt2 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34758345193 : Int) * (34758345193 : Int) * (1286568371579095990674961 : Int) = (1208142560555746207249 : Int) * 1134269972969 * 1134269972969 := rfl
  have hBridge6 : (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogY) = N3.frac (1208142560555746207249) (1286568371579095990674961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F03LogY ^ 2) = (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogY) := pow_two q11EdgeS003G030082F03LogY
  have hBridge8 : (q11EdgeS003G030082F03LogY ^ 2) = N3.frac (1208142560555746207249) (1286568371579095990674961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F03LogH1 = N3.frac (41121365693176649642938806130067120821599832381965024644780296275560580941377934093614853442228911) (123294583128106966101915985771681510526176525025998762563751824247617238823941238545016265795604845) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082F03LogH2 = N3.frac (19179290505530620225234132516785795216999615877642107133614026083953876704) (95832126649265315866739395283839591203155589604368123363187713254623455645) := rfl
  have hInt19 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95832126649265315866739395283839591203155589604368123363187713254623455645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (123294583128106966101915985771681510526176525025998762563751824247617238823941238545016265795604845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1208142560555746207249 : Int) * (19179290505530620225234132516785795216999615877642107133614026083953876704 : Int) * (123294583128106966101915985771681510526176525025998762563751824247617238823941238545016265795604845 : Int) = (23171317140994275633477539506617312874324039965437123529688193021501333397521245276098177027296 : Int) * 1286568371579095990674961 * 95832126649265315866739395283839591203155589604368123363187713254623455645 := rfl
  have hBridge23 : ((q11EdgeS003G030082F03LogY ^ 2) * q11EdgeS003G030082F03LogH2) = N3.frac (23171317140994275633477539506617312874324039965437123529688193021501333397521245276098177027296) (123294583128106966101915985771681510526176525025998762563751824247617238823941238545016265795604845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (123294583128106966101915985771681510526176525025998762563751824247617238823941238545016265795604845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (123294583128106966101915985771681510526176525025998762563751824247617238823941238545016265795604845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 123294583128106966101915985771681510526176525025998762563751824247617238823941238545016265795604845 + (23171317140994275633477539506617312874324039965437123529688193021501333397521245276098177027296 : Int) * 3) * (123294583128106966101915985771681510526176525025998762563751824247617238823941238545016265795604845 : Int) = (41121365693176649642938806130067120821599832381965024644780296275560580941377934093614853442228911 : Int) * 3 * 123294583128106966101915985771681510526176525025998762563751824247617238823941238545016265795604845 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082F03LogY ^ 2) * q11EdgeS003G030082F03LogH2)) = N3.frac (41121365693176649642938806130067120821599832381965024644780296275560580941377934093614853442228911) (123294583128106966101915985771681510526176525025998762563751824247617238823941238545016265795604845) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (123294583128106966101915985771681510526176525025998762563751824247617238823941238545016265795604845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123294583128106966101915985771681510526176525025998762563751824247617238823941238545016265795604845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41121365693176649642938806130067120821599832381965024644780296275560580941377934093614853442228911 : Int) * 123294583128106966101915985771681510526176525025998762563751824247617238823941238545016265795604845 = (41121365693176649642938806130067120821599832381965024644780296275560580941377934093614853442228911 : Int) * 123294583128106966101915985771681510526176525025998762563751824247617238823941238545016265795604845 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082F03LogY ^ 2) * q11EdgeS003G030082F03LogH2)) = q11EdgeS003G030082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082F03LogY ^ 2) 1 4 q11EdgeS003G030082F03LogH2 q11EdgeS003G030082F03LogH1 q11EdgeS003G030082F03LogH2_exact hBridge32
theorem q11EdgeS003G030082F03LogH0_exact : hsum (q11EdgeS003G030082F03LogY ^ 2) 0 6 = q11EdgeS003G030082F03LogH0 := by
  have hBridge1 : q11EdgeS003G030082F03LogY = N3.frac (34758345193) (1134269972969) := rfl
  have hInt2 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34758345193 : Int) * (34758345193 : Int) * (1286568371579095990674961 : Int) = (1208142560555746207249 : Int) * 1134269972969 * 1134269972969 := rfl
  have hBridge6 : (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogY) = N3.frac (1208142560555746207249) (1286568371579095990674961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F03LogY ^ 2) = (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogY) := pow_two q11EdgeS003G030082F03LogY
  have hBridge8 : (q11EdgeS003G030082F03LogY ^ 2) = N3.frac (1208142560555746207249) (1286568371579095990674961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082F03LogH0 = N3.frac (158676591511694166107974430520586098668797640474999419966918629977935184829842073039049526613625045499899386011159897361884) (158626911039652062452921705276547143552875418636431500300611130824239163141008440178396653624052900707949144141738791786045) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082F03LogH1 = N3.frac (41121365693176649642938806130067120821599832381965024644780296275560580941377934093614853442228911) (123294583128106966101915985771681510526176525025998762563751824247617238823941238545016265795604845) := rfl
  have hInt19 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (123294583128106966101915985771681510526176525025998762563751824247617238823941238545016265795604845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (158626911039652062452921705276547143552875418636431500300611130824239163141008440178396653624052900707949144141738791786045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1208142560555746207249 : Int) * (41121365693176649642938806130067120821599832381965024644780296275560580941377934093614853442228911 : Int) * (158626911039652062452921705276547143552875418636431500300611130824239163141008440178396653624052900707949144141738791786045 : Int) = (49680472042103655052725244038955115922221838567919666307499153696021688833632860652872989572144791950241869421105575839 : Int) * 1286568371579095990674961 * 123294583128106966101915985771681510526176525025998762563751824247617238823941238545016265795604845 := rfl
  have hBridge23 : ((q11EdgeS003G030082F03LogY ^ 2) * q11EdgeS003G030082F03LogH1) = N3.frac (49680472042103655052725244038955115922221838567919666307499153696021688833632860652872989572144791950241869421105575839) (158626911039652062452921705276547143552875418636431500300611130824239163141008440178396653624052900707949144141738791786045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (158626911039652062452921705276547143552875418636431500300611130824239163141008440178396653624052900707949144141738791786045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (158626911039652062452921705276547143552875418636431500300611130824239163141008440178396653624052900707949144141738791786045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 158626911039652062452921705276547143552875418636431500300611130824239163141008440178396653624052900707949144141738791786045 + (49680472042103655052725244038955115922221838567919666307499153696021688833632860652872989572144791950241869421105575839 : Int) * 1) * (158626911039652062452921705276547143552875418636431500300611130824239163141008440178396653624052900707949144141738791786045 : Int) = (158676591511694166107974430520586098668797640474999419966918629977935184829842073039049526613625045499899386011159897361884 : Int) * 1 * 158626911039652062452921705276547143552875418636431500300611130824239163141008440178396653624052900707949144141738791786045 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082F03LogY ^ 2) * q11EdgeS003G030082F03LogH1)) = N3.frac (158676591511694166107974430520586098668797640474999419966918629977935184829842073039049526613625045499899386011159897361884) (158626911039652062452921705276547143552875418636431500300611130824239163141008440178396653624052900707949144141738791786045) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (158626911039652062452921705276547143552875418636431500300611130824239163141008440178396653624052900707949144141738791786045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (158626911039652062452921705276547143552875418636431500300611130824239163141008440178396653624052900707949144141738791786045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (158676591511694166107974430520586098668797640474999419966918629977935184829842073039049526613625045499899386011159897361884 : Int) * 158626911039652062452921705276547143552875418636431500300611130824239163141008440178396653624052900707949144141738791786045 = (158676591511694166107974430520586098668797640474999419966918629977935184829842073039049526613625045499899386011159897361884 : Int) * 158626911039652062452921705276547143552875418636431500300611130824239163141008440178396653624052900707949144141738791786045 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082F03LogY ^ 2) * q11EdgeS003G030082F03LogH1)) = q11EdgeS003G030082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082F03LogY ^ 2) 0 5 q11EdgeS003G030082F03LogH1 q11EdgeS003G030082F03LogH0 q11EdgeS003G030082F03LogH1_exact hBridge32
theorem q11EdgeS003G030082F03LogP0_exact : (q11EdgeS003G030082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G030082F03LogP0 := by
  have hBridge1 : q11EdgeS003G030082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G030082F03LogP1_exact : (q11EdgeS003G030082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G030082F03LogP1 := by
  have hBridge1 : q11EdgeS003G030082F03LogP1 = N3.frac (1208142560555746207249) (1286568371579095990674961) := rfl
  have hBridge2 : q11EdgeS003G030082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082F03LogY = N3.frac (34758345193) (1134269972969) := rfl
  have hInt4 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34758345193 : Int) * (34758345193 : Int) * (1286568371579095990674961 : Int) = (1208142560555746207249 : Int) * 1134269972969 * 1134269972969 := rfl
  have hBridge8 : (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogY) = N3.frac (1208142560555746207249) (1286568371579095990674961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F03LogY ^ 2) = (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogY) := pow_two q11EdgeS003G030082F03LogY
  have hBridge10 : (q11EdgeS003G030082F03LogY ^ 2) = N3.frac (1208142560555746207249) (1286568371579095990674961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1208142560555746207249 : Int) * (1286568371579095990674961 : Int) = (1208142560555746207249 : Int) * 1 * 1286568371579095990674961 := rfl
  have hBridge15 : (q11EdgeS003G030082F03LogP0 * (q11EdgeS003G030082F03LogY ^ 2)) = N3.frac (1208142560555746207249) (1286568371579095990674961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1208142560555746207249 : Int) * 1286568371579095990674961 = (1208142560555746207249 : Int) * 1286568371579095990674961 := rfl
  have hBridge19 : (q11EdgeS003G030082F03LogP0 * (q11EdgeS003G030082F03LogY ^ 2)) = q11EdgeS003G030082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F03LogY ^ 2) 0 q11EdgeS003G030082F03LogP0 q11EdgeS003G030082F03LogP1 q11EdgeS003G030082F03LogP0_exact hBridge19
theorem q11EdgeS003G030082F03LogP2_exact : (q11EdgeS003G030082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G030082F03LogP2 := by
  have hBridge1 : q11EdgeS003G030082F03LogP2 = N3.frac (1459608446626194891381048681751648460148001) (1655258174747686812085983694932876517468352351521) := rfl
  have hBridge2 : q11EdgeS003G030082F03LogP1 = N3.frac (1208142560555746207249) (1286568371579095990674961) := rfl
  have hBridge3 : q11EdgeS003G030082F03LogY = N3.frac (34758345193) (1134269972969) := rfl
  have hInt4 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34758345193 : Int) * (34758345193 : Int) * (1286568371579095990674961 : Int) = (1208142560555746207249 : Int) * 1134269972969 * 1134269972969 := rfl
  have hBridge8 : (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogY) = N3.frac (1208142560555746207249) (1286568371579095990674961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F03LogY ^ 2) = (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogY) := pow_two q11EdgeS003G030082F03LogY
  have hBridge10 : (q11EdgeS003G030082F03LogY ^ 2) = N3.frac (1208142560555746207249) (1286568371579095990674961) := hBridge9.trans hBridge8
  have hInt11 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1655258174747686812085983694932876517468352351521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1208142560555746207249 : Int) * (1208142560555746207249 : Int) * (1655258174747686812085983694932876517468352351521 : Int) = (1459608446626194891381048681751648460148001 : Int) * 1286568371579095990674961 * 1286568371579095990674961 := rfl
  have hBridge15 : (q11EdgeS003G030082F03LogP1 * (q11EdgeS003G030082F03LogY ^ 2)) = N3.frac (1459608446626194891381048681751648460148001) (1655258174747686812085983694932876517468352351521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1655258174747686812085983694932876517468352351521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1655258174747686812085983694932876517468352351521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1459608446626194891381048681751648460148001 : Int) * 1655258174747686812085983694932876517468352351521 = (1459608446626194891381048681751648460148001 : Int) * 1655258174747686812085983694932876517468352351521 := rfl
  have hBridge19 : (q11EdgeS003G030082F03LogP1 * (q11EdgeS003G030082F03LogY ^ 2)) = q11EdgeS003G030082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F03LogY ^ 2) 1 q11EdgeS003G030082F03LogP1 q11EdgeS003G030082F03LogP2 q11EdgeS003G030082F03LogP1_exact hBridge19
theorem q11EdgeS003G030082F03LogP3_exact : (q11EdgeS003G030082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G030082F03LogP3 := by
  have hBridge1 : q11EdgeS003G030082F03LogP3 = N3.frac (1763415086115766317413134350793779179382973776503362680959059249) (2129602814428118130371986561863102026736790880097069408070838072324965681) := rfl
  have hBridge2 : q11EdgeS003G030082F03LogP2 = N3.frac (1459608446626194891381048681751648460148001) (1655258174747686812085983694932876517468352351521) := rfl
  have hBridge3 : q11EdgeS003G030082F03LogY = N3.frac (34758345193) (1134269972969) := rfl
  have hInt4 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34758345193 : Int) * (34758345193 : Int) * (1286568371579095990674961 : Int) = (1208142560555746207249 : Int) * 1134269972969 * 1134269972969 := rfl
  have hBridge8 : (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogY) = N3.frac (1208142560555746207249) (1286568371579095990674961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F03LogY ^ 2) = (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogY) := pow_two q11EdgeS003G030082F03LogY
  have hBridge10 : (q11EdgeS003G030082F03LogY ^ 2) = N3.frac (1208142560555746207249) (1286568371579095990674961) := hBridge9.trans hBridge8
  have hInt11 : (1655258174747686812085983694932876517468352351521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2129602814428118130371986561863102026736790880097069408070838072324965681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1459608446626194891381048681751648460148001 : Int) * (1208142560555746207249 : Int) * (2129602814428118130371986561863102026736790880097069408070838072324965681 : Int) = (1763415086115766317413134350793779179382973776503362680959059249 : Int) * 1655258174747686812085983694932876517468352351521 * 1286568371579095990674961 := rfl
  have hBridge15 : (q11EdgeS003G030082F03LogP2 * (q11EdgeS003G030082F03LogY ^ 2)) = N3.frac (1763415086115766317413134350793779179382973776503362680959059249) (2129602814428118130371986561863102026736790880097069408070838072324965681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2129602814428118130371986561863102026736790880097069408070838072324965681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2129602814428118130371986561863102026736790880097069408070838072324965681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1763415086115766317413134350793779179382973776503362680959059249 : Int) * 2129602814428118130371986561863102026736790880097069408070838072324965681 = (1763415086115766317413134350793779179382973776503362680959059249 : Int) * 2129602814428118130371986561863102026736790880097069408070838072324965681 := rfl
  have hBridge19 : (q11EdgeS003G030082F03LogP2 * (q11EdgeS003G030082F03LogY ^ 2)) = q11EdgeS003G030082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F03LogY ^ 2) 2 q11EdgeS003G030082F03LogP2 q11EdgeS003G030082F03LogP3 q11EdgeS003G030082F03LogP2_exact hBridge19
theorem q11EdgeS003G030082F03LogP4_exact : (q11EdgeS003G030082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G030082F03LogP4 := by
  have hBridge1 : q11EdgeS003G030082F03LogP4 = N3.frac (2130456817462533620995782562435467690325365830242951730320911099316223047478824296001) (2739879625069043691153688572704033567248367222799972501416707205502605307198694189889250351013441) := rfl
  have hBridge2 : q11EdgeS003G030082F03LogP3 = N3.frac (1763415086115766317413134350793779179382973776503362680959059249) (2129602814428118130371986561863102026736790880097069408070838072324965681) := rfl
  have hBridge3 : q11EdgeS003G030082F03LogY = N3.frac (34758345193) (1134269972969) := rfl
  have hInt4 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34758345193 : Int) * (34758345193 : Int) * (1286568371579095990674961 : Int) = (1208142560555746207249 : Int) * 1134269972969 * 1134269972969 := rfl
  have hBridge8 : (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogY) = N3.frac (1208142560555746207249) (1286568371579095990674961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F03LogY ^ 2) = (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogY) := pow_two q11EdgeS003G030082F03LogY
  have hBridge10 : (q11EdgeS003G030082F03LogY ^ 2) = N3.frac (1208142560555746207249) (1286568371579095990674961) := hBridge9.trans hBridge8
  have hInt11 : (2129602814428118130371986561863102026736790880097069408070838072324965681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2739879625069043691153688572704033567248367222799972501416707205502605307198694189889250351013441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1763415086115766317413134350793779179382973776503362680959059249 : Int) * (1208142560555746207249 : Int) * (2739879625069043691153688572704033567248367222799972501416707205502605307198694189889250351013441 : Int) = (2130456817462533620995782562435467690325365830242951730320911099316223047478824296001 : Int) * 2129602814428118130371986561863102026736790880097069408070838072324965681 * 1286568371579095990674961 := rfl
  have hBridge15 : (q11EdgeS003G030082F03LogP3 * (q11EdgeS003G030082F03LogY ^ 2)) = N3.frac (2130456817462533620995782562435467690325365830242951730320911099316223047478824296001) (2739879625069043691153688572704033567248367222799972501416707205502605307198694189889250351013441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2739879625069043691153688572704033567248367222799972501416707205502605307198694189889250351013441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2739879625069043691153688572704033567248367222799972501416707205502605307198694189889250351013441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2130456817462533620995782562435467690325365830242951730320911099316223047478824296001 : Int) * 2739879625069043691153688572704033567248367222799972501416707205502605307198694189889250351013441 = (2130456817462533620995782562435467690325365830242951730320911099316223047478824296001 : Int) * 2739879625069043691153688572704033567248367222799972501416707205502605307198694189889250351013441 := rfl
  have hBridge19 : (q11EdgeS003G030082F03LogP3 * (q11EdgeS003G030082F03LogY ^ 2)) = q11EdgeS003G030082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F03LogY ^ 2) 3 q11EdgeS003G030082F03LogP3 q11EdgeS003G030082F03LogP4 q11EdgeS003G030082F03LogP3_exact hBridge19
theorem q11EdgeS003G030082F03LogP5_exact : (q11EdgeS003G030082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G030082F03LogP5 := by
  have hBridge1 : q11EdgeS003G030082F03LogP5 = N3.frac (2573895554602631368968492666210698363885176416302049236362277561400744179191166446692922956704228267911249) (3525042467547823610064926783923269856730564858587366673346914018316425847577965337297703413867842237954425425371973150801) := rfl
  have hBridge2 : q11EdgeS003G030082F03LogP4 = N3.frac (2130456817462533620995782562435467690325365830242951730320911099316223047478824296001) (2739879625069043691153688572704033567248367222799972501416707205502605307198694189889250351013441) := rfl
  have hBridge3 : q11EdgeS003G030082F03LogY = N3.frac (34758345193) (1134269972969) := rfl
  have hInt4 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34758345193 : Int) * (34758345193 : Int) * (1286568371579095990674961 : Int) = (1208142560555746207249 : Int) * 1134269972969 * 1134269972969 := rfl
  have hBridge8 : (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogY) = N3.frac (1208142560555746207249) (1286568371579095990674961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F03LogY ^ 2) = (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogY) := pow_two q11EdgeS003G030082F03LogY
  have hBridge10 : (q11EdgeS003G030082F03LogY ^ 2) = N3.frac (1208142560555746207249) (1286568371579095990674961) := hBridge9.trans hBridge8
  have hInt11 : (2739879625069043691153688572704033567248367222799972501416707205502605307198694189889250351013441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3525042467547823610064926783923269856730564858587366673346914018316425847577965337297703413867842237954425425371973150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2130456817462533620995782562435467690325365830242951730320911099316223047478824296001 : Int) * (1208142560555746207249 : Int) * (3525042467547823610064926783923269856730564858587366673346914018316425847577965337297703413867842237954425425371973150801 : Int) = (2573895554602631368968492666210698363885176416302049236362277561400744179191166446692922956704228267911249 : Int) * 2739879625069043691153688572704033567248367222799972501416707205502605307198694189889250351013441 * 1286568371579095990674961 := rfl
  have hBridge15 : (q11EdgeS003G030082F03LogP4 * (q11EdgeS003G030082F03LogY ^ 2)) = N3.frac (2573895554602631368968492666210698363885176416302049236362277561400744179191166446692922956704228267911249) (3525042467547823610064926783923269856730564858587366673346914018316425847577965337297703413867842237954425425371973150801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3525042467547823610064926783923269856730564858587366673346914018316425847577965337297703413867842237954425425371973150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3525042467547823610064926783923269856730564858587366673346914018316425847577965337297703413867842237954425425371973150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2573895554602631368968492666210698363885176416302049236362277561400744179191166446692922956704228267911249 : Int) * 3525042467547823610064926783923269856730564858587366673346914018316425847577965337297703413867842237954425425371973150801 = (2573895554602631368968492666210698363885176416302049236362277561400744179191166446692922956704228267911249 : Int) * 3525042467547823610064926783923269856730564858587366673346914018316425847577965337297703413867842237954425425371973150801 := rfl
  have hBridge19 : (q11EdgeS003G030082F03LogP4 * (q11EdgeS003G030082F03LogY ^ 2)) = q11EdgeS003G030082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F03LogY ^ 2) 4 q11EdgeS003G030082F03LogP4 q11EdgeS003G030082F03LogP5 q11EdgeS003G030082F03LogP4_exact hBridge19
theorem q11EdgeS003G030082F03LogP6_exact : (q11EdgeS003G030082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G030082F03LogP6 := by
  have hBridge1 : q11EdgeS003G030082F03LogP6 = N3.frac (3109632765940675537167373057716531133359115934079539967157892857556044751036994857645295856069275574576800116630649283092444001) (4535208147220161746512488031380899600453841304746772467919208179134253549351412351683195868916257142577992515641487797040690764722016757827793761) := rfl
  have hBridge2 : q11EdgeS003G030082F03LogP5 = N3.frac (2573895554602631368968492666210698363885176416302049236362277561400744179191166446692922956704228267911249) (3525042467547823610064926783923269856730564858587366673346914018316425847577965337297703413867842237954425425371973150801) := rfl
  have hBridge3 : q11EdgeS003G030082F03LogY = N3.frac (34758345193) (1134269972969) := rfl
  have hInt4 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34758345193 : Int) * (34758345193 : Int) * (1286568371579095990674961 : Int) = (1208142560555746207249 : Int) * 1134269972969 * 1134269972969 := rfl
  have hBridge8 : (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogY) = N3.frac (1208142560555746207249) (1286568371579095990674961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F03LogY ^ 2) = (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogY) := pow_two q11EdgeS003G030082F03LogY
  have hBridge10 : (q11EdgeS003G030082F03LogY ^ 2) = N3.frac (1208142560555746207249) (1286568371579095990674961) := hBridge9.trans hBridge8
  have hInt11 : (3525042467547823610064926783923269856730564858587366673346914018316425847577965337297703413867842237954425425371973150801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4535208147220161746512488031380899600453841304746772467919208179134253549351412351683195868916257142577992515641487797040690764722016757827793761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2573895554602631368968492666210698363885176416302049236362277561400744179191166446692922956704228267911249 : Int) * (1208142560555746207249 : Int) * (4535208147220161746512488031380899600453841304746772467919208179134253549351412351683195868916257142577992515641487797040690764722016757827793761 : Int) = (3109632765940675537167373057716531133359115934079539967157892857556044751036994857645295856069275574576800116630649283092444001 : Int) * 3525042467547823610064926783923269856730564858587366673346914018316425847577965337297703413867842237954425425371973150801 * 1286568371579095990674961 := rfl
  have hBridge15 : (q11EdgeS003G030082F03LogP5 * (q11EdgeS003G030082F03LogY ^ 2)) = N3.frac (3109632765940675537167373057716531133359115934079539967157892857556044751036994857645295856069275574576800116630649283092444001) (4535208147220161746512488031380899600453841304746772467919208179134253549351412351683195868916257142577992515641487797040690764722016757827793761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4535208147220161746512488031380899600453841304746772467919208179134253549351412351683195868916257142577992515641487797040690764722016757827793761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4535208147220161746512488031380899600453841304746772467919208179134253549351412351683195868916257142577992515641487797040690764722016757827793761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3109632765940675537167373057716531133359115934079539967157892857556044751036994857645295856069275574576800116630649283092444001 : Int) * 4535208147220161746512488031380899600453841304746772467919208179134253549351412351683195868916257142577992515641487797040690764722016757827793761 = (3109632765940675537167373057716531133359115934079539967157892857556044751036994857645295856069275574576800116630649283092444001 : Int) * 4535208147220161746512488031380899600453841304746772467919208179134253549351412351683195868916257142577992515641487797040690764722016757827793761 := rfl
  have hBridge19 : (q11EdgeS003G030082F03LogP5 * (q11EdgeS003G030082F03LogY ^ 2)) = q11EdgeS003G030082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F03LogY ^ 2) 5 q11EdgeS003G030082F03LogP5 q11EdgeS003G030082F03LogP6 q11EdgeS003G030082F03LogP5_exact hBridge19
def q11EdgeS003G030082F03LogPositive : QI := ⟨((1939012231689 : Rat) / 549755813888), ((969506115845 : Rat) / 274877906944)⟩
theorem q11EdgeS003G030082F03LogPositive_exact : logPos q11EdgeS003G030082F03LogArgument q11EdgeS003G030082F03LogK = q11EdgeS003G030082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G030082F03LogArgument q11EdgeS003G030082F03LogK q11EdgeS003G030082F03LogDown q11EdgeS003G030082F03LogUp q11EdgeS003G030082F03LogY q11EdgeS003G030082F03LogH0 q11EdgeS003G030082F03LogP6 q11EdgeS003G030082F03LogPositive
    q11EdgeS003G030082F03LogDown_exact q11EdgeS003G030082F03LogUp_exact q11EdgeS003G030082F03LogY_exact q11EdgeS003G030082F03LogH0_exact q11EdgeS003G030082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F03LogDown = N3.frac (584514159081) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G030082F03LogUp = N3.frac (1169028318163) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G030082F03LogY = N3.frac (34758345193) (1134269972969) := rfl
  have hBridge7 : q11EdgeS003G030082F03LogH0 = N3.frac (158676591511694166107974430520586098668797640474999419966918629977935184829842073039049526613625045499899386011159897361884) (158626911039652062452921705276547143552875418636431500300611130824239163141008440178396653624052900707949144141738791786045) := rfl
  have hBridge8 : q11EdgeS003G030082F03LogP6 = N3.frac (3109632765940675537167373057716531133359115934079539967157892857556044751036994857645295856069275574576800116630649283092444001) (4535208147220161746512488031380899600453841304746772467919208179134253549351412351683195868916257142577992515641487797040690764722016757827793761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (584514159081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584514159080 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G030082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1134269972969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134269972968 rfl
  have hInt15 : (0 : Int) * 1134269972969 ≤ (34758345193 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34758345193 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G030082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (158626911039652062452921705276547143552875418636431500300611130824239163141008440178396653624052900707949144141738791786045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (179925742097102112565640602479102513187374163718969716684594302734190278265942824576550825843914539574231516689076744063815981381417605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34758345193 : Int) * (158676591511694166107974430520586098668797640474999419966918629977935184829842073039049526613625045499899386011159897361884 : Int) * (179925742097102112565640602479102513187374163718969716684594302734190278265942824576550825843914539574231516689076744063815981381417605 : Int) = (5515335741812119521825256566052126310207226165893938325684934381315709127695907742366002014659619668555834105744651062822814112823612 : Int) * 1134269972969 * 158626911039652062452921705276547143552875418636431500300611130824239163141008440178396653624052900707949144141738791786045 := rfl
  have hBridge21 : (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogH0) = N3.frac (5515335741812119521825256566052126310207226165893938325684934381315709127695907742366002014659619668555834105744651062822814112823612) (179925742097102112565640602479102513187374163718969716684594302734190278265942824576550825843914539574231516689076744063815981381417605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (179925742097102112565640602479102513187374163718969716684594302734190278265942824576550825843914539574231516689076744063815981381417605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (179925742097102112565640602479102513187374163718969716684594302734190278265942824576550825843914539574231516689076744063815981381417605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (5515335741812119521825256566052126310207226165893938325684934381315709127695907742366002014659619668555834105744651062822814112823612 : Int) * (179925742097102112565640602479102513187374163718969716684594302734190278265942824576550825843914539574231516689076744063815981381417605 : Int) = (11030671483624239043650513132104252620414452331787876651369868762631418255391815484732004029319239337111668211489302125645628225647224 : Int) * 1 * 179925742097102112565640602479102513187374163718969716684594302734190278265942824576550825843914539574231516689076744063815981381417605 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogH0)) = N3.frac (11030671483624239043650513132104252620414452331787876651369868762631418255391815484732004029319239337111668211489302125645628225647224) (179925742097102112565640602479102513187374163718969716684594302734190278265942824576550825843914539574231516689076744063815981381417605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4535208147220161746512488031380899600453841304746772467919208179134253549351412351683195868916257142577992515641487797040690764722016757827793761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5144150422556201436708527629375349013549681476867337298576713681022493483244818795625671299887175456436592749690954673244287671894329886700496648446376846409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34758345193 : Int) * (3109632765940675537167373057716531133359115934079539967157892857556044751036994857645295856069275574576800116630649283092444001 : Int) * (5144150422556201436708527629375349013549681476867337298576713681022493483244818795625671299887175456436592749690954673244287671894329886700496648446376846409 : Int) = (108085689102029373680474254157119101475827669270043282897113923077442181800299611975401088517868324542583833343210767865445147116780037193 : Int) * 1134269972969 * 4535208147220161746512488031380899600453841304746772467919208179134253549351412351683195868916257142577992515641487797040690764722016757827793761 := rfl
  have hBridge31 : (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogP6) = N3.frac (108085689102029373680474254157119101475827669270043282897113923077442181800299611975401088517868324542583833343210767865445147116780037193) (5144150422556201436708527629375349013549681476867337298576713681022493483244818795625671299887175456436592749690954673244287671894329886700496648446376846409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1134269972969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (34758345193 : Int) * (34758345193 : Int) * (1286568371579095990674961 : Int) = (1208142560555746207249 : Int) * 1134269972969 * 1134269972969 := rfl
  have hBridge36 : (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogY) = N3.frac (1208142560555746207249) (1286568371579095990674961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G030082F03LogY ^ 2) = (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogY) := pow_two q11EdgeS003G030082F03LogY
  have hBridge38 : (q11EdgeS003G030082F03LogY ^ 2) = N3.frac (1208142560555746207249) (1286568371579095990674961) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1286568371579095990674961 - (1208142560555746207249 : Int) * 1) * (1286568371579095990674961 : Int) = (1285360229018540244467712 : Int) * 1 * 1286568371579095990674961 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G030082F03LogY ^ 2)) = N3.frac (1285360229018540244467712) (1286568371579095990674961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5144150422556201436708527629375349013549681476867337298576713681022493483244818795625671299887175456436592749690954673244287671894329886700496648446376846409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1286568371579095990674961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5139319845961377308628230130707543113857094176638034134318089879372981238781615940455872840508715782254649025032263802526431701013974024287066327699138019328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1285360229018540244467712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (108085689102029373680474254157119101475827669270043282897113923077442181800299611975401088517868324542583833343210767865445147116780037193 : Int) * 1286568371579095990674961 * (5139319845961377308628230130707543113857094176638034134318089879372981238781615940455872840508715782254649025032263802526431701013974024287066327699138019328 : Int) = (108085689102029373680474254157119101475827669270043282897113923077442181800299611975401088517868324542583833343210767865445147116780037193 : Int) * 5144150422556201436708527629375349013549681476867337298576713681022493483244818795625671299887175456436592749690954673244287671894329886700496648446376846409 * (1285360229018540244467712 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogP6) / ((1 : Rat) - (q11EdgeS003G030082F03LogY ^ 2))) = N3.frac (108085689102029373680474254157119101475827669270043282897113923077442181800299611975401088517868324542583833343210767865445147116780037193) (5139319845961377308628230130707543113857094176638034134318089879372981238781615940455872840508715782254649025032263802526431701013974024287066327699138019328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5139319845961377308628230130707543113857094176638034134318089879372981238781615940455872840508715782254649025032263802526431701013974024287066327699138019328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2569659922980688654314115065353771556928547088319017067159044939686490619390807970227936420254357891127324512516131901263215850506987012143533163849569009664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (108085689102029373680474254157119101475827669270043282897113923077442181800299611975401088517868324542583833343210767865445147116780037193 : Int) * (2569659922980688654314115065353771556928547088319017067159044939686490619390807970227936420254357891127324512516131901263215850506987012143533163849569009664 : Int) = (108085689102029373680474254157119101475827669270043282897113923077442181800299611975401088517868324542583833343210767865445147116780037193 : Int) * 1 * 5139319845961377308628230130707543113857094176638034134318089879372981238781615940455872840508715782254649025032263802526431701013974024287066327699138019328 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogP6) / ((1 : Rat) - (q11EdgeS003G030082F03LogY ^ 2)))) = N3.frac (108085689102029373680474254157119101475827669270043282897113923077442181800299611975401088517868324542583833343210767865445147116780037193) (2569659922980688654314115065353771556928547088319017067159044939686490619390807970227936420254357891127324512516131901263215850506987012143533163849569009664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G030082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G030082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G030082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G030082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1169028318163 : Int) * 549755813888 - (584514159081 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G030082F03LogUp - q11EdgeS003G030082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1169028318162 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (584514159081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1169028318162 : Int) = (1 : Int) * 1099511627776 * (584514159081 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G030082F03LogUp - q11EdgeS003G030082F03LogDown) / q11EdgeS003G030082F03LogDown) = N3.frac (1) (1169028318162) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (179925742097102112565640602479102513187374163718969716684594302734190278265942824576550825843914539574231516689076744063815981381417605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2569659922980688654314115065353771556928547088319017067159044939686490619390807970227936420254357891127324512516131901263215850506987012143533163849569009664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (38544898844710329814711725980306573353928206324785256007385674095297359290862119553419046303815368366909867687741978518948237757604805182152997457743535144960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((11030671483624239043650513132104252620414452331787876651369868762631418255391815484732004029319239337111668211489302125645628225647224 : Int) * 2569659922980688654314115065353771556928547088319017067159044939686490619390807970227936420254357891127324512516131901263215850506987012143533163849569009664 - (108085689102029373680474254157119101475827669270043282897113923077442181800299611975401088517868324542583833343210767865445147116780037193 : Int) * 179925742097102112565640602479102513187374163718969716684594302734190278265942824576550825843914539574231516689076744063815981381417605) * (38544898844710329814711725980306573353928206324785256007385674095297359290862119553419046303815368366909867687741978518948237757604805182152997457743535144960 : Int) = (2363064404069922163886510892233142170764228920836432918026839660082573769346269999073327135080576923996183500674861542527455715901513914431831236507727847353 : Int) * 179925742097102112565640602479102513187374163718969716684594302734190278265942824576550825843914539574231516689076744063815981381417605 * 2569659922980688654314115065353771556928547088319017067159044939686490619390807970227936420254357891127324512516131901263215850506987012143533163849569009664 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogP6) / ((1 : Rat) - (q11EdgeS003G030082F03LogY ^ 2))))) = N3.frac (2363064404069922163886510892233142170764228920836432918026839660082573769346269999073327135080576923996183500674861542527455715901513914431831236507727847353) (38544898844710329814711725980306573353928206324785256007385674095297359290862119553419046303815368366909867687741978518948237757604805182152997457743535144960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G030082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (38544898844710329814711725980306573353928206324785256007385674095297359290862119553419046303815368366909867687741978518948237757604805182152997457743535144960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (735185601133543583196863669973498789862217070098595733783448678880641160790674582546597410274798743570515969996299333933796649124237159388599347262259200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2363064404069922163886510892233142170764228920836432918026839660082573769346269999073327135080576923996183500674861542527455715901513914431831236507727847353 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 38544898844710329814711725980306573353928206324785256007385674095297359290862119553419046303815368366909867687741978518948237757604805182152997457743535144960) * (735185601133543583196863669973498789862217070098595733783448678880641160790674582546597410274798743570515969996299333933796649124237159388599347262259200000000000000000000 : Int) = (2593031009673427846027655507704138085612507418235272200931406371565443031913903553946947666627772803481575339309275162992310639446815055650139584179907925237725580422977557 : Int) * 38544898844710329814711725980306573353928206324785256007385674095297359290862119553419046303815368366909867687741978518948237757604805182152997457743535144960 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogP6) / ((1 : Rat) - (q11EdgeS003G030082F03LogY ^ 2))))) + ((q11EdgeS003G030082F03LogK : Rat) * L2.lo)) = N3.frac (2593031009673427846027655507704138085612507418235272200931406371565443031913903553946947666627772803481575339309275162992310639446815055650139584179907925237725580422977557) (735185601133543583196863669973498789862217070098595733783448678880641160790674582546597410274798743570515969996299333933796649124237159388599347262259200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (179925742097102112565640602479102513187374163718969716684594302734190278265942824576550825843914539574231516689076744063815981381417605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2569659922980688654314115065353771556928547088319017067159044939686490619390807970227936420254357891127324512516131901263215850506987012143533163849569009664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (38544898844710329814711725980306573353928206324785256007385674095297359290862119553419046303815368366909867687741978518948237757604805182152997457743535144960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((11030671483624239043650513132104252620414452331787876651369868762631418255391815484732004029319239337111668211489302125645628225647224 : Int) * 2569659922980688654314115065353771556928547088319017067159044939686490619390807970227936420254357891127324512516131901263215850506987012143533163849569009664 + (108085689102029373680474254157119101475827669270043282897113923077442181800299611975401088517868324542583833343210767865445147116780037193 : Int) * 179925742097102112565640602479102513187374163718969716684594302734190278265942824576550825843914539574231516689076744063815981381417605) * (38544898844710329814711725980306573353928206324785256007385674095297359290862119553419046303815368366909867687741978518948237757604805182152997457743535144960 : Int) = (2363064404069922167129081565294023381178456545550005962301669738183872256259687691396592589089565283258216156210911278804970716197836950395185650011128963143 : Int) * 179925742097102112565640602479102513187374163718969716684594302734190278265942824576550825843914539574231516689076744063815981381417605 * 2569659922980688654314115065353771556928547088319017067159044939686490619390807970227936420254357891127324512516131901263215850506987012143533163849569009664 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogP6) / ((1 : Rat) - (q11EdgeS003G030082F03LogY ^ 2))))) = N3.frac (2363064404069922167129081565294023381178456545550005962301669738183872256259687691396592589089565283258216156210911278804970716197836950395185650011128963143) (38544898844710329814711725980306573353928206324785256007385674095297359290862119553419046303815368366909867687741978518948237757604805182152997457743535144960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (38544898844710329814711725980306573353928206324785256007385674095297359290862119553419046303815368366909867687741978518948237757604805182152997457743535144960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1169028318162 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (38544898844710329814711725980306573353928206324785256007385674095297359290862119553419046303815368366909867687741978518948237757604805182152997457743535144960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2363064404069922167129081565294023381178456545550005962301669738183872256259687691396592589089565283258216156210911278804970716197836950395185650011128963143 : Int) * 1169028318162 + (1 : Int) * 38544898844710329814711725980306573353928206324785256007385674095297359290862119553419046303815368366909867687741978518948237757604805182152997457743535144960) * (38544898844710329814711725980306573353928206324785256007385674095297359290862119553419046303815368366909867687741978518948237757604805182152997457743535144960 : Int) = (2363064404102893908057746483900612694925122436433043007775304924017460227556595238114176120701817052665422750262760756288152063021869026213653213343124529223 : Int) * 38544898844710329814711725980306573353928206324785256007385674095297359290862119553419046303815368366909867687741978518948237757604805182152997457743535144960 * 1169028318162 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogP6) / ((1 : Rat) - (q11EdgeS003G030082F03LogY ^ 2))))) + ((q11EdgeS003G030082F03LogUp - q11EdgeS003G030082F03LogDown) / q11EdgeS003G030082F03LogDown)) = N3.frac (2363064404102893908057746483900612694925122436433043007775304924017460227556595238114176120701817052665422750262760756288152063021869026213653213343124529223) (38544898844710329814711725980306573353928206324785256007385674095297359290862119553419046303815368366909867687741978518948237757604805182152997457743535144960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G030082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (38544898844710329814711725980306573353928206324785256007385674095297359290862119553419046303815368366909867687741978518948237757604805182152997457743535144960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (735185601133543583196863669973498789862217070098595733783448678880641160790674582546597410274798743570515969996299333933796649124237159388599347262259200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2363064404102893908057746483900612694925122436433043007775304924017460227556595238114176120701817052665422750262760756288152063021869026213653213343124529223 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 38544898844710329814711725980306573353928206324785256007385674095297359290862119553419046303815368366909867687741978518948237757604805182152997457743535144960) * (735185601133543583196863669973498789862217070098595733783448678880641160790674582546597410274798743570515969996299333933796649124237159388599347262259200000000000000000000 : Int) = (2593031009674056732142995932926363697742375966542655603880131238347799537083719639943906128047365674698088677037908586904268297939076274758274105008601710099877012217882603 : Int) * 38544898844710329814711725980306573353928206324785256007385674095297359290862119553419046303815368366909867687741978518948237757604805182152997457743535144960 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogP6) / ((1 : Rat) - (q11EdgeS003G030082F03LogY ^ 2))))) + ((q11EdgeS003G030082F03LogUp - q11EdgeS003G030082F03LogDown) / q11EdgeS003G030082F03LogDown)) + ((q11EdgeS003G030082F03LogK : Rat) * L2.hi)) = N3.frac (2593031009674056732142995932926363697742375966542655603880131238347799537083719639943906128047365674698088677037908586904268297939076274758274105008601710099877012217882603) (735185601133543583196863669973498789862217070098595733783448678880641160790674582546597410274798743570515969996299333933796649124237159388599347262259200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (735185601133543583196863669973498789862217070098595733783448678880641160790674582546597410274798743570515969996299333933796649124237159388599347262259200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3878024463378 : Int) * 735185601133543583196863669973498789862217070098595733783448678880641160790674582546597410274798743570515969996299333933796649124237159388599347262259200000000000000000000 ≤ (2593031009673427846027655507704138085612507418235272200931406371565443031913903553946947666627772803481575339309275162992310639446815055650139584179907925237725580422977557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 532750416960471307147239086327737582281232927614054346556670042418001119587271819856566793531039101242780831892610151416694325128961925498533399990987094862452289785823232 rfl
  have hInt114 : (2593031009673427846027655507704138085612507418235272200931406371565443031913903553946947666627772803481575339309275162992310639446815055650139584179907925237725580422977557 : Int) * 1099511627776 < ((3878024463378 : Int)+1) * 735185601133543583196863669973498789862217070098595733783448678880641160790674582546597410274798743570515969996299333933796649124237159388599347262259200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202435184173072276049624583645761207580984142484541387226778636462640041203402762690030616743759642327735138103689182517102323995275233890065947271272105137547710214176767 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogP6) / ((1 : Rat) - (q11EdgeS003G030082F03LogY ^ 2))))) + ((q11EdgeS003G030082F03LogK : Rat) * L2.lo))) = N3.frac (3878024463378) 1099511627776 := root129_rdn_cert (3878024463378 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (735185601133543583196863669973498789862217070098595733783448678880641160790674582546597410274798743570515969996299333933796649124237159388599347262259200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3878024463380 : Int)-1) * 735185601133543583196863669973498789862217070098595733783448678880641160790674582546597410274798743570515969996299333933796649124237159388599347262259200000000000000000000 < (2593031009674056732142995932926363697742375966542655603880131238347799537083719639943906128047365674698088677037908586904268297939076274758274105008601710099877012217882603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 489032412190603944415664742784016650776230832994055152210773879944403975861594937823022953730357654896835351333117617098540596587906725244813894367196441087540800601980927 rfl
  have hInt118 : (2593031009674056732142995932926363697742375966542655603880131238347799537083719639943906128047365674698088677037908586904268297939076274758274105008601710099877012217882603 : Int) * 1099511627776 ≤ (3878024463380 : Int) * 735185601133543583196863669973498789862217070098595733783448678880641160790674582546597410274798743570515969996299333933796649124237159388599347262259200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 246153188942939638781198927189482139085986237104540581572674798936237184929079644723574456544441088673680618663181716835256052536330434143785452895062758912459199398019072 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogP6) / ((1 : Rat) - (q11EdgeS003G030082F03LogY ^ 2))))) + ((q11EdgeS003G030082F03LogUp - q11EdgeS003G030082F03LogDown) / q11EdgeS003G030082F03LogDown)) + ((q11EdgeS003G030082F03LogK : Rat) * L2.hi))) = N3.frac (3878024463380) 1099511627776 := root129_rup_cert (3878024463380 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G030082F03LogPositive.lo = N3.frac (1939012231689) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G030082F03LogPositive.hi = N3.frac (969506115845) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3878024463378 : Int) * 549755813888 = (1939012231689 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogP6) / ((1 : Rat) - (q11EdgeS003G030082F03LogY ^ 2))))) + ((q11EdgeS003G030082F03LogK : Rat) * L2.lo))) = q11EdgeS003G030082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3878024463380 : Int) * 274877906944 = (969506115845 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082F03LogY * q11EdgeS003G030082F03LogP6) / ((1 : Rat) - (q11EdgeS003G030082F03LogY ^ 2))))) + ((q11EdgeS003G030082F03LogUp - q11EdgeS003G030082F03LogDown) / q11EdgeS003G030082F03LogDown)) + ((q11EdgeS003G030082F03LogK : Rat) * L2.hi))) = q11EdgeS003G030082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G030082F03LogValue : QI := ⟨((1939012231689 : Rat) / 549755813888), ((969506115845 : Rat) / 274877906944)⟩
theorem q11EdgeS003G030082F03LogValue_exact : logI q11EdgeS003G030082F03LogArgument = q11EdgeS003G030082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G030082F03LogArgument q11EdgeS003G030082F03LogK q11EdgeS003G030082F03LogPositive q11EdgeS003G030082F03LogValue q11EdgeS003G030082F03LogK_exact q11EdgeS003G030082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F03LogArgument = N3.frac (3399973932344700200922685243207070361) (99931039272867182911115034025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99931039272867182911115034025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99931039272867182911115034024999999 rfl
  have hInt7 : (0 : Int) * 99931039272867182911115034025000000 < (3399973932344700200922685243207070361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3399973932344700200922685243207070360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G030082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082F03LogPositive.lo = N3.frac (1939012231689) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G030082F03LogPositive.hi = N3.frac (969506115845) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G030082F03LogValue.lo = N3.frac (1939012231689) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G030082F03LogValue.hi = N3.frac (969506115845) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1939012231689 : Int) * 549755813888 = (1939012231689 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G030082F03LogPositive.lo = q11EdgeS003G030082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (969506115845 : Int) * 274877906944 = (969506115845 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G030082F03LogPositive.hi = q11EdgeS003G030082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G030082F03AtanMagnitude : Rat := ((613048953181078327 : Rat) / 44111930078125000)
def q11EdgeS003G030082F03AtanReduced : Rat := ((44111930078125000 : Rat) / 613048953181078327)
def q11EdgeS003G030082F03AtanRatio : Rat := ((44111930078125000 : Rat) / 613048953181078327)
def q11EdgeS003G030082F03AtanDown : Rat := ((79115345997 : Rat) / 1099511627776)
def q11EdgeS003G030082F03AtanUp : Rat := ((39557672999 : Rat) / 549755813888)
def q11EdgeS003G030082F03AtanIndex : Nat := 0
theorem q11EdgeS003G030082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G030082F03AtanArgument = q11EdgeS003G030082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G030082F03AtanArgument = N3.frac (613048953181078327) (44111930078125000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (44111930078125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44111930078124999 rfl
  have hInt5 : (0 : Int) * 44111930078125000 ≤ (613048953181078327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 613048953181078327 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G030082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G030082F03AtanMagnitude = N3.frac (613048953181078327) (44111930078125000) := rfl
  have hInt8 : (44111930078125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44111930078125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (613048953181078327 : Int) * 44111930078125000 = (613048953181078327 : Int) * 44111930078125000 := rfl
  have hBridge11 : q11EdgeS003G030082F03AtanArgument = q11EdgeS003G030082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G030082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G030082F03AtanMagnitude = q11EdgeS003G030082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G030082F03AtanMagnitude = N3.frac (613048953181078327) (44111930078125000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (44111930078125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44111930078124999 rfl
  have hInt5 : (1 : Int) * 44111930078125000 < (613048953181078327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 568937023102953326 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G030082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (44111930078125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (613048953181078327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (613048953181078327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 44111930078125000 * (613048953181078327 : Int) = (44111930078125000 : Int) * 1 * (613048953181078327 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G030082F03AtanMagnitude) = N3.frac (44111930078125000) (613048953181078327) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G030082F03AtanReduced = N3.frac (44111930078125000) (613048953181078327) := rfl
  have hInt14 : (613048953181078327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (613048953181078327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (44111930078125000 : Int) * 613048953181078327 = (44111930078125000 : Int) * 613048953181078327 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G030082F03AtanMagnitude) = q11EdgeS003G030082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G030082F03AtanIndex_exact : atIdx q11EdgeS003G030082F03AtanReduced = q11EdgeS003G030082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G030082F03AtanReduced = N3.frac (44111930078125000) (613048953181078327) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (613048953181078327 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 613048953181078326 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (44111930078125000 : Int) * 8 < (1 : Int) * 613048953181078327 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260153512556078326 rfl
  have hBridge13 : q11EdgeS003G030082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G030082F03AtanIndex]
theorem q11EdgeS003G030082F03AtanRatio_exact : (q11EdgeS003G030082F03AtanReduced - (q11EdgeS003G030082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G030082F03AtanReduced * ((q11EdgeS003G030082F03AtanIndex : Rat) / 4)) = q11EdgeS003G030082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G030082F03AtanReduced = N3.frac (44111930078125000) (613048953181078327) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G030082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G030082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G030082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G030082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (613048953181078327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (613048953181078327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((44111930078125000 : Int) * 1 - (0 : Int) * 613048953181078327) * (613048953181078327 : Int) = (44111930078125000 : Int) * 613048953181078327 * 1 := rfl
  have hBridge16 : (q11EdgeS003G030082F03AtanReduced - ((q11EdgeS003G030082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (44111930078125000) (613048953181078327) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (613048953181078327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44111930078125000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 613048953181078327 * 1 := rfl
  have hBridge22 : (q11EdgeS003G030082F03AtanReduced * ((q11EdgeS003G030082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G030082F03AtanReduced * ((q11EdgeS003G030082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (613048953181078327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (613048953181078327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (44111930078125000 : Int) * 1 * (613048953181078327 : Int) = (44111930078125000 : Int) * 613048953181078327 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G030082F03AtanReduced - ((q11EdgeS003G030082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082F03AtanReduced * ((q11EdgeS003G030082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (44111930078125000) (613048953181078327) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G030082F03AtanRatio = N3.frac (44111930078125000) (613048953181078327) := rfl
  have hInt35 : (613048953181078327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (613048953181078327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (44111930078125000 : Int) * 613048953181078327 = (44111930078125000 : Int) * 613048953181078327 := rfl
  have hBridge38 : ((q11EdgeS003G030082F03AtanReduced - ((q11EdgeS003G030082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082F03AtanReduced * ((q11EdgeS003G030082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G030082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G030082F03AtanDown_exact : rdn q11EdgeS003G030082F03AtanRatio = q11EdgeS003G030082F03AtanDown := by
  have hBridge1 : q11EdgeS003G030082F03AtanRatio = N3.frac (44111930078125000) (613048953181078327) := rfl
  have hInt2 : 0 < (613048953181078327 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (79115345997 : Int) * 613048953181078327 ≤ (44111930078125000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 520647965837092981 rfl
  have hInt4 : (44111930078125000 : Int) * 1099511627776 < ((79115345997 : Int)+1) * 613048953181078327 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92400987343985345 rfl
  have hBridge5 : (rdn q11EdgeS003G030082F03AtanRatio) = N3.frac (79115345997) 1099511627776 := root129_rdn_cert (79115345997 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082F03AtanDown = N3.frac (79115345997) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79115345997 : Int) * 1099511627776 = (79115345997 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G030082F03AtanRatio) = q11EdgeS003G030082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G030082F03AtanUp_exact : rup q11EdgeS003G030082F03AtanRatio = q11EdgeS003G030082F03AtanUp := by
  have hBridge1 : q11EdgeS003G030082F03AtanRatio = N3.frac (44111930078125000) (613048953181078327) := rfl
  have hInt2 : 0 < (613048953181078327 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((79115345998 : Int)-1) * 613048953181078327 < (44111930078125000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 520647965837092980 rfl
  have hInt4 : (44111930078125000 : Int) * 1099511627776 ≤ (79115345998 : Int) * 613048953181078327 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92400987343985346 rfl
  have hBridge5 : (rup q11EdgeS003G030082F03AtanRatio) = N3.frac (79115345998) 1099511627776 := root129_rup_cert (79115345998 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082F03AtanUp = N3.frac (39557672999) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79115345998 : Int) * 549755813888 = (39557672999 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G030082F03AtanRatio) = q11EdgeS003G030082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G030082F03AtanH0 : Rat := ((992455741597695718415190264762819016207492442772632353720514788510469409704624436371840768644624006887022913370461209428997 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G030082F03AtanH1 : Rat := ((819809762795800759698396523832788024119362137281917606749512673695284904274746829868086637876950921 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G030082F03AtanH2 : Rat := ((135546107744744207047713012033833852637745023317834573356473448149506363957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G030082F03AtanH3 : Rat := ((16012052758340815340557580928807971777755951349751 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G030082F03AtanH4 : Rat := ((13241850874010895706451855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G030082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082F03AtanP1 : Rat := ((6259237972225023924009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G030082F03AtanP2 : Rat := ((39178059992943629363581786305872408206632081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G030082F03AtanP3 : Rat := ((245224800785942817762697501103437472947785053243318737364765532729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G030082F03AtanP4 : Rat := ((1534920384810690175698130444155800308285653086115907773258526211877900413738912898390561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G030082F03AtanP5 : Rat := ((9607431956949317787288595469416349737259950246163925500744815801879250701922061403494431893195999536866879049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G030082F03AtanP6 : Rat := ((60135202920505341212293997129949201886151990182479339990912977364904973656280999030611131451960811669040745856558780413071170187441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G030082F03AtanH6_exact : hsum (-q11EdgeS003G030082F03AtanDown ^ 2) 6 0 = q11EdgeS003G030082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G030082F03AtanDown = N3.frac (79115345997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79115345997 : Int) * (79115345997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6259237972225023924009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanDown) = N3.frac (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F03AtanDown ^ 2) = (q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanDown) := pow_two q11EdgeS003G030082F03AtanDown
  have hBridge8 : (q11EdgeS003G030082F03AtanDown ^ 2) = N3.frac (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F03AtanDown ^ 2)) = N3.frac (-6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G030082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G030082F03AtanH5_exact : hsum (-q11EdgeS003G030082F03AtanDown ^ 2) 5 1 = q11EdgeS003G030082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G030082F03AtanDown = N3.frac (79115345997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79115345997 : Int) * (79115345997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6259237972225023924009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanDown) = N3.frac (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F03AtanDown ^ 2) = (q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanDown) := pow_two q11EdgeS003G030082F03AtanDown
  have hBridge8 : (q11EdgeS003G030082F03AtanDown ^ 2) = N3.frac (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F03AtanDown ^ 2)) = N3.frac (-6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6259237972225023924009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082F03AtanDown ^ 2)) * q11EdgeS003G030082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082F03AtanDown ^ 2)) * q11EdgeS003G030082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082F03AtanDown ^ 2)) * q11EdgeS003G030082F03AtanH6)) = q11EdgeS003G030082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082F03AtanDown ^ 2) 5 0 q11EdgeS003G030082F03AtanH6 q11EdgeS003G030082F03AtanH5 q11EdgeS003G030082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6a6d7c6149664674 : q11EdgeS003G030082F03AtanH4 = N3.frac (13241850874010895706451855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G030082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F03AtanH4_exact : hsum (-q11EdgeS003G030082F03AtanDown ^ 2) 4 2 = q11EdgeS003G030082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G030082F03AtanDown = N3.frac (79115345997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79115345997 : Int) * (79115345997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6259237972225023924009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanDown) = N3.frac (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F03AtanDown ^ 2) = (q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanDown) := pow_two q11EdgeS003G030082F03AtanDown
  have hBridge8 : (q11EdgeS003G030082F03AtanDown ^ 2) = N3.frac (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F03AtanDown ^ 2)) = N3.frac (-6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F03AtanH4 = N3.frac (13241850874010895706451855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a6d7c6149664674
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6259237972225023924009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6259237972225023924009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082F03AtanDown ^ 2)) * q11EdgeS003G030082F03AtanH5) = N3.frac (-6259237972225023924009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6259237972225023924009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13241850874010895706451855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082F03AtanDown ^ 2)) * q11EdgeS003G030082F03AtanH5)) = N3.frac (13241850874010895706451855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13241850874010895706451855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13241850874010895706451855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082F03AtanDown ^ 2)) * q11EdgeS003G030082F03AtanH5)) = q11EdgeS003G030082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082F03AtanDown ^ 2) 4 1 q11EdgeS003G030082F03AtanH5 q11EdgeS003G030082F03AtanH4 q11EdgeS003G030082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2104828861e95bda : q11EdgeS003G030082F03AtanH3 = N3.frac (16012052758340815340557580928807971777755951349751) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G030082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F03AtanH3_exact : hsum (-q11EdgeS003G030082F03AtanDown ^ 2) 3 3 = q11EdgeS003G030082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G030082F03AtanDown = N3.frac (79115345997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79115345997 : Int) * (79115345997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6259237972225023924009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanDown) = N3.frac (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F03AtanDown ^ 2) = (q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanDown) := pow_two q11EdgeS003G030082F03AtanDown
  have hBridge8 : (q11EdgeS003G030082F03AtanDown ^ 2) = N3.frac (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F03AtanDown ^ 2)) = N3.frac (-6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F03AtanH3 = N3.frac (16012052758340815340557580928807971777755951349751) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2104828861e95bda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082F03AtanH4 = N3.frac (13241850874010895706451855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a6d7c6149664674
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6259237972225023924009 : Int) * (13241850874010895706451855 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-9209321757016679954707461581591634065615231855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082F03AtanDown ^ 2)) * q11EdgeS003G030082F03AtanH4) = N3.frac (-9209321757016679954707461581591634065615231855) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-9209321757016679954707461581591634065615231855 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16012052758340815340557580928807971777755951349751 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082F03AtanDown ^ 2)) * q11EdgeS003G030082F03AtanH4)) = N3.frac (16012052758340815340557580928807971777755951349751) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16012052758340815340557580928807971777755951349751 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16012052758340815340557580928807971777755951349751 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082F03AtanDown ^ 2)) * q11EdgeS003G030082F03AtanH4)) = q11EdgeS003G030082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082F03AtanDown ^ 2) 3 2 q11EdgeS003G030082F03AtanH4 q11EdgeS003G030082F03AtanH3 q11EdgeS003G030082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b12250d5b7344c2c : q11EdgeS003G030082F03AtanH2 = N3.frac (135546107744744207047713012033833852637745023317834573356473448149506363957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G030082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F03AtanH2_exact : hsum (-q11EdgeS003G030082F03AtanDown ^ 2) 2 4 = q11EdgeS003G030082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G030082F03AtanDown = N3.frac (79115345997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79115345997 : Int) * (79115345997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6259237972225023924009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanDown) = N3.frac (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F03AtanDown ^ 2) = (q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanDown) := pow_two q11EdgeS003G030082F03AtanDown
  have hBridge8 : (q11EdgeS003G030082F03AtanDown ^ 2) = N3.frac (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F03AtanDown ^ 2)) = N3.frac (-6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F03AtanH2 = N3.frac (135546107744744207047713012033833852637745023317834573356473448149506363957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b12250d5b7344c2c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082F03AtanH3 = N3.frac (16012052758340815340557580928807971777755951349751) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2104828861e95bda
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6259237972225023924009 : Int) * (16012052758340815340557580928807971777755951349751 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-100223248638277266040179104674174616194247348317617283778045870005071759 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082F03AtanDown ^ 2)) * q11EdgeS003G030082F03AtanH3) = N3.frac (-100223248638277266040179104674174616194247348317617283778045870005071759) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-100223248638277266040179104674174616194247348317617283778045870005071759 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135546107744744207047713012033833852637745023317834573356473448149506363957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082F03AtanDown ^ 2)) * q11EdgeS003G030082F03AtanH3)) = N3.frac (135546107744744207047713012033833852637745023317834573356473448149506363957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135546107744744207047713012033833852637745023317834573356473448149506363957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135546107744744207047713012033833852637745023317834573356473448149506363957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082F03AtanDown ^ 2)) * q11EdgeS003G030082F03AtanH3)) = q11EdgeS003G030082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082F03AtanDown ^ 2) 2 3 q11EdgeS003G030082F03AtanH3 q11EdgeS003G030082F03AtanH2 q11EdgeS003G030082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b294558fe6c27b9f : q11EdgeS003G030082F03AtanH1 = N3.frac (819809762795800759698396523832788024119362137281917606749512673695284904274746829868086637876950921) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G030082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F03AtanH1_exact : hsum (-q11EdgeS003G030082F03AtanDown ^ 2) 1 5 = q11EdgeS003G030082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G030082F03AtanDown = N3.frac (79115345997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79115345997 : Int) * (79115345997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6259237972225023924009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanDown) = N3.frac (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F03AtanDown ^ 2) = (q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanDown) := pow_two q11EdgeS003G030082F03AtanDown
  have hBridge8 : (q11EdgeS003G030082F03AtanDown ^ 2) = N3.frac (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F03AtanDown ^ 2)) = N3.frac (-6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F03AtanH1 = N3.frac (819809762795800759698396523832788024119362137281917606749512673695284904274746829868086637876950921) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b294558fe6c27b9f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082F03AtanH2 = N3.frac (135546107744744207047713012033833852637745023317834573356473448149506363957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b12250d5b7344c2c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6259237972225023924009 : Int) * (135546107744744207047713012033833852637745023317834573356473448149506363957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-848415344583207341228944347496513334226367941797903226699448438756563383599927296917921864543613 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082F03AtanDown ^ 2)) * q11EdgeS003G030082F03AtanH2) = N3.frac (-848415344583207341228944347496513334226367941797903226699448438756563383599927296917921864543613) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-848415344583207341228944347496513334226367941797903226699448438756563383599927296917921864543613 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819809762795800759698396523832788024119362137281917606749512673695284904274746829868086637876950921 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082F03AtanDown ^ 2)) * q11EdgeS003G030082F03AtanH2)) = N3.frac (819809762795800759698396523832788024119362137281917606749512673695284904274746829868086637876950921) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819809762795800759698396523832788024119362137281917606749512673695284904274746829868086637876950921 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819809762795800759698396523832788024119362137281917606749512673695284904274746829868086637876950921 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082F03AtanDown ^ 2)) * q11EdgeS003G030082F03AtanH2)) = q11EdgeS003G030082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082F03AtanDown ^ 2) 1 4 q11EdgeS003G030082F03AtanH2 q11EdgeS003G030082F03AtanH1 q11EdgeS003G030082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6d3cd978ec9f066d : q11EdgeS003G030082F03AtanH0 = N3.frac (992455741597695718415190264762819016207492442772632353720514788510469409704624436371840768644624006887022913370461209428997) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G030082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F03AtanH0_exact : hsum (-q11EdgeS003G030082F03AtanDown ^ 2) 0 6 = q11EdgeS003G030082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G030082F03AtanDown = N3.frac (79115345997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79115345997 : Int) * (79115345997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6259237972225023924009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanDown) = N3.frac (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082F03AtanDown ^ 2) = (q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanDown) := pow_two q11EdgeS003G030082F03AtanDown
  have hBridge8 : (q11EdgeS003G030082F03AtanDown ^ 2) = N3.frac (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082F03AtanDown ^ 2)) = N3.frac (-6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082F03AtanH0 = N3.frac (992455741597695718415190264762819016207492442772632353720514788510469409704624436371840768644624006887022913370461209428997) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6d3cd978ec9f066d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082F03AtanH1 = N3.frac (819809762795800759698396523832788024119362137281917606749512673695284904274746829868086637876950921) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b294558fe6c27b9f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6259237972225023924009 : Int) * (819809762795800759698396523832788024119362137281917606749512673695284904274746829868086637876950921 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1710461465764088602338616458340555409444287466618698719289063757679924771859423560572692368229058215799807839046575520763 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082F03AtanDown ^ 2)) * q11EdgeS003G030082F03AtanH1) = N3.frac (-1710461465764088602338616458340555409444287466618698719289063757679924771859423560572692368229058215799807839046575520763) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1710461465764088602338616458340555409444287466618698719289063757679924771859423560572692368229058215799807839046575520763 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992455741597695718415190264762819016207492442772632353720514788510469409704624436371840768644624006887022913370461209428997 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082F03AtanDown ^ 2)) * q11EdgeS003G030082F03AtanH1)) = N3.frac (992455741597695718415190264762819016207492442772632353720514788510469409704624436371840768644624006887022913370461209428997) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992455741597695718415190264762819016207492442772632353720514788510469409704624436371840768644624006887022913370461209428997 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992455741597695718415190264762819016207492442772632353720514788510469409704624436371840768644624006887022913370461209428997 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082F03AtanDown ^ 2)) * q11EdgeS003G030082F03AtanH1)) = q11EdgeS003G030082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082F03AtanDown ^ 2) 0 5 q11EdgeS003G030082F03AtanH1 q11EdgeS003G030082F03AtanH0 q11EdgeS003G030082F03AtanH1_exact hBridge33
theorem q11EdgeS003G030082F03AtanP0_exact : (q11EdgeS003G030082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G030082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G030082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_39e55410c5a91f12 : q11EdgeS003G030082F03AtanP1 = N3.frac (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G030082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F03AtanP1_exact : (q11EdgeS003G030082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G030082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G030082F03AtanP1 = N3.frac (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_39e55410c5a91f12
  have hBridge2 : q11EdgeS003G030082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082F03AtanDown = N3.frac (79115345997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79115345997 : Int) * (79115345997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6259237972225023924009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanDown) = N3.frac (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F03AtanDown ^ 2) = (q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanDown) := pow_two q11EdgeS003G030082F03AtanDown
  have hBridge10 : (q11EdgeS003G030082F03AtanDown ^ 2) = N3.frac (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6259237972225023924009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6259237972225023924009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F03AtanP0 * (q11EdgeS003G030082F03AtanDown ^ 2)) = N3.frac (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6259237972225023924009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6259237972225023924009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082F03AtanP0 * (q11EdgeS003G030082F03AtanDown ^ 2)) = q11EdgeS003G030082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F03AtanDown ^ 2) 0 q11EdgeS003G030082F03AtanP0 q11EdgeS003G030082F03AtanP1 q11EdgeS003G030082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c02e7b5f267a8cfa : q11EdgeS003G030082F03AtanP2 = N3.frac (39178059992943629363581786305872408206632081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G030082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F03AtanP2_exact : (q11EdgeS003G030082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G030082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G030082F03AtanP2 = N3.frac (39178059992943629363581786305872408206632081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c02e7b5f267a8cfa
  have hBridge2 : q11EdgeS003G030082F03AtanP1 = N3.frac (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_39e55410c5a91f12
  have hBridge3 : q11EdgeS003G030082F03AtanDown = N3.frac (79115345997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79115345997 : Int) * (79115345997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6259237972225023924009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanDown) = N3.frac (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F03AtanDown ^ 2) = (q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanDown) := pow_two q11EdgeS003G030082F03AtanDown
  have hBridge10 : (q11EdgeS003G030082F03AtanDown ^ 2) = N3.frac (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6259237972225023924009 : Int) * (6259237972225023924009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (39178059992943629363581786305872408206632081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F03AtanP1 * (q11EdgeS003G030082F03AtanDown ^ 2)) = N3.frac (39178059992943629363581786305872408206632081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39178059992943629363581786305872408206632081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (39178059992943629363581786305872408206632081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082F03AtanP1 * (q11EdgeS003G030082F03AtanDown ^ 2)) = q11EdgeS003G030082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F03AtanDown ^ 2) 1 q11EdgeS003G030082F03AtanP1 q11EdgeS003G030082F03AtanP2 q11EdgeS003G030082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_563c61872a104536 : q11EdgeS003G030082F03AtanP3 = N3.frac (245224800785942817762697501103437472947785053243318737364765532729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G030082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F03AtanP3_exact : (q11EdgeS003G030082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G030082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G030082F03AtanP3 = N3.frac (245224800785942817762697501103437472947785053243318737364765532729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_563c61872a104536
  have hBridge2 : q11EdgeS003G030082F03AtanP2 = N3.frac (39178059992943629363581786305872408206632081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c02e7b5f267a8cfa
  have hBridge3 : q11EdgeS003G030082F03AtanDown = N3.frac (79115345997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79115345997 : Int) * (79115345997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6259237972225023924009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanDown) = N3.frac (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F03AtanDown ^ 2) = (q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanDown) := pow_two q11EdgeS003G030082F03AtanDown
  have hBridge10 : (q11EdgeS003G030082F03AtanDown ^ 2) = N3.frac (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39178059992943629363581786305872408206632081 : Int) * (6259237972225023924009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (245224800785942817762697501103437472947785053243318737364765532729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F03AtanP2 * (q11EdgeS003G030082F03AtanDown ^ 2)) = N3.frac (245224800785942817762697501103437472947785053243318737364765532729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (245224800785942817762697501103437472947785053243318737364765532729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (245224800785942817762697501103437472947785053243318737364765532729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082F03AtanP2 * (q11EdgeS003G030082F03AtanDown ^ 2)) = q11EdgeS003G030082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F03AtanDown ^ 2) 2 q11EdgeS003G030082F03AtanP2 q11EdgeS003G030082F03AtanP3 q11EdgeS003G030082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_08b433bd053caa68 : q11EdgeS003G030082F03AtanP4 = N3.frac (1534920384810690175698130444155800308285653086115907773258526211877900413738912898390561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G030082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F03AtanP4_exact : (q11EdgeS003G030082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G030082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G030082F03AtanP4 = N3.frac (1534920384810690175698130444155800308285653086115907773258526211877900413738912898390561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_08b433bd053caa68
  have hBridge2 : q11EdgeS003G030082F03AtanP3 = N3.frac (245224800785942817762697501103437472947785053243318737364765532729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_563c61872a104536
  have hBridge3 : q11EdgeS003G030082F03AtanDown = N3.frac (79115345997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79115345997 : Int) * (79115345997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6259237972225023924009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanDown) = N3.frac (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F03AtanDown ^ 2) = (q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanDown) := pow_two q11EdgeS003G030082F03AtanDown
  have hBridge10 : (q11EdgeS003G030082F03AtanDown ^ 2) = N3.frac (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (245224800785942817762697501103437472947785053243318737364765532729 : Int) * (6259237972225023924009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1534920384810690175698130444155800308285653086115907773258526211877900413738912898390561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F03AtanP3 * (q11EdgeS003G030082F03AtanDown ^ 2)) = N3.frac (1534920384810690175698130444155800308285653086115907773258526211877900413738912898390561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1534920384810690175698130444155800308285653086115907773258526211877900413738912898390561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1534920384810690175698130444155800308285653086115907773258526211877900413738912898390561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082F03AtanP3 * (q11EdgeS003G030082F03AtanDown ^ 2)) = q11EdgeS003G030082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F03AtanDown ^ 2) 3 q11EdgeS003G030082F03AtanP3 q11EdgeS003G030082F03AtanP4 q11EdgeS003G030082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6176c016ef6a0543 : q11EdgeS003G030082F03AtanP5 = N3.frac (9607431956949317787288595469416349737259950246163925500744815801879250701922061403494431893195999536866879049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G030082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F03AtanP5_exact : (q11EdgeS003G030082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G030082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G030082F03AtanP5 = N3.frac (9607431956949317787288595469416349737259950246163925500744815801879250701922061403494431893195999536866879049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6176c016ef6a0543
  have hBridge2 : q11EdgeS003G030082F03AtanP4 = N3.frac (1534920384810690175698130444155800308285653086115907773258526211877900413738912898390561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_08b433bd053caa68
  have hBridge3 : q11EdgeS003G030082F03AtanDown = N3.frac (79115345997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79115345997 : Int) * (79115345997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6259237972225023924009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanDown) = N3.frac (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F03AtanDown ^ 2) = (q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanDown) := pow_two q11EdgeS003G030082F03AtanDown
  have hBridge10 : (q11EdgeS003G030082F03AtanDown ^ 2) = N3.frac (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1534920384810690175698130444155800308285653086115907773258526211877900413738912898390561 : Int) * (6259237972225023924009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (9607431956949317787288595469416349737259950246163925500744815801879250701922061403494431893195999536866879049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F03AtanP4 * (q11EdgeS003G030082F03AtanDown ^ 2)) = N3.frac (9607431956949317787288595469416349737259950246163925500744815801879250701922061403494431893195999536866879049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9607431956949317787288595469416349737259950246163925500744815801879250701922061403494431893195999536866879049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (9607431956949317787288595469416349737259950246163925500744815801879250701922061403494431893195999536866879049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082F03AtanP4 * (q11EdgeS003G030082F03AtanDown ^ 2)) = q11EdgeS003G030082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F03AtanDown ^ 2) 4 q11EdgeS003G030082F03AtanP4 q11EdgeS003G030082F03AtanP5 q11EdgeS003G030082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bfadba6c876b5ddc : q11EdgeS003G030082F03AtanP6 = N3.frac (60135202920505341212293997129949201886151990182479339990912977364904973656280999030611131451960811669040745856558780413071170187441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G030082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F03AtanP6_exact : (q11EdgeS003G030082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G030082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G030082F03AtanP6 = N3.frac (60135202920505341212293997129949201886151990182479339990912977364904973656280999030611131451960811669040745856558780413071170187441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bfadba6c876b5ddc
  have hBridge2 : q11EdgeS003G030082F03AtanP5 = N3.frac (9607431956949317787288595469416349737259950246163925500744815801879250701922061403494431893195999536866879049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6176c016ef6a0543
  have hBridge3 : q11EdgeS003G030082F03AtanDown = N3.frac (79115345997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79115345997 : Int) * (79115345997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6259237972225023924009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanDown) = N3.frac (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082F03AtanDown ^ 2) = (q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanDown) := pow_two q11EdgeS003G030082F03AtanDown
  have hBridge10 : (q11EdgeS003G030082F03AtanDown ^ 2) = N3.frac (6259237972225023924009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9607431956949317787288595469416349737259950246163925500744815801879250701922061403494431893195999536866879049 : Int) * (6259237972225023924009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (60135202920505341212293997129949201886151990182479339990912977364904973656280999030611131451960811669040745856558780413071170187441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082F03AtanP5 * (q11EdgeS003G030082F03AtanDown ^ 2)) = N3.frac (60135202920505341212293997129949201886151990182479339990912977364904973656280999030611131451960811669040745856558780413071170187441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60135202920505341212293997129949201886151990182479339990912977364904973656280999030611131451960811669040745856558780413071170187441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (60135202920505341212293997129949201886151990182479339990912977364904973656280999030611131451960811669040745856558780413071170187441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082F03AtanP5 * (q11EdgeS003G030082F03AtanDown ^ 2)) = q11EdgeS003G030082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082F03AtanDown ^ 2) 5 q11EdgeS003G030082F03AtanP5 q11EdgeS003G030082F03AtanP6 q11EdgeS003G030082F03AtanP5_exact hBridge19
def q11EdgeS003G030082F03AtanSeries : QI := ⟨((1233999221562152323510218615796016108579628203888031999556876849681370140193186830861028772532329262154291183957642370418825220595073594463538445867667602906947 : Rat) / (5005 * 2 ^ 520)), ((1233999221577780338369937111714497197545663028231483991089088817381536248440972725666284898448902128188493531050318750666607240838539305905415572836491033469117 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G030082F03AtanShifted : QI := ⟨((1233999221562152323510218615796016108579628203888031999556876849681370140193186830861028772532329262154291183957642370418825220595073594463538445867667602906947 : Rat) / (5005 * 2 ^ 520)), ((1233999221577780338369937111714497197545663028231483991089088817381536248440972725666284898448902128188493531050318750666607240838539305905415572836491033469117 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G030082F03AtanPositive : QI := ⟨((491160510017441468224215870992650785967130453679681316595788729038867602485434262317786008657060096827673370818079586680186674183214371286153268374409277461327309994020562423 : Rat) / (95462799072265625 * 2 ^ 520)), ((491160510017739548953616778063590142637982082137550997461330106619380778777526282711888395799219292487051153155200650491811877131589150332747251373136501526495210699911076361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G030082F03AtanValue : QI := ⟨((1648129598015 : Rat) / 1099511627776), ((1648129598017 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_65a7e47df4936b55 : q11EdgeS003G030082F03AtanSeries.lo = N3.frac (1233999221562152323510218615796016108579628203888031999556876849681370140193186830861028772532329262154291183957642370418825220595073594463538445867667602906947) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_781d26a2d937cdbe : q11EdgeS003G030082F03AtanSeries.hi = N3.frac (1233999221577780338369937111714497197545663028231483991089088817381536248440972725666284898448902128188493531050318750666607240838539305905415572836491033469117) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F03AtanSeries_exact : atser q11EdgeS003G030082F03AtanRatio = q11EdgeS003G030082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G030082F03AtanRatio q11EdgeS003G030082F03AtanDown q11EdgeS003G030082F03AtanUp q11EdgeS003G030082F03AtanH0 q11EdgeS003G030082F03AtanP6 q11EdgeS003G030082F03AtanSeries
    q11EdgeS003G030082F03AtanDown_exact q11EdgeS003G030082F03AtanUp_exact q11EdgeS003G030082F03AtanH0_exact q11EdgeS003G030082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F03AtanDown = N3.frac (79115345997) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G030082F03AtanUp = N3.frac (39557672999) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G030082F03AtanH0 = N3.frac (992455741597695718415190264762819016207492442772632353720514788510469409704624436371840768644624006887022913370461209428997) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6d3cd978ec9f066d
  have hBridge7 : q11EdgeS003G030082F03AtanP6 = N3.frac (60135202920505341212293997129949201886151990182479339990912977364904973656280999030611131451960811669040745856558780413071170187441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bfadba6c876b5ddc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (79115345997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79115345997 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G030082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (79115345997 : Int) * (992455741597695718415190264762819016207492442772632353720514788510469409704624436371840768644624006887022913370461209428997 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (78518479383210922340343262297296463608346915353719530667075017729961067605665711854499293759109857038839328680570996023442176459675009 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanH0) = N3.frac (78518479383210922340343262297296463608346915353719530667075017729961067605665711854499293759109857038839328680570996023442176459675009) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (79115345997 : Int) * (60135202920505341212293997129949201886151990182479339990912977364904973656280999030611131451960811669040745856558780413071170187441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4757617385655584956097183013022056078256919706217000150685279040141886315842841390563621259181528599281113661532592044148472210765066059023677 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanP6) = N3.frac (4757617385655584956097183013022056078256919706217000150685279040141886315842841390563621259181528599281113661532592044148472210765066059023677) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4757617385655584956097183013022056078256919706217000150685279040141886315842841390563621259181528599281113661532592044148472210765066059023677 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4757617385655584956097183013022056078256919706217000150685279040141886315842841390563621259181528599281113661532592044148472210765066059023677 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanP6) / (13 : Rat)) = N3.frac (4757617385655584956097183013022056078256919706217000150685279040141886315842841390563621259181528599281113661532592044148472210765066059023677) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((78518479383210922340343262297296463608346915353719530667075017729961067605665711854499293759109857038839328680570996023442176459675009 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4757617385655584956097183013022056078256919706217000150685279040141886315842841390563621259181528599281113661532592044148472210765066059023677 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1233999221562152323510218615796016108579628203888031999556876849681370140193186830861028772532329262154291183957642370418825220595073594463538445867667602906947 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanH0) - ((q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanP6) / (13 : Rat))) = N3.frac (1233999221562152323510218615796016108579628203888031999556876849681370140193186830861028772532329262154291183957642370418825220595073594463538445867667602906947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((78518479383210922340343262297296463608346915353719530667075017729961067605665711854499293759109857038839328680570996023442176459675009 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4757617385655584956097183013022056078256919706217000150685279040141886315842841390563621259181528599281113661532592044148472210765066059023677 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1233999221562155986875605570596432303410548230871212257385050636771486167858047740113491971520199996142660753734663816876344600690947588787140734968533051138237 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanH0) + ((q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanP6) / (13 : Rat))) = N3.frac (1233999221562155986875605570596432303410548230871212257385050636771486167858047740113491971520199996142660753734663816876344600690947588787140734968533051138237) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((39557672999 : Int) * 1099511627776 - (79115345997 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G030082F03AtanUp - q11EdgeS003G030082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1233999221562155986875605570596432303410548230871212257385050636771486167858047740113491971520199996142660753734663816876344600690947588787140734968533051138237 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1233999221577780338369937111714497197545663028231483991089088817381536248440972725666284898448902128188493531050318750666607240838539305905415572836491033469117 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanH0) + ((q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G030082F03AtanUp - q11EdgeS003G030082F03AtanDown)) = N3.frac (1233999221577780338369937111714497197545663028231483991089088817381536248440972725666284898448902128188493531050318750666607240838539305905415572836491033469117) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G030082F03AtanSeries.lo = N3.frac (1233999221562152323510218615796016108579628203888031999556876849681370140193186830861028772532329262154291183957642370418825220595073594463538445867667602906947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65a7e47df4936b55
  have hBridge52 : q11EdgeS003G030082F03AtanSeries.hi = N3.frac (1233999221577780338369937111714497197545663028231483991089088817381536248440972725666284898448902128188493531050318750666607240838539305905415572836491033469117) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_781d26a2d937cdbe
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1233999221562152323510218615796016108579628203888031999556876849681370140193186830861028772532329262154291183957642370418825220595073594463538445867667602906947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1233999221562152323510218615796016108579628203888031999556876849681370140193186830861028772532329262154291183957642370418825220595073594463538445867667602906947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanH0) - ((q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanP6) / (13 : Rat))) = q11EdgeS003G030082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1233999221577780338369937111714497197545663028231483991089088817381536248440972725666284898448902128188493531050318750666607240838539305905415572836491033469117 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1233999221577780338369937111714497197545663028231483991089088817381536248440972725666284898448902128188493531050318750666607240838539305905415572836491033469117 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanH0) + ((q11EdgeS003G030082F03AtanDown * q11EdgeS003G030082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G030082F03AtanUp - q11EdgeS003G030082F03AtanDown)) = q11EdgeS003G030082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0dabad58710bcf69 : q11EdgeS003G030082F03AtanShifted.lo = N3.frac (1233999221562152323510218615796016108579628203888031999556876849681370140193186830861028772532329262154291183957642370418825220595073594463538445867667602906947) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b1394d34c3a36dd9 : q11EdgeS003G030082F03AtanShifted.hi = N3.frac (1233999221577780338369937111714497197545663028231483991089088817381536248440972725666284898448902128188493531050318750666607240838539305905415572836491033469117) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F03AtanShifted_exact : atanS q11EdgeS003G030082F03AtanReduced = q11EdgeS003G030082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G030082F03AtanReduced q11EdgeS003G030082F03AtanRatio q11EdgeS003G030082F03AtanIndex q11EdgeS003G030082F03AtanSeries q11EdgeS003G030082F03AtanShifted
    q11EdgeS003G030082F03AtanIndex_exact q11EdgeS003G030082F03AtanRatio_exact q11EdgeS003G030082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F03AtanSeries.lo = N3.frac (1233999221562152323510218615796016108579628203888031999556876849681370140193186830861028772532329262154291183957642370418825220595073594463538445867667602906947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65a7e47df4936b55
  have hBridge5 : q11EdgeS003G030082F03AtanSeries.hi = N3.frac (1233999221577780338369937111714497197545663028231483991089088817381536248440972725666284898448902128188493531050318750666607240838539305905415572836491033469117) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_781d26a2d937cdbe
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1233999221562152323510218615796016108579628203888031999556876849681370140193186830861028772532329262154291183957642370418825220595073594463538445867667602906947 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1233999221562152323510218615796016108579628203888031999556876849681370140193186830861028772532329262154291183957642370418825220595073594463538445867667602906947 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G030082F03AtanSeries.lo) = N3.frac (1233999221562152323510218615796016108579628203888031999556876849681370140193186830861028772532329262154291183957642370418825220595073594463538445867667602906947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1233999221577780338369937111714497197545663028231483991089088817381536248440972725666284898448902128188493531050318750666607240838539305905415572836491033469117 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1233999221577780338369937111714497197545663028231483991089088817381536248440972725666284898448902128188493531050318750666607240838539305905415572836491033469117 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G030082F03AtanSeries.hi) = N3.frac (1233999221577780338369937111714497197545663028231483991089088817381536248440972725666284898448902128188493531050318750666607240838539305905415572836491033469117) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G030082F03AtanShifted.lo = N3.frac (1233999221562152323510218615796016108579628203888031999556876849681370140193186830861028772532329262154291183957642370418825220595073594463538445867667602906947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0dabad58710bcf69
  have hBridge17 : q11EdgeS003G030082F03AtanShifted.hi = N3.frac (1233999221577780338369937111714497197545663028231483991089088817381536248440972725666284898448902128188493531050318750666607240838539305905415572836491033469117) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1394d34c3a36dd9
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1233999221562152323510218615796016108579628203888031999556876849681370140193186830861028772532329262154291183957642370418825220595073594463538445867667602906947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1233999221562152323510218615796016108579628203888031999556876849681370140193186830861028772532329262154291183957642370418825220595073594463538445867667602906947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G030082F03AtanSeries.lo) = q11EdgeS003G030082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1233999221577780338369937111714497197545663028231483991089088817381536248440972725666284898448902128188493531050318750666607240838539305905415572836491033469117 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1233999221577780338369937111714497197545663028231483991089088817381536248440972725666284898448902128188493531050318750666607240838539305905415572836491033469117 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G030082F03AtanSeries.hi) = q11EdgeS003G030082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G030082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_420bbe45e656f7d2 : q11EdgeS003G030082F03AtanPositive.lo = N3.frac (491160510017441468224215870992650785967130453679681316595788729038867602485434262317786008657060096827673370818079586680186674183214371286153268374409277461327309994020562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4f0928ebbe12edae : q11EdgeS003G030082F03AtanPositive.hi = N3.frac (491160510017739548953616778063590142637982082137550997461330106619380778777526282711888395799219292487051153155200650491811877131589150332747251373136501526495210699911076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082F03AtanPositive_exact : atanP q11EdgeS003G030082F03AtanMagnitude = q11EdgeS003G030082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G030082F03AtanMagnitude q11EdgeS003G030082F03AtanReduced q11EdgeS003G030082F03AtanShifted q11EdgeS003G030082F03AtanPositive
    q11EdgeS003G030082F03AtanReduced_exact q11EdgeS003G030082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F03AtanMagnitude = N3.frac (613048953181078327) (44111930078125000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (44111930078125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44111930078124999 rfl
  have hInt7 : (1 : Int) * 44111930078125000 < (613048953181078327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 568937023102953326 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G030082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G030082F03AtanShifted.lo = N3.frac (1233999221562152323510218615796016108579628203888031999556876849681370140193186830861028772532329262154291183957642370418825220595073594463538445867667602906947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0dabad58710bcf69
  have hBridge24 : q11EdgeS003G030082F03AtanShifted.hi = N3.frac (1233999221577780338369937111714497197545663028231483991089088817381536248440972725666284898448902128188493531050318750666607240838539305905415572836491033469117) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1394d34c3a36dd9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1233999221577780338369937111714497197545663028231483991089088817381536248440972725666284898448902128188493531050318750666607240838539305905415572836491033469117 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (491160510017441468224215870992650785967130453679681316595788729038867602485434262317786008657060096827673370818079586680186674183214371286153268374409277461327309994020562423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G030082F03AtanShifted.hi) = N3.frac (491160510017441468224215870992650785967130453679681316595788729038867602485434262317786008657060096827673370818079586680186674183214371286153268374409277461327309994020562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1233999221562152323510218615796016108579628203888031999556876849681370140193186830861028772532329262154291183957642370418825220595073594463538445867667602906947 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (491160510017739548953616778063590142637982082137550997461330106619380778777526282711888395799219292487051153155200650491811877131589150332747251373136501526495210699911076361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G030082F03AtanShifted.lo) = N3.frac (491160510017739548953616778063590142637982082137550997461330106619380778777526282711888395799219292487051153155200650491811877131589150332747251373136501526495210699911076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G030082F03AtanPositive.lo = N3.frac (491160510017441468224215870992650785967130453679681316595788729038867602485434262317786008657060096827673370818079586680186674183214371286153268374409277461327309994020562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_420bbe45e656f7d2
  have hBridge46 : q11EdgeS003G030082F03AtanPositive.hi = N3.frac (491160510017739548953616778063590142637982082137550997461330106619380778777526282711888395799219292487051153155200650491811877131589150332747251373136501526495210699911076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f0928ebbe12edae
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (491160510017441468224215870992650785967130453679681316595788729038867602485434262317786008657060096827673370818079586680186674183214371286153268374409277461327309994020562423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (491160510017441468224215870992650785967130453679681316595788729038867602485434262317786008657060096827673370818079586680186674183214371286153268374409277461327309994020562423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G030082F03AtanShifted.hi) = q11EdgeS003G030082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (491160510017739548953616778063590142637982082137550997461330106619380778777526282711888395799219292487051153155200650491811877131589150332747251373136501526495210699911076361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (491160510017739548953616778063590142637982082137550997461330106619380778777526282711888395799219292487051153155200650491811877131589150332747251373136501526495210699911076361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G030082F03AtanShifted.lo) = q11EdgeS003G030082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G030082F03AtanValue_exact : atanI q11EdgeS003G030082F03AtanArgument = q11EdgeS003G030082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G030082F03AtanArgument q11EdgeS003G030082F03AtanMagnitude q11EdgeS003G030082F03AtanPositive q11EdgeS003G030082F03AtanValue
    q11EdgeS003G030082F03AtanMagnitude_exact q11EdgeS003G030082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F03AtanArgument = N3.frac (613048953181078327) (44111930078125000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (44111930078125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44111930078124999 rfl
  have hInt7 : (0 : Int) * 44111930078125000 ≤ (613048953181078327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 613048953181078327 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G030082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082F03AtanPositive.lo = N3.frac (491160510017441468224215870992650785967130453679681316595788729038867602485434262317786008657060096827673370818079586680186674183214371286153268374409277461327309994020562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_420bbe45e656f7d2
  have hBridge10 : q11EdgeS003G030082F03AtanPositive.hi = N3.frac (491160510017739548953616778063590142637982082137550997461330106619380778777526282711888395799219292487051153155200650491811877131589150332747251373136501526495210699911076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f0928ebbe12edae
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1648129598015 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (491160510017441468224215870992650785967130453679681316595788729038867602485434262317786008657060096827673370818079586680186674183214371286153268374409277461327309994020562423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 99149890076675806523974390658441498123613670913738525973538567126707237963707424334362892510845043997159853449210210413589481245028574444954687084686637048901416527748661248 rfl
  have hInt13 : (491160510017441468224215870992650785967130453679681316595788729038867602485434262317786008657060096827673370818079586680186674183214371286153268374409277461327309994020562423 : Int) * 1099511627776 < ((1648129598015 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 228516509773727994664345897994001177013272197895172259453738898819715755056400498609452443730977962133643903631958552694433166135214553399683498527009900551098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS003G030082F03AtanPositive.lo) = N3.frac (1648129598015) 1099511627776 := root129_rdn_cert (1648129598015 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1648129598017 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (491160510017739548953616778063590142637982082137550997461330106619380778777526282711888395799219292487051153155200650491811877131589150332747251373136501526495210699911076361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 99226718218520720195094460556317080879385247853868391577736063514433624843704218473337491038361134683358557464835373099474637089673042098156369571628507327319828135344603135 rfl
  have hInt17 : (491160510017739548953616778063590142637982082137550997461330106619380778777526282711888395799219292487051153155200650491811877131589150332747251373136501526495210699911076361 : Int) * 1099511627776 ≤ (1648129598017 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 228439681631883080993225828096125594257500620955042393849541402431989368176403704470477845203461871447445199616333390008548010290570085746481816040068030272680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS003G030082F03AtanPositive.hi) = N3.frac (1648129598017) 1099511627776 := root129_rup_cert (1648129598017 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G030082F03AtanValue.lo = N3.frac (1648129598015) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G030082F03AtanValue.hi = N3.frac (1648129598017) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1648129598015 : Int) * 1099511627776 = (1648129598015 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G030082F03AtanPositive.lo) = q11EdgeS003G030082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1648129598017 : Int) * 1099511627776 = (1648129598017 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G030082F03AtanPositive.hi) = q11EdgeS003G030082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G030082F03 : EV := ⟨⟨((5574081420143 : Rat) / 1099511627776), ((2787040710075 : Rat) / 549755813888)⟩, ⟨((1939012231689 : Rat) / 1099511627776), ((969506115845 : Rat) / 549755813888)⟩, ⟨((1648129598015 : Rat) / 1099511627776), ((1648129598017 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G030082F03AtU_exact : edge q11EdgeS003G030082F03U q11EdgeS003G030082Y = q11EdgeS003G030082F03 := by
  refine q11Edge082_exact q11EdgeS003G030082F03U q11EdgeS003G030082Y q11EdgeS003G030082F03LogArgument q11EdgeS003G030082F03AtanArgument q11EdgeS003G030082F03LogValue q11EdgeS003G030082F03AtanValue q11EdgeS003G030082F03
    q11EdgeS003G030082F03LogArgument_exact q11EdgeS003G030082F03AtanArgument_exact q11EdgeS003G030082F03LogValue_exact q11EdgeS003G030082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082F03U = N3.frac (1839146859543234981) (316118710728845000) := rfl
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
  have hInt17 : 0 < (316118710728845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316118710728844999 rfl
  have hInt18 : (0 : Int) * 316118710728845000 ≤ (1839146859543234981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1839146859543234981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G030082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63223742145769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63223742145768 rfl
  have hInt22 : (0 : Int) * 63223742145769 ≤ (26467158046875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26467158046875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G030082F03LogValue.lo = N3.frac (1939012231689) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G030082F03LogValue.hi = N3.frac (969506115845) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1939012231689 : Int) * (1099511627776 : Int) = (1939012231689 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F03LogValue.lo) = N3.frac (1939012231689) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (969506115845 : Int) * (549755813888 : Int) = (969506115845 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F03LogValue.hi) = N3.frac (969506115845) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G030082F03AtanValue.lo = N3.frac (1648129598015) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G030082F03AtanValue.hi = N3.frac (1648129598017) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1939012231689 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (839500603913 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F03LogValue.lo) - (1 : Rat)) = N3.frac (839500603913) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1839146859543234981 : Int) * (839500603913 : Int) * (347576198203922841306398720000 : Int) = (1543964899271243153883167080653 : Int) * 316118710728845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F03LogValue.lo) - (1 : Rat))) = N3.frac (1543964899271243153883167080653) (347576198203922841306398720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (69515239640784568261279744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26467158046875 : Int) * (1648129598015 : Int) * (69515239640784568261279744 : Int) = (43621306552395566276953125 : Int) * 63223742145769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G030082Y * q11EdgeS003G030082F03AtanValue.lo) = N3.frac (43621306552395566276953125) (69515239640784568261279744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (69515239640784568261279744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1543964899271243153883167080653 : Int) * 69515239640784568261279744 + (43621306552395566276953125 : Int) * 347576198203922841306398720000) * (347576198203922841306398720000 : Int) = (1762071432033220985267932705653 : Int) * 347576198203922841306398720000 * 69515239640784568261279744 := rfl
  have hBridge57 : ((q11EdgeS003G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082F03AtanValue.lo)) = N3.frac (1762071432033220985267932705653) (347576198203922841306398720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((969506115845 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (419750301957 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F03LogValue.hi) - (1 : Rat)) = N3.frac (419750301957) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (173788099101961420653199360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1839146859543234981 : Int) * (419750301957 : Int) * (173788099101961420653199360000 : Int) = (771982449636541150371355157817 : Int) * 316118710728845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F03LogValue.hi) - (1 : Rat))) = N3.frac (771982449636541150371355157817) (173788099101961420653199360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (69515239640784568261279744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26467158046875 : Int) * (1648129598017 : Int) * (69515239640784568261279744 : Int) = (43621306552448500593046875 : Int) * 63223742145769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G030082Y * q11EdgeS003G030082F03AtanValue.hi) = N3.frac (43621306552448500593046875) (69515239640784568261279744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (173788099101961420653199360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (69515239640784568261279744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (173788099101961420653199360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((771982449636541150371355157817 : Int) * 69515239640784568261279744 + (43621306552448500593046875 : Int) * 173788099101961420653199360000) * (173788099101961420653199360000 : Int) = (881035716017662401853972345317 : Int) * 173788099101961420653199360000 * 69515239640784568261279744 := rfl
  have hBridge77 : ((q11EdgeS003G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082F03AtanValue.hi)) = N3.frac (881035716017662401853972345317) (173788099101961420653199360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (347576198203922841306398720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5574081420143 : Int) * 347576198203922841306398720000 ≤ (1762071432033220985267932705653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7077637500606116360490057728 rfl
  have hInt80 : (1762071432033220985267932705653 : Int) * 1099511627776 < ((5574081420143 : Int)+1) * 347576198203922841306398720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 340498560703316724945908662271 rfl
  have hBridge81 : (rdn ((q11EdgeS003G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082F03AtanValue.lo))) = N3.frac (5574081420143) 1099511627776 := root129_rdn_cert (5574081420143 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (173788099101961420653199360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5574081420150 : Int)-1) * 173788099101961420653199360000 < (881035716017662401853972345317 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117396642899905841965136084991 rfl
  have hInt84 : (881035716017662401853972345317 : Int) * 1099511627776 ≤ (5574081420150 : Int) * 173788099101961420653199360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56391456202055578688063275008 rfl
  have hBridge85 : (rup ((q11EdgeS003G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082F03AtanValue.hi))) = N3.frac (5574081420150) 1099511627776 := root129_rup_cert (5574081420150 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G030082F03.g.lo = N3.frac (5574081420143) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5574081420143 : Int) * 1099511627776 = (5574081420143 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082F03AtanValue.lo))) = q11EdgeS003G030082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G030082F03.g.hi = N3.frac (2787040710075) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5574081420150 : Int) * 549755813888 = (2787040710075 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G030082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082F03AtanValue.hi))) = q11EdgeS003G030082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G030082F03.l.lo = N3.frac (1939012231689) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1939012231689 : Int) * 1099511627776 = (1939012231689 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F03LogValue.lo) = q11EdgeS003G030082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G030082F03.l.hi = N3.frac (969506115845) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (969506115845 : Int) * 549755813888 = (969506115845 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082F03LogValue.hi) = q11EdgeS003G030082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G030082F03.a.lo = N3.frac (1648129598015) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1648129598015 : Int) * 1099511627776 = (1648129598015 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G030082F03AtanValue.lo = q11EdgeS003G030082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G030082F03.a.hi = N3.frac (1648129598017) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1648129598017 : Int) * 1099511627776 = (1648129598017 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G030082F03AtanValue.hi = q11EdgeS003G030082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G030082F03_exact : edge (q11EdgeS003G030082X + frequencyEdge 3) q11EdgeS003G030082Y = q11EdgeS003G030082F03 := by
  rw [q11EdgeS003G030082F03U_exact]
  exact q11EdgeS003G030082F03AtU_exact

end Li2Lean.P0.Q11Data
end
