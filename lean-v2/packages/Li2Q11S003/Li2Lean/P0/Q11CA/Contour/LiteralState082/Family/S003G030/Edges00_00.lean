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
def q11EdgeS003G030082P00U : Rat := ((653701694310066231 : Rat) / 316118710728845000)
def q11EdgeS003G030082P00LogArgument : Rat := ((444838666520807778627363336231545361 : Rat) / 99931039272867182911115034025000000)
def q11EdgeS003G030082P00AtanArgument : Rat := ((217900564770022077 : Rat) / 44111930078125000)
theorem q11EdgeS003G030082P00U_exact : q11EdgeS003G030082X - pinnedEdge 0 = q11EdgeS003G030082P00U := by
  have hBridge1 : q11EdgeS003G030082X = N3.frac (732731371992277481) (316118710728845000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((732731371992277481 : Int) * 32 - (8 : Int) * 316118710728845000) * (316118710728845000 : Int) = (653701694310066231 : Int) * 316118710728845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G030082X - pinnedEdge 0) = N3.frac (653701694310066231) (316118710728845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G030082P00U = N3.frac (653701694310066231) (316118710728845000) := rfl
  have hInt9 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (653701694310066231 : Int) * 316118710728845000 = (653701694310066231 : Int) * 316118710728845000 := rfl
  have hBridge12 : (q11EdgeS003G030082X - pinnedEdge 0) = q11EdgeS003G030082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G030082P00LogArgument_exact : q11EdgeS003G030082P00U ^ 2 + q11EdgeS003G030082Y ^ 2 = q11EdgeS003G030082P00LogArgument := by
  have hBridge1 : q11EdgeS003G030082P00U = N3.frac (653701694310066231) (316118710728845000) := rfl
  have hInt2 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (653701694310066231 : Int) * (653701694310066231 : Int) * (99931039272867182911115034025000000 : Int) = (427325905143851277009931695606545361 : Int) * 316118710728845000 * 316118710728845000 := rfl
  have hBridge6 : (q11EdgeS003G030082P00U * q11EdgeS003G030082P00U) = N3.frac (427325905143851277009931695606545361) (99931039272867182911115034025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P00U ^ 2) = (q11EdgeS003G030082P00U * q11EdgeS003G030082P00U) := pow_two q11EdgeS003G030082P00U
  have hBridge8 : (q11EdgeS003G030082P00U ^ 2) = N3.frac (427325905143851277009931695606545361) (99931039272867182911115034025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((427325905143851277009931695606545361 : Int) * 3997241570914687316444601361 + (700510455078260064697265625 : Int) * 99931039272867182911115034025000000) * (99931039272867182911115034025000000 : Int) = (444838666520807778627363336231545361 : Int) * 99931039272867182911115034025000000 * 3997241570914687316444601361 := rfl
  have hBridge21 : ((q11EdgeS003G030082P00U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = N3.frac (444838666520807778627363336231545361) (99931039272867182911115034025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G030082P00LogArgument = N3.frac (444838666520807778627363336231545361) (99931039272867182911115034025000000) := rfl
  have hInt23 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (444838666520807778627363336231545361 : Int) * 99931039272867182911115034025000000 = (444838666520807778627363336231545361 : Int) * 99931039272867182911115034025000000 := rfl
  have hBridge26 : ((q11EdgeS003G030082P00U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = q11EdgeS003G030082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G030082P00AtanArgument_exact : q11EdgeS003G030082P00U / q11EdgeS003G030082Y = q11EdgeS003G030082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G030082P00U = N3.frac (653701694310066231) (316118710728845000) := rfl
  have hBridge2 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44111930078125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26467158046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (653701694310066231 : Int) * 63223742145769 * (44111930078125000 : Int) = (217900564770022077 : Int) * 316118710728845000 * (26467158046875 : Int) := rfl
  have hBridge8 : (q11EdgeS003G030082P00U / q11EdgeS003G030082Y) = N3.frac (217900564770022077) (44111930078125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G030082P00AtanArgument = N3.frac (217900564770022077) (44111930078125000) := rfl
  have hInt10 : (44111930078125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (44111930078125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (217900564770022077 : Int) * 44111930078125000 = (217900564770022077 : Int) * 44111930078125000 := rfl
  have hBridge13 : (q11EdgeS003G030082P00U / q11EdgeS003G030082Y) = q11EdgeS003G030082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G030082P00LogK : Int := 2
def q11EdgeS003G030082P00LogDown : Rat := ((1223607024111 : Rat) / 1099511627776)
def q11EdgeS003G030082P00LogUp : Rat := ((76475439007 : Rat) / 68719476736)
def q11EdgeS003G030082P00LogY : Rat := ((124095396335 : Rat) / 2323118651887)
theorem q11EdgeS003G030082P00LogK_exact : logRed q11EdgeS003G030082P00LogArgument = q11EdgeS003G030082P00LogK := by
  have hBridge1 : q11EdgeS003G030082P00LogArgument = N3.frac (444838666520807778627363336231545361) (99931039272867182911115034025000000) := rfl
  have hInt2 : (99931039272867182911115034025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-40608021177723543223460838127111759 : Int) * 444838666520807778627363336231545361 + (180764836653229147766453978076796405 : Int) * 99931039272867182911115034025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G030082P00LogArgument.num = (444838666520807778627363336231545361 : Int) ∧ q11EdgeS003G030082P00LogArgument.den = (99931039272867182911115034025000000 : Nat) := N3.canonical hInt2 (-40608021177723543223460838127111759) (180764836653229147766453978076796405) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 118 ≤ 444838666520807778627363336231545361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (444838666520807778627363336231545361 : Nat) < 2 ^ (118 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 444838666520807778627363336231545361 = 118 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 116 ≤ 99931039272867182911115034025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99931039272867182911115034025000000 : Nat) < 2 ^ (116 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99931039272867182911115034025000000 = 116 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (399724157091468731644460136100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (444838666520807778627363336231545361 : Int) * 1 * (399724157091468731644460136100000000 : Int) = (444838666520807778627363336231545361 : Int) * 99931039272867182911115034025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G030082P00LogArgument / pow2z (2 : Int)) = N3.frac (444838666520807778627363336231545361) (399724157091468731644460136100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (399724157091468731644460136100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399724157091468731644460136099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (444838666520807778627363336231545361 : Int) * 3 ≤ (4 : Int) * 399724157091468731644460136100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 264380628803451590695750535705363917 rfl
  have hBridge42 : (q11EdgeS003G030082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (399724157091468731644460136100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399724157091468731644460136099999999 rfl
  have hInt45 : (2 : Int) * 399724157091468731644460136100000000 ≤ (444838666520807778627363336231545361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 535067685379485872593169736494636083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G030082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (118 : Int) - 116 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G030082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G030082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 444838666520807778627363336231545361 : Int) - (Nat.log2 99931039272867182911115034025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G030082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G030082P00LogDown_exact : rdn (q11EdgeS003G030082P00LogArgument / pow2z q11EdgeS003G030082P00LogK) = q11EdgeS003G030082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G030082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G030082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G030082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P00LogArgument = N3.frac (444838666520807778627363336231545361) (99931039272867182911115034025000000) := rfl
  have hInt10 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (399724157091468731644460136100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (444838666520807778627363336231545361 : Int) * 1 * (399724157091468731644460136100000000 : Int) = (444838666520807778627363336231545361 : Int) * 99931039272867182911115034025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P00LogArgument / pow2z q11EdgeS003G030082P00LogK) = N3.frac (444838666520807778627363336231545361) (399724157091468731644460136100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (399724157091468731644460136100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1223607024111 : Int) * 399724157091468731644460136100000000 ≤ (444838666520807778627363336231545361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28663299289402322437396005991547136 rfl
  have hInt18 : (444838666520807778627363336231545361 : Int) * 1099511627776 < ((1223607024111 : Int)+1) * 399724157091468731644460136100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371060857802066409207064130108452863 rfl
  have hBridge19 : (rdn (q11EdgeS003G030082P00LogArgument / pow2z q11EdgeS003G030082P00LogK)) = N3.frac (1223607024111) 1099511627776 := root129_rdn_cert (1223607024111 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G030082P00LogDown = N3.frac (1223607024111) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1223607024111 : Int) * 1099511627776 = (1223607024111 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G030082P00LogArgument / pow2z q11EdgeS003G030082P00LogK)) = q11EdgeS003G030082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G030082P00LogUp_exact : rup (q11EdgeS003G030082P00LogArgument / pow2z q11EdgeS003G030082P00LogK) = q11EdgeS003G030082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G030082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G030082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G030082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P00LogArgument = N3.frac (444838666520807778627363336231545361) (99931039272867182911115034025000000) := rfl
  have hInt10 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (399724157091468731644460136100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (444838666520807778627363336231545361 : Int) * 1 * (399724157091468731644460136100000000 : Int) = (444838666520807778627363336231545361 : Int) * 99931039272867182911115034025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P00LogArgument / pow2z q11EdgeS003G030082P00LogK) = N3.frac (444838666520807778627363336231545361) (399724157091468731644460136100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (399724157091468731644460136100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1223607024112 : Int)-1) * 399724157091468731644460136100000000 < (444838666520807778627363336231545361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28663299289402322437396005991547135 rfl
  have hInt18 : (444838666520807778627363336231545361 : Int) * 1099511627776 ≤ (1223607024112 : Int) * 399724157091468731644460136100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 371060857802066409207064130108452864 rfl
  have hBridge19 : (rup (q11EdgeS003G030082P00LogArgument / pow2z q11EdgeS003G030082P00LogK)) = N3.frac (1223607024112) 1099511627776 := root129_rup_cert (1223607024112 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G030082P00LogUp = N3.frac (76475439007) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1223607024112 : Int) * 68719476736 = (76475439007 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G030082P00LogArgument / pow2z q11EdgeS003G030082P00LogK)) = q11EdgeS003G030082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G030082P00LogY_exact : logCoordinate q11EdgeS003G030082P00LogDown = q11EdgeS003G030082P00LogY := by
  have hBridge1 : q11EdgeS003G030082P00LogDown = N3.frac (1223607024111) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1223607024111 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (124095396335 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G030082P00LogDown - (1 : Rat)) = N3.frac (124095396335) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1223607024111 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2323118651887 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G030082P00LogDown + (1 : Rat)) = N3.frac (2323118651887) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124095396335 : Int) * 1099511627776 * (2323118651887 : Int) = (124095396335 : Int) * 1099511627776 * (2323118651887 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G030082P00LogDown - (1 : Rat)) / (q11EdgeS003G030082P00LogDown + (1 : Rat))) = N3.frac (124095396335) (2323118651887) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G030082P00LogDown = ((q11EdgeS003G030082P00LogDown - (1 : Rat)) / (q11EdgeS003G030082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G030082P00LogDown = N3.frac (124095396335) (2323118651887) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G030082P00LogY = N3.frac (124095396335) (2323118651887) := rfl
  have hInt23 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124095396335 : Int) * 2323118651887 = (124095396335 : Int) * 2323118651887 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G030082P00LogDown = q11EdgeS003G030082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G030082P00LogH0 : Rat := ((3175855549749007605205526177518656470667703928133035294438871238042210447482584901091731941194762298490224412261481754138670332 : Rat) / 3172832544686905152349115773282901706863703008245074425596966682360867406476559690099253201351875960219633785103018208091910357)
def q11EdgeS003G030082P00LogH1 : Rat := ((196303269755230878298208286136809912012650952452359486162487920730822091011950694052764716916872273991 : Rat) / 587901229138951911157045161807156751398715670754236176139502247402720993753316857841842856150249478453)
def q11EdgeS003G030082P00LogH2 : Rat := ((109156050917345564216993616674276005019595281068925189732816351413659339778912 : Rat) / 544667659504855727071102418491903231523929814543443924626934058012951504350185)
def q11EdgeS003G030082P00LogH3 : Rat := ((2889919771860161606095126391901432007907603390693039 : Rat) / 20184537443134377520370067363113137971209262852253173)
def q11EdgeS003G030082P00LogH4 : Rat := ((59504279984721861758158484 : Rat) / 534291146803781956577416131)
def q11EdgeS003G030082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082P00LogP1 : Rat := ((15399667391540731432225 : Rat) / 5396880270745272288660769)
def q11EdgeS003G030082P00LogP2 : Rat := ((237149755770082915289540508631746099768450625 : Rat) / 29126316656759563521457528662500920593375559671361)
def q11EdgeS003G030082P00LogP3 : Rat := ((3652027360844394291039918186741371029790240784036421422325446390625 : Rat) / 157191243724345087177807335784099056716862861340099256746589915732453536609)
def q11EdgeS003G030082P00LogP4 : Rat := ((56240006661809974974228267790025568443856347134562552374198637243484170826240113062890625 : Rat) / 848342321989829597629213797701524893793240506138868941038242781244907638893675119540898782323592321)
def q11EdgeS003G030082P00LogP5 : Rat := ((866077396689908575999733169855078240127274564450515433934905167459273315950835818010739267960352154154775390625 : Rat) / 4578401940385144519984294045141272304276627717525359921496344418991150658696334329147551517102274112871044422948078222354849)
def q11EdgeS003G030082P00LogP6 : Rat := ((13337303844356071707724169859022958548395233452345784002630714204731054242824332830306612382171022644009149024768575290670840087890625 : Rat) / 24709087103606458753521599571467129968060682036200976068161275778976549833260534170851794513750689678970674127008744681971398621213579761031703218881)
theorem q11EdgeS003G030082P00LogH6_exact : hsum (q11EdgeS003G030082P00LogY ^ 2) 6 0 = q11EdgeS003G030082P00LogH6 := by
  have hBridge1 : q11EdgeS003G030082P00LogY = N3.frac (124095396335) (2323118651887) := rfl
  have hInt2 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124095396335 : Int) * (124095396335 : Int) * (5396880270745272288660769 : Int) = (15399667391540731432225 : Int) * 2323118651887 * 2323118651887 := rfl
  have hBridge6 : (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogY) = N3.frac (15399667391540731432225) (5396880270745272288660769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P00LogY ^ 2) = (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogY) := pow_two q11EdgeS003G030082P00LogY
  have hBridge8 : (q11EdgeS003G030082P00LogY ^ 2) = N3.frac (15399667391540731432225) (5396880270745272288660769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G030082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G030082P00LogH5_exact : hsum (q11EdgeS003G030082P00LogY ^ 2) 5 1 = q11EdgeS003G030082P00LogH5 := by
  have hBridge1 : q11EdgeS003G030082P00LogY = N3.frac (124095396335) (2323118651887) := rfl
  have hInt2 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124095396335 : Int) * (124095396335 : Int) * (5396880270745272288660769 : Int) = (15399667391540731432225 : Int) * 2323118651887 * 2323118651887 := rfl
  have hBridge6 : (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogY) = N3.frac (15399667391540731432225) (5396880270745272288660769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P00LogY ^ 2) = (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogY) := pow_two q11EdgeS003G030082P00LogY
  have hBridge8 : (q11EdgeS003G030082P00LogY ^ 2) = N3.frac (15399667391540731432225) (5396880270745272288660769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15399667391540731432225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5396880270745272288660769 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G030082P00LogY ^ 2) * q11EdgeS003G030082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082P00LogY ^ 2) * q11EdgeS003G030082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082P00LogY ^ 2) * q11EdgeS003G030082P00LogH6)) = q11EdgeS003G030082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P00LogY ^ 2) 5 0 q11EdgeS003G030082P00LogH6 q11EdgeS003G030082P00LogH5 q11EdgeS003G030082P00LogH6_exact hBridge32
theorem q11EdgeS003G030082P00LogH4_exact : hsum (q11EdgeS003G030082P00LogY ^ 2) 4 2 = q11EdgeS003G030082P00LogH4 := by
  have hBridge1 : q11EdgeS003G030082P00LogY = N3.frac (124095396335) (2323118651887) := rfl
  have hInt2 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124095396335 : Int) * (124095396335 : Int) * (5396880270745272288660769 : Int) = (15399667391540731432225 : Int) * 2323118651887 * 2323118651887 := rfl
  have hBridge6 : (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogY) = N3.frac (15399667391540731432225) (5396880270745272288660769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P00LogY ^ 2) = (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogY) := pow_two q11EdgeS003G030082P00LogY
  have hBridge8 : (q11EdgeS003G030082P00LogY ^ 2) = N3.frac (15399667391540731432225) (5396880270745272288660769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P00LogH4 = N3.frac (59504279984721861758158484) (534291146803781956577416131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59365682978197995175268459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15399667391540731432225 : Int) * (1 : Int) * (59365682978197995175268459 : Int) = (15399667391540731432225 : Int) * 5396880270745272288660769 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G030082P00LogY ^ 2) * q11EdgeS003G030082P00LogH5) = N3.frac (15399667391540731432225) (59365682978197995175268459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59365682978197995175268459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (534291146803781956577416131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59365682978197995175268459 + (15399667391540731432225 : Int) * 9) * (534291146803781956577416131 : Int) = (59504279984721861758158484 : Int) * 9 * 59365682978197995175268459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082P00LogY ^ 2) * q11EdgeS003G030082P00LogH5)) = N3.frac (59504279984721861758158484) (534291146803781956577416131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (534291146803781956577416131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (534291146803781956577416131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59504279984721861758158484 : Int) * 534291146803781956577416131 = (59504279984721861758158484 : Int) * 534291146803781956577416131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082P00LogY ^ 2) * q11EdgeS003G030082P00LogH5)) = q11EdgeS003G030082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P00LogY ^ 2) 4 1 q11EdgeS003G030082P00LogH5 q11EdgeS003G030082P00LogH4 q11EdgeS003G030082P00LogH5_exact hBridge32
theorem q11EdgeS003G030082P00LogH3_exact : hsum (q11EdgeS003G030082P00LogY ^ 2) 3 3 = q11EdgeS003G030082P00LogH3 := by
  have hBridge1 : q11EdgeS003G030082P00LogY = N3.frac (124095396335) (2323118651887) := rfl
  have hInt2 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124095396335 : Int) * (124095396335 : Int) * (5396880270745272288660769 : Int) = (15399667391540731432225 : Int) * 2323118651887 * 2323118651887 := rfl
  have hBridge6 : (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogY) = N3.frac (15399667391540731432225) (5396880270745272288660769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P00LogY ^ 2) = (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogY) := pow_two q11EdgeS003G030082P00LogY
  have hBridge8 : (q11EdgeS003G030082P00LogY ^ 2) = N3.frac (15399667391540731432225) (5396880270745272288660769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P00LogH3 = N3.frac (2889919771860161606095126391901432007907603390693039) (20184537443134377520370067363113137971209262852253173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P00LogH4 = N3.frac (59504279984721861758158484) (534291146803781956577416131) := rfl
  have hInt19 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (534291146803781956577416131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2883505349019196788624295337587591138744180407464739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15399667391540731432225 : Int) * (59504279984721861758158484 : Int) * (2883505349019196788624295337587591138744180407464739 : Int) = (916346120137831067261579187691552737631854746900 : Int) * 5396880270745272288660769 * 534291146803781956577416131 := rfl
  have hBridge23 : ((q11EdgeS003G030082P00LogY ^ 2) * q11EdgeS003G030082P00LogH4) = N3.frac (916346120137831067261579187691552737631854746900) (2883505349019196788624295337587591138744180407464739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2883505349019196788624295337587591138744180407464739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20184537443134377520370067363113137971209262852253173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2883505349019196788624295337587591138744180407464739 + (916346120137831067261579187691552737631854746900 : Int) * 7) * (20184537443134377520370067363113137971209262852253173 : Int) = (2889919771860161606095126391901432007907603390693039 : Int) * 7 * 2883505349019196788624295337587591138744180407464739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082P00LogY ^ 2) * q11EdgeS003G030082P00LogH4)) = N3.frac (2889919771860161606095126391901432007907603390693039) (20184537443134377520370067363113137971209262852253173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20184537443134377520370067363113137971209262852253173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20184537443134377520370067363113137971209262852253173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2889919771860161606095126391901432007907603390693039 : Int) * 20184537443134377520370067363113137971209262852253173 = (2889919771860161606095126391901432007907603390693039 : Int) * 20184537443134377520370067363113137971209262852253173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082P00LogY ^ 2) * q11EdgeS003G030082P00LogH4)) = q11EdgeS003G030082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P00LogY ^ 2) 3 2 q11EdgeS003G030082P00LogH4 q11EdgeS003G030082P00LogH3 q11EdgeS003G030082P00LogH4_exact hBridge32
theorem q11EdgeS003G030082P00LogH2_exact : hsum (q11EdgeS003G030082P00LogY ^ 2) 2 4 = q11EdgeS003G030082P00LogH2 := by
  have hBridge1 : q11EdgeS003G030082P00LogY = N3.frac (124095396335) (2323118651887) := rfl
  have hInt2 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124095396335 : Int) * (124095396335 : Int) * (5396880270745272288660769 : Int) = (15399667391540731432225 : Int) * 2323118651887 * 2323118651887 := rfl
  have hBridge6 : (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogY) = N3.frac (15399667391540731432225) (5396880270745272288660769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P00LogY ^ 2) = (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogY) := pow_two q11EdgeS003G030082P00LogY
  have hBridge8 : (q11EdgeS003G030082P00LogY ^ 2) = N3.frac (15399667391540731432225) (5396880270745272288660769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P00LogH2 = N3.frac (109156050917345564216993616674276005019595281068925189732816351413659339778912) (544667659504855727071102418491903231523929814543443924626934058012951504350185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P00LogH3 = N3.frac (2889919771860161606095126391901432007907603390693039) (20184537443134377520370067363113137971209262852253173) := rfl
  have hInt19 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20184537443134377520370067363113137971209262852253173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (108933531900971145414220483698380646304785962908688784925386811602590300870037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15399667391540731432225 : Int) * (2889919771860161606095126391901432007907603390693039 : Int) * (108933531900971145414220483698380646304785962908688784925386811602590300870037 : Int) = (44503803274883760554626595179071742961863632047280961485907962213807781775 : Int) * 5396880270745272288660769 * 20184537443134377520370067363113137971209262852253173 := rfl
  have hBridge23 : ((q11EdgeS003G030082P00LogY ^ 2) * q11EdgeS003G030082P00LogH3) = N3.frac (44503803274883760554626595179071742961863632047280961485907962213807781775) (108933531900971145414220483698380646304785962908688784925386811602590300870037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (108933531900971145414220483698380646304785962908688784925386811602590300870037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (544667659504855727071102418491903231523929814543443924626934058012951504350185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 108933531900971145414220483698380646304785962908688784925386811602590300870037 + (44503803274883760554626595179071742961863632047280961485907962213807781775 : Int) * 5) * (544667659504855727071102418491903231523929814543443924626934058012951504350185 : Int) = (109156050917345564216993616674276005019595281068925189732816351413659339778912 : Int) * 5 * 108933531900971145414220483698380646304785962908688784925386811602590300870037 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082P00LogY ^ 2) * q11EdgeS003G030082P00LogH3)) = N3.frac (109156050917345564216993616674276005019595281068925189732816351413659339778912) (544667659504855727071102418491903231523929814543443924626934058012951504350185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (544667659504855727071102418491903231523929814543443924626934058012951504350185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (544667659504855727071102418491903231523929814543443924626934058012951504350185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (109156050917345564216993616674276005019595281068925189732816351413659339778912 : Int) * 544667659504855727071102418491903231523929814543443924626934058012951504350185 = (109156050917345564216993616674276005019595281068925189732816351413659339778912 : Int) * 544667659504855727071102418491903231523929814543443924626934058012951504350185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082P00LogY ^ 2) * q11EdgeS003G030082P00LogH3)) = q11EdgeS003G030082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P00LogY ^ 2) 2 3 q11EdgeS003G030082P00LogH3 q11EdgeS003G030082P00LogH2 q11EdgeS003G030082P00LogH3_exact hBridge32
theorem q11EdgeS003G030082P00LogH1_exact : hsum (q11EdgeS003G030082P00LogY ^ 2) 1 5 = q11EdgeS003G030082P00LogH1 := by
  have hBridge1 : q11EdgeS003G030082P00LogY = N3.frac (124095396335) (2323118651887) := rfl
  have hInt2 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124095396335 : Int) * (124095396335 : Int) * (5396880270745272288660769 : Int) = (15399667391540731432225 : Int) * 2323118651887 * 2323118651887 := rfl
  have hBridge6 : (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogY) = N3.frac (15399667391540731432225) (5396880270745272288660769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P00LogY ^ 2) = (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogY) := pow_two q11EdgeS003G030082P00LogY
  have hBridge8 : (q11EdgeS003G030082P00LogY ^ 2) = N3.frac (15399667391540731432225) (5396880270745272288660769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P00LogH1 = N3.frac (196303269755230878298208286136809912012650952452359486162487920730822091011950694052764716916872273991) (587901229138951911157045161807156751398715670754236176139502247402720993753316857841842856150249478453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P00LogH2 = N3.frac (109156050917345564216993616674276005019595281068925189732816351413659339778912) (544667659504855727071102418491903231523929814543443924626934058012951504350185) := rfl
  have hInt19 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (544667659504855727071102418491903231523929814543443924626934058012951504350185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (587901229138951911157045161807156751398715670754236176139502247402720993753316857841842856150249478453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15399667391540731432225 : Int) * (109156050917345564216993616674276005019595281068925189732816351413659339778912 : Int) * (587901229138951911157045161807156751398715670754236176139502247402720993753316857841842856150249478453 : Int) = (336193375580241245859898867757661546412395534280760782653838263248426427511741438817098200122447840 : Int) * 5396880270745272288660769 * 544667659504855727071102418491903231523929814543443924626934058012951504350185 := rfl
  have hBridge23 : ((q11EdgeS003G030082P00LogY ^ 2) * q11EdgeS003G030082P00LogH2) = N3.frac (336193375580241245859898867757661546412395534280760782653838263248426427511741438817098200122447840) (587901229138951911157045161807156751398715670754236176139502247402720993753316857841842856150249478453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (587901229138951911157045161807156751398715670754236176139502247402720993753316857841842856150249478453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (587901229138951911157045161807156751398715670754236176139502247402720993753316857841842856150249478453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 587901229138951911157045161807156751398715670754236176139502247402720993753316857841842856150249478453 + (336193375580241245859898867757661546412395534280760782653838263248426427511741438817098200122447840 : Int) * 3) * (587901229138951911157045161807156751398715670754236176139502247402720993753316857841842856150249478453 : Int) = (196303269755230878298208286136809912012650952452359486162487920730822091011950694052764716916872273991 : Int) * 3 * 587901229138951911157045161807156751398715670754236176139502247402720993753316857841842856150249478453 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082P00LogY ^ 2) * q11EdgeS003G030082P00LogH2)) = N3.frac (196303269755230878298208286136809912012650952452359486162487920730822091011950694052764716916872273991) (587901229138951911157045161807156751398715670754236176139502247402720993753316857841842856150249478453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (587901229138951911157045161807156751398715670754236176139502247402720993753316857841842856150249478453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (587901229138951911157045161807156751398715670754236176139502247402720993753316857841842856150249478453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (196303269755230878298208286136809912012650952452359486162487920730822091011950694052764716916872273991 : Int) * 587901229138951911157045161807156751398715670754236176139502247402720993753316857841842856150249478453 = (196303269755230878298208286136809912012650952452359486162487920730822091011950694052764716916872273991 : Int) * 587901229138951911157045161807156751398715670754236176139502247402720993753316857841842856150249478453 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082P00LogY ^ 2) * q11EdgeS003G030082P00LogH2)) = q11EdgeS003G030082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P00LogY ^ 2) 1 4 q11EdgeS003G030082P00LogH2 q11EdgeS003G030082P00LogH1 q11EdgeS003G030082P00LogH2_exact hBridge32
theorem q11EdgeS003G030082P00LogH0_exact : hsum (q11EdgeS003G030082P00LogY ^ 2) 0 6 = q11EdgeS003G030082P00LogH0 := by
  have hBridge1 : q11EdgeS003G030082P00LogY = N3.frac (124095396335) (2323118651887) := rfl
  have hInt2 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (124095396335 : Int) * (124095396335 : Int) * (5396880270745272288660769 : Int) = (15399667391540731432225 : Int) * 2323118651887 * 2323118651887 := rfl
  have hBridge6 : (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogY) = N3.frac (15399667391540731432225) (5396880270745272288660769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P00LogY ^ 2) = (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogY) := pow_two q11EdgeS003G030082P00LogY
  have hBridge8 : (q11EdgeS003G030082P00LogY ^ 2) = N3.frac (15399667391540731432225) (5396880270745272288660769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P00LogH0 = N3.frac (3175855549749007605205526177518656470667703928133035294438871238042210447482584901091731941194762298490224412261481754138670332) (3172832544686905152349115773282901706863703008245074425596966682360867406476559690099253201351875960219633785103018208091910357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P00LogH1 = N3.frac (196303269755230878298208286136809912012650952452359486162487920730822091011950694052764716916872273991) (587901229138951911157045161807156751398715670754236176139502247402720993753316857841842856150249478453) := rfl
  have hInt19 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (587901229138951911157045161807156751398715670754236176139502247402720993753316857841842856150249478453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3172832544686905152349115773282901706863703008245074425596966682360867406476559690099253201351875960219633785103018208091910357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15399667391540731432225 : Int) * (196303269755230878298208286136809912012650952452359486162487920730822091011950694052764716916872273991 : Int) * (3172832544686905152349115773282901706863703008245074425596966682360867406476559690099253201351875960219633785103018208091910357 : Int) = (3023005062102452856410404235754763804000919887960868841904555681343041006025210992478739842886338270590627158463546046759975 : Int) * 5396880270745272288660769 * 587901229138951911157045161807156751398715670754236176139502247402720993753316857841842856150249478453 := rfl
  have hBridge23 : ((q11EdgeS003G030082P00LogY ^ 2) * q11EdgeS003G030082P00LogH1) = N3.frac (3023005062102452856410404235754763804000919887960868841904555681343041006025210992478739842886338270590627158463546046759975) (3172832544686905152349115773282901706863703008245074425596966682360867406476559690099253201351875960219633785103018208091910357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3172832544686905152349115773282901706863703008245074425596966682360867406476559690099253201351875960219633785103018208091910357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3172832544686905152349115773282901706863703008245074425596966682360867406476559690099253201351875960219633785103018208091910357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3172832544686905152349115773282901706863703008245074425596966682360867406476559690099253201351875960219633785103018208091910357 + (3023005062102452856410404235754763804000919887960868841904555681343041006025210992478739842886338270590627158463546046759975 : Int) * 1) * (3172832544686905152349115773282901706863703008245074425596966682360867406476559690099253201351875960219633785103018208091910357 : Int) = (3175855549749007605205526177518656470667703928133035294438871238042210447482584901091731941194762298490224412261481754138670332 : Int) * 1 * 3172832544686905152349115773282901706863703008245074425596966682360867406476559690099253201351875960219633785103018208091910357 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082P00LogY ^ 2) * q11EdgeS003G030082P00LogH1)) = N3.frac (3175855549749007605205526177518656470667703928133035294438871238042210447482584901091731941194762298490224412261481754138670332) (3172832544686905152349115773282901706863703008245074425596966682360867406476559690099253201351875960219633785103018208091910357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3172832544686905152349115773282901706863703008245074425596966682360867406476559690099253201351875960219633785103018208091910357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3172832544686905152349115773282901706863703008245074425596966682360867406476559690099253201351875960219633785103018208091910357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3175855549749007605205526177518656470667703928133035294438871238042210447482584901091731941194762298490224412261481754138670332 : Int) * 3172832544686905152349115773282901706863703008245074425596966682360867406476559690099253201351875960219633785103018208091910357 = (3175855549749007605205526177518656470667703928133035294438871238042210447482584901091731941194762298490224412261481754138670332 : Int) * 3172832544686905152349115773282901706863703008245074425596966682360867406476559690099253201351875960219633785103018208091910357 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082P00LogY ^ 2) * q11EdgeS003G030082P00LogH1)) = q11EdgeS003G030082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P00LogY ^ 2) 0 5 q11EdgeS003G030082P00LogH1 q11EdgeS003G030082P00LogH0 q11EdgeS003G030082P00LogH1_exact hBridge32
theorem q11EdgeS003G030082P00LogP0_exact : (q11EdgeS003G030082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G030082P00LogP0 := by
  have hBridge1 : q11EdgeS003G030082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G030082P00LogP1_exact : (q11EdgeS003G030082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G030082P00LogP1 := by
  have hBridge1 : q11EdgeS003G030082P00LogP1 = N3.frac (15399667391540731432225) (5396880270745272288660769) := rfl
  have hBridge2 : q11EdgeS003G030082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082P00LogY = N3.frac (124095396335) (2323118651887) := rfl
  have hInt4 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (124095396335 : Int) * (124095396335 : Int) * (5396880270745272288660769 : Int) = (15399667391540731432225 : Int) * 2323118651887 * 2323118651887 := rfl
  have hBridge8 : (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogY) = N3.frac (15399667391540731432225) (5396880270745272288660769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P00LogY ^ 2) = (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogY) := pow_two q11EdgeS003G030082P00LogY
  have hBridge10 : (q11EdgeS003G030082P00LogY ^ 2) = N3.frac (15399667391540731432225) (5396880270745272288660769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (15399667391540731432225 : Int) * (5396880270745272288660769 : Int) = (15399667391540731432225 : Int) * 1 * 5396880270745272288660769 := rfl
  have hBridge15 : (q11EdgeS003G030082P00LogP0 * (q11EdgeS003G030082P00LogY ^ 2)) = N3.frac (15399667391540731432225) (5396880270745272288660769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15399667391540731432225 : Int) * 5396880270745272288660769 = (15399667391540731432225 : Int) * 5396880270745272288660769 := rfl
  have hBridge19 : (q11EdgeS003G030082P00LogP0 * (q11EdgeS003G030082P00LogY ^ 2)) = q11EdgeS003G030082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P00LogY ^ 2) 0 q11EdgeS003G030082P00LogP0 q11EdgeS003G030082P00LogP1 q11EdgeS003G030082P00LogP0_exact hBridge19
theorem q11EdgeS003G030082P00LogP2_exact : (q11EdgeS003G030082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G030082P00LogP2 := by
  have hBridge1 : q11EdgeS003G030082P00LogP2 = N3.frac (237149755770082915289540508631746099768450625) (29126316656759563521457528662500920593375559671361) := rfl
  have hBridge2 : q11EdgeS003G030082P00LogP1 = N3.frac (15399667391540731432225) (5396880270745272288660769) := rfl
  have hBridge3 : q11EdgeS003G030082P00LogY = N3.frac (124095396335) (2323118651887) := rfl
  have hInt4 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (124095396335 : Int) * (124095396335 : Int) * (5396880270745272288660769 : Int) = (15399667391540731432225 : Int) * 2323118651887 * 2323118651887 := rfl
  have hBridge8 : (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogY) = N3.frac (15399667391540731432225) (5396880270745272288660769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P00LogY ^ 2) = (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogY) := pow_two q11EdgeS003G030082P00LogY
  have hBridge10 : (q11EdgeS003G030082P00LogY ^ 2) = N3.frac (15399667391540731432225) (5396880270745272288660769) := hBridge9.trans hBridge8
  have hInt11 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29126316656759563521457528662500920593375559671361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15399667391540731432225 : Int) * (15399667391540731432225 : Int) * (29126316656759563521457528662500920593375559671361 : Int) = (237149755770082915289540508631746099768450625 : Int) * 5396880270745272288660769 * 5396880270745272288660769 := rfl
  have hBridge15 : (q11EdgeS003G030082P00LogP1 * (q11EdgeS003G030082P00LogY ^ 2)) = N3.frac (237149755770082915289540508631746099768450625) (29126316656759563521457528662500920593375559671361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29126316656759563521457528662500920593375559671361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29126316656759563521457528662500920593375559671361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (237149755770082915289540508631746099768450625 : Int) * 29126316656759563521457528662500920593375559671361 = (237149755770082915289540508631746099768450625 : Int) * 29126316656759563521457528662500920593375559671361 := rfl
  have hBridge19 : (q11EdgeS003G030082P00LogP1 * (q11EdgeS003G030082P00LogY ^ 2)) = q11EdgeS003G030082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P00LogY ^ 2) 1 q11EdgeS003G030082P00LogP1 q11EdgeS003G030082P00LogP2 q11EdgeS003G030082P00LogP1_exact hBridge19
theorem q11EdgeS003G030082P00LogP3_exact : (q11EdgeS003G030082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G030082P00LogP3 := by
  have hBridge1 : q11EdgeS003G030082P00LogP3 = N3.frac (3652027360844394291039918186741371029790240784036421422325446390625) (157191243724345087177807335784099056716862861340099256746589915732453536609) := rfl
  have hBridge2 : q11EdgeS003G030082P00LogP2 = N3.frac (237149755770082915289540508631746099768450625) (29126316656759563521457528662500920593375559671361) := rfl
  have hBridge3 : q11EdgeS003G030082P00LogY = N3.frac (124095396335) (2323118651887) := rfl
  have hInt4 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (124095396335 : Int) * (124095396335 : Int) * (5396880270745272288660769 : Int) = (15399667391540731432225 : Int) * 2323118651887 * 2323118651887 := rfl
  have hBridge8 : (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogY) = N3.frac (15399667391540731432225) (5396880270745272288660769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P00LogY ^ 2) = (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogY) := pow_two q11EdgeS003G030082P00LogY
  have hBridge10 : (q11EdgeS003G030082P00LogY ^ 2) = N3.frac (15399667391540731432225) (5396880270745272288660769) := hBridge9.trans hBridge8
  have hInt11 : (29126316656759563521457528662500920593375559671361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (157191243724345087177807335784099056716862861340099256746589915732453536609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (237149755770082915289540508631746099768450625 : Int) * (15399667391540731432225 : Int) * (157191243724345087177807335784099056716862861340099256746589915732453536609 : Int) = (3652027360844394291039918186741371029790240784036421422325446390625 : Int) * 29126316656759563521457528662500920593375559671361 * 5396880270745272288660769 := rfl
  have hBridge15 : (q11EdgeS003G030082P00LogP2 * (q11EdgeS003G030082P00LogY ^ 2)) = N3.frac (3652027360844394291039918186741371029790240784036421422325446390625) (157191243724345087177807335784099056716862861340099256746589915732453536609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (157191243724345087177807335784099056716862861340099256746589915732453536609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (157191243724345087177807335784099056716862861340099256746589915732453536609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3652027360844394291039918186741371029790240784036421422325446390625 : Int) * 157191243724345087177807335784099056716862861340099256746589915732453536609 = (3652027360844394291039918186741371029790240784036421422325446390625 : Int) * 157191243724345087177807335784099056716862861340099256746589915732453536609 := rfl
  have hBridge19 : (q11EdgeS003G030082P00LogP2 * (q11EdgeS003G030082P00LogY ^ 2)) = q11EdgeS003G030082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P00LogY ^ 2) 2 q11EdgeS003G030082P00LogP2 q11EdgeS003G030082P00LogP3 q11EdgeS003G030082P00LogP2_exact hBridge19
theorem q11EdgeS003G030082P00LogP4_exact : (q11EdgeS003G030082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G030082P00LogP4 := by
  have hBridge1 : q11EdgeS003G030082P00LogP4 = N3.frac (56240006661809974974228267790025568443856347134562552374198637243484170826240113062890625) (848342321989829597629213797701524893793240506138868941038242781244907638893675119540898782323592321) := rfl
  have hBridge2 : q11EdgeS003G030082P00LogP3 = N3.frac (3652027360844394291039918186741371029790240784036421422325446390625) (157191243724345087177807335784099056716862861340099256746589915732453536609) := rfl
  have hBridge3 : q11EdgeS003G030082P00LogY = N3.frac (124095396335) (2323118651887) := rfl
  have hInt4 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (124095396335 : Int) * (124095396335 : Int) * (5396880270745272288660769 : Int) = (15399667391540731432225 : Int) * 2323118651887 * 2323118651887 := rfl
  have hBridge8 : (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogY) = N3.frac (15399667391540731432225) (5396880270745272288660769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P00LogY ^ 2) = (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogY) := pow_two q11EdgeS003G030082P00LogY
  have hBridge10 : (q11EdgeS003G030082P00LogY ^ 2) = N3.frac (15399667391540731432225) (5396880270745272288660769) := hBridge9.trans hBridge8
  have hInt11 : (157191243724345087177807335784099056716862861340099256746589915732453536609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (848342321989829597629213797701524893793240506138868941038242781244907638893675119540898782323592321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3652027360844394291039918186741371029790240784036421422325446390625 : Int) * (15399667391540731432225 : Int) * (848342321989829597629213797701524893793240506138868941038242781244907638893675119540898782323592321 : Int) = (56240006661809974974228267790025568443856347134562552374198637243484170826240113062890625 : Int) * 157191243724345087177807335784099056716862861340099256746589915732453536609 * 5396880270745272288660769 := rfl
  have hBridge15 : (q11EdgeS003G030082P00LogP3 * (q11EdgeS003G030082P00LogY ^ 2)) = N3.frac (56240006661809974974228267790025568443856347134562552374198637243484170826240113062890625) (848342321989829597629213797701524893793240506138868941038242781244907638893675119540898782323592321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (848342321989829597629213797701524893793240506138868941038242781244907638893675119540898782323592321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (848342321989829597629213797701524893793240506138868941038242781244907638893675119540898782323592321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56240006661809974974228267790025568443856347134562552374198637243484170826240113062890625 : Int) * 848342321989829597629213797701524893793240506138868941038242781244907638893675119540898782323592321 = (56240006661809974974228267790025568443856347134562552374198637243484170826240113062890625 : Int) * 848342321989829597629213797701524893793240506138868941038242781244907638893675119540898782323592321 := rfl
  have hBridge19 : (q11EdgeS003G030082P00LogP3 * (q11EdgeS003G030082P00LogY ^ 2)) = q11EdgeS003G030082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P00LogY ^ 2) 3 q11EdgeS003G030082P00LogP3 q11EdgeS003G030082P00LogP4 q11EdgeS003G030082P00LogP3_exact hBridge19
theorem q11EdgeS003G030082P00LogP5_exact : (q11EdgeS003G030082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G030082P00LogP5 := by
  have hBridge1 : q11EdgeS003G030082P00LogP5 = N3.frac (866077396689908575999733169855078240127274564450515433934905167459273315950835818010739267960352154154775390625) (4578401940385144519984294045141272304276627717525359921496344418991150658696334329147551517102274112871044422948078222354849) := rfl
  have hBridge2 : q11EdgeS003G030082P00LogP4 = N3.frac (56240006661809974974228267790025568443856347134562552374198637243484170826240113062890625) (848342321989829597629213797701524893793240506138868941038242781244907638893675119540898782323592321) := rfl
  have hBridge3 : q11EdgeS003G030082P00LogY = N3.frac (124095396335) (2323118651887) := rfl
  have hInt4 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (124095396335 : Int) * (124095396335 : Int) * (5396880270745272288660769 : Int) = (15399667391540731432225 : Int) * 2323118651887 * 2323118651887 := rfl
  have hBridge8 : (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogY) = N3.frac (15399667391540731432225) (5396880270745272288660769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P00LogY ^ 2) = (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogY) := pow_two q11EdgeS003G030082P00LogY
  have hBridge10 : (q11EdgeS003G030082P00LogY ^ 2) = N3.frac (15399667391540731432225) (5396880270745272288660769) := hBridge9.trans hBridge8
  have hInt11 : (848342321989829597629213797701524893793240506138868941038242781244907638893675119540898782323592321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4578401940385144519984294045141272304276627717525359921496344418991150658696334329147551517102274112871044422948078222354849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56240006661809974974228267790025568443856347134562552374198637243484170826240113062890625 : Int) * (15399667391540731432225 : Int) * (4578401940385144519984294045141272304276627717525359921496344418991150658696334329147551517102274112871044422948078222354849 : Int) = (866077396689908575999733169855078240127274564450515433934905167459273315950835818010739267960352154154775390625 : Int) * 848342321989829597629213797701524893793240506138868941038242781244907638893675119540898782323592321 * 5396880270745272288660769 := rfl
  have hBridge15 : (q11EdgeS003G030082P00LogP4 * (q11EdgeS003G030082P00LogY ^ 2)) = N3.frac (866077396689908575999733169855078240127274564450515433934905167459273315950835818010739267960352154154775390625) (4578401940385144519984294045141272304276627717525359921496344418991150658696334329147551517102274112871044422948078222354849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4578401940385144519984294045141272304276627717525359921496344418991150658696334329147551517102274112871044422948078222354849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4578401940385144519984294045141272304276627717525359921496344418991150658696334329147551517102274112871044422948078222354849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (866077396689908575999733169855078240127274564450515433934905167459273315950835818010739267960352154154775390625 : Int) * 4578401940385144519984294045141272304276627717525359921496344418991150658696334329147551517102274112871044422948078222354849 = (866077396689908575999733169855078240127274564450515433934905167459273315950835818010739267960352154154775390625 : Int) * 4578401940385144519984294045141272304276627717525359921496344418991150658696334329147551517102274112871044422948078222354849 := rfl
  have hBridge19 : (q11EdgeS003G030082P00LogP4 * (q11EdgeS003G030082P00LogY ^ 2)) = q11EdgeS003G030082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P00LogY ^ 2) 4 q11EdgeS003G030082P00LogP4 q11EdgeS003G030082P00LogP5 q11EdgeS003G030082P00LogP4_exact hBridge19
theorem q11EdgeS003G030082P00LogP6_exact : (q11EdgeS003G030082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G030082P00LogP6 := by
  have hBridge1 : q11EdgeS003G030082P00LogP6 = N3.frac (13337303844356071707724169859022958548395233452345784002630714204731054242824332830306612382171022644009149024768575290670840087890625) (24709087103606458753521599571467129968060682036200976068161275778976549833260534170851794513750689678970674127008744681971398621213579761031703218881) := rfl
  have hBridge2 : q11EdgeS003G030082P00LogP5 = N3.frac (866077396689908575999733169855078240127274564450515433934905167459273315950835818010739267960352154154775390625) (4578401940385144519984294045141272304276627717525359921496344418991150658696334329147551517102274112871044422948078222354849) := rfl
  have hBridge3 : q11EdgeS003G030082P00LogY = N3.frac (124095396335) (2323118651887) := rfl
  have hInt4 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (124095396335 : Int) * (124095396335 : Int) * (5396880270745272288660769 : Int) = (15399667391540731432225 : Int) * 2323118651887 * 2323118651887 := rfl
  have hBridge8 : (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogY) = N3.frac (15399667391540731432225) (5396880270745272288660769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P00LogY ^ 2) = (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogY) := pow_two q11EdgeS003G030082P00LogY
  have hBridge10 : (q11EdgeS003G030082P00LogY ^ 2) = N3.frac (15399667391540731432225) (5396880270745272288660769) := hBridge9.trans hBridge8
  have hInt11 : (4578401940385144519984294045141272304276627717525359921496344418991150658696334329147551517102274112871044422948078222354849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24709087103606458753521599571467129968060682036200976068161275778976549833260534170851794513750689678970674127008744681971398621213579761031703218881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (866077396689908575999733169855078240127274564450515433934905167459273315950835818010739267960352154154775390625 : Int) * (15399667391540731432225 : Int) * (24709087103606458753521599571467129968060682036200976068161275778976549833260534170851794513750689678970674127008744681971398621213579761031703218881 : Int) = (13337303844356071707724169859022958548395233452345784002630714204731054242824332830306612382171022644009149024768575290670840087890625 : Int) * 4578401940385144519984294045141272304276627717525359921496344418991150658696334329147551517102274112871044422948078222354849 * 5396880270745272288660769 := rfl
  have hBridge15 : (q11EdgeS003G030082P00LogP5 * (q11EdgeS003G030082P00LogY ^ 2)) = N3.frac (13337303844356071707724169859022958548395233452345784002630714204731054242824332830306612382171022644009149024768575290670840087890625) (24709087103606458753521599571467129968060682036200976068161275778976549833260534170851794513750689678970674127008744681971398621213579761031703218881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24709087103606458753521599571467129968060682036200976068161275778976549833260534170851794513750689678970674127008744681971398621213579761031703218881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24709087103606458753521599571467129968060682036200976068161275778976549833260534170851794513750689678970674127008744681971398621213579761031703218881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13337303844356071707724169859022958548395233452345784002630714204731054242824332830306612382171022644009149024768575290670840087890625 : Int) * 24709087103606458753521599571467129968060682036200976068161275778976549833260534170851794513750689678970674127008744681971398621213579761031703218881 = (13337303844356071707724169859022958548395233452345784002630714204731054242824332830306612382171022644009149024768575290670840087890625 : Int) * 24709087103606458753521599571467129968060682036200976068161275778976549833260534170851794513750689678970674127008744681971398621213579761031703218881 := rfl
  have hBridge19 : (q11EdgeS003G030082P00LogP5 * (q11EdgeS003G030082P00LogY ^ 2)) = q11EdgeS003G030082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P00LogY ^ 2) 5 q11EdgeS003G030082P00LogP5 q11EdgeS003G030082P00LogP6 q11EdgeS003G030082P00LogP5_exact hBridge19
def q11EdgeS003G030082P00LogPositive : QI := ⟨((820912604299 : Rat) / 549755813888), ((205228151075 : Rat) / 137438953472)⟩
theorem q11EdgeS003G030082P00LogPositive_exact : logPos q11EdgeS003G030082P00LogArgument q11EdgeS003G030082P00LogK = q11EdgeS003G030082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G030082P00LogArgument q11EdgeS003G030082P00LogK q11EdgeS003G030082P00LogDown q11EdgeS003G030082P00LogUp q11EdgeS003G030082P00LogY q11EdgeS003G030082P00LogH0 q11EdgeS003G030082P00LogP6 q11EdgeS003G030082P00LogPositive
    q11EdgeS003G030082P00LogDown_exact q11EdgeS003G030082P00LogUp_exact q11EdgeS003G030082P00LogY_exact q11EdgeS003G030082P00LogH0_exact q11EdgeS003G030082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P00LogDown = N3.frac (1223607024111) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G030082P00LogUp = N3.frac (76475439007) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G030082P00LogY = N3.frac (124095396335) (2323118651887) := rfl
  have hBridge7 : q11EdgeS003G030082P00LogH0 = N3.frac (3175855549749007605205526177518656470667703928133035294438871238042210447482584901091731941194762298490224412261481754138670332) (3172832544686905152349115773282901706863703008245074425596966682360867406476559690099253201351875960219633785103018208091910357) := rfl
  have hBridge8 : q11EdgeS003G030082P00LogP6 = N3.frac (13337303844356071707724169859022958548395233452345784002630714204731054242824332830306612382171022644009149024768575290670840087890625) (24709087103606458753521599571467129968060682036200976068161275778976549833260534170851794513750689678970674127008744681971398621213579761031703218881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1223607024111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1223607024110 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G030082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2323118651887 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2323118651886 rfl
  have hInt15 : (0 : Int) * 2323118651887 ≤ (124095396335 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124095396335 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G030082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3172832544686905152349115773282901706863703008245074425596966682360867406476559690099253201351875960219633785103018208091910357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7370866463876242782027512186405462145516736987367043745300806124322633231777783399929063598350039046623879279277362722997293223144292893659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (124095396335 : Int) * (3175855549749007605205526177518656470667703928133035294438871238042210447482584901091731941194762298490224412261481754138670332 : Int) * (7370866463876242782027512186405462145516736987367043745300806124322633231777783399929063598350039046623879279277362722997293223144292893659 : Int) = (394109053148812408540908980131395241584221021046105371469935147714880234939829076311265249434142940857259970562681011934209321399446033220 : Int) * 2323118651887 * 3172832544686905152349115773282901706863703008245074425596966682360867406476559690099253201351875960219633785103018208091910357 := rfl
  have hBridge21 : (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogH0) = N3.frac (394109053148812408540908980131395241584221021046105371469935147714880234939829076311265249434142940857259970562681011934209321399446033220) (7370866463876242782027512186405462145516736987367043745300806124322633231777783399929063598350039046623879279277362722997293223144292893659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (7370866463876242782027512186405462145516736987367043745300806124322633231777783399929063598350039046623879279277362722997293223144292893659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7370866463876242782027512186405462145516736987367043745300806124322633231777783399929063598350039046623879279277362722997293223144292893659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (394109053148812408540908980131395241584221021046105371469935147714880234939829076311265249434142940857259970562681011934209321399446033220 : Int) * (7370866463876242782027512186405462145516736987367043745300806124322633231777783399929063598350039046623879279277362722997293223144292893659 : Int) = (788218106297624817081817960262790483168442042092210742939870295429760469879658152622530498868285881714519941125362023868418642798892066440 : Int) * 1 * 7370866463876242782027512186405462145516736987367043745300806124322633231777783399929063598350039046623879279277362722997293223144292893659 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogH0)) = N3.frac (788218106297624817081817960262790483168442042092210742939870295429760469879658152622530498868285881714519941125362023868418642798892066440) (7370866463876242782027512186405462145516736987367043745300806124322633231777783399929063598350039046623879279277362722997293223144292893659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (24709087103606458753521599571467129968060682036200976068161275778976549833260534170851794513750689678970674127008744681971398621213579761031703218881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (57402141121488693955267168810202555882134149019748969654460372810554028225230686776630718201259244891026837291744145561441576118405581974345317998114307204678447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (124095396335 : Int) * (13337303844356071707724169859022958548395233452345784002630714204731054242824332830306612382171022644009149024768575290670840087890625 : Int) * (57402141121488693955267168810202555882134149019748969654460372810554028225230686776630718201259244891026837291744145561441576118405581974345317998114307204678447 : Int) = (1655098006605685871433711139514315116927382773493700401272761161880214508345668912358851363136731542760574961594735082349085728734193343505859375 : Int) * 2323118651887 * 24709087103606458753521599571467129968060682036200976068161275778976549833260534170851794513750689678970674127008744681971398621213579761031703218881 := rfl
  have hBridge31 : (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogP6) = N3.frac (1655098006605685871433711139514315116927382773493700401272761161880214508345668912358851363136731542760574961594735082349085728734193343505859375) (57402141121488693955267168810202555882134149019748969654460372810554028225230686776630718201259244891026837291744145561441576118405581974345317998114307204678447) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2323118651887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (124095396335 : Int) * (124095396335 : Int) * (5396880270745272288660769 : Int) = (15399667391540731432225 : Int) * 2323118651887 * 2323118651887 := rfl
  have hBridge36 : (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogY) = N3.frac (15399667391540731432225) (5396880270745272288660769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G030082P00LogY ^ 2) = (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogY) := pow_two q11EdgeS003G030082P00LogY
  have hBridge38 : (q11EdgeS003G030082P00LogY ^ 2) = N3.frac (15399667391540731432225) (5396880270745272288660769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5396880270745272288660769 - (15399667391540731432225 : Int) * 1) * (5396880270745272288660769 : Int) = (5381480603353731557228544 : Int) * 1 * 5396880270745272288660769 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G030082P00LogY ^ 2)) = N3.frac (5381480603353731557228544) (5396880270745272288660769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (57402141121488693955267168810202555882134149019748969654460372810554028225230686776630718201259244891026837291744145561441576118405581974345317998114307204678447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5396880270745272288660769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (57238347626638540831732191577494733567472521807411901647149453695323284964117103364137859191721790792566794851427300267699311282420087593289643203037983798198272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5381480603353731557228544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1655098006605685871433711139514315116927382773493700401272761161880214508345668912358851363136731542760574961594735082349085728734193343505859375 : Int) * 5396880270745272288660769 * (57238347626638540831732191577494733567472521807411901647149453695323284964117103364137859191721790792566794851427300267699311282420087593289643203037983798198272 : Int) = (1655098006605685871433711139514315116927382773493700401272761161880214508345668912358851363136731542760574961594735082349085728734193343505859375 : Int) * 57402141121488693955267168810202555882134149019748969654460372810554028225230686776630718201259244891026837291744145561441576118405581974345317998114307204678447 * (5381480603353731557228544 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogP6) / ((1 : Rat) - (q11EdgeS003G030082P00LogY ^ 2))) = N3.frac (1655098006605685871433711139514315116927382773493700401272761161880214508345668912358851363136731542760574961594735082349085728734193343505859375) (57238347626638540831732191577494733567472521807411901647149453695323284964117103364137859191721790792566794851427300267699311282420087593289643203037983798198272) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (57238347626638540831732191577494733567472521807411901647149453695323284964117103364137859191721790792566794851427300267699311282420087593289643203037983798198272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (28619173813319270415866095788747366783736260903705950823574726847661642482058551682068929595860895396283397425713650133849655641210043796644821601518991899099136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1655098006605685871433711139514315116927382773493700401272761161880214508345668912358851363136731542760574961594735082349085728734193343505859375 : Int) * (28619173813319270415866095788747366783736260903705950823574726847661642482058551682068929595860895396283397425713650133849655641210043796644821601518991899099136 : Int) = (1655098006605685871433711139514315116927382773493700401272761161880214508345668912358851363136731542760574961594735082349085728734193343505859375 : Int) * 1 * 57238347626638540831732191577494733567472521807411901647149453695323284964117103364137859191721790792566794851427300267699311282420087593289643203037983798198272 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogP6) / ((1 : Rat) - (q11EdgeS003G030082P00LogY ^ 2)))) = N3.frac (1655098006605685871433711139514315116927382773493700401272761161880214508345668912358851363136731542760574961594735082349085728734193343505859375) (28619173813319270415866095788747366783736260903705950823574726847661642482058551682068929595860895396283397425713650133849655641210043796644821601518991899099136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G030082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G030082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G030082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G030082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((76475439007 : Int) * 1099511627776 - (1223607024111 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G030082P00LogUp - q11EdgeS003G030082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1223607024111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1223607024111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1223607024111 : Int) = (1 : Int) * 1099511627776 * (1223607024111 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G030082P00LogUp - q11EdgeS003G030082P00LogDown) / q11EdgeS003G030082P00LogDown) = N3.frac (1) (1223607024111) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (7370866463876242782027512186405462145516736987367043745300806124322633231777783399929063598350039046623879279277362722997293223144292893659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (28619173813319270415866095788747366783736260903705950823574726847661642482058551682068929595860895396283397425713650133849655641210043796644821601518991899099136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6611029150876751466065068127200641727043076268756074640245761901809839413355525438557922736643866836541464805339853180919270453119520117024953789950887128691900416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((788218106297624817081817960262790483168442042092210742939870295429760469879658152622530498868285881714519941125362023868418642798892066440 : Int) * 28619173813319270415866095788747366783736260903705950823574726847661642482058551682068929595860895396283397425713650133849655641210043796644821601518991899099136 - (1655098006605685871433711139514315116927382773493700401272761161880214508345668912358851363136731542760574961594735082349085728734193343505859375 : Int) * 7370866463876242782027512186405462145516736987367043745300806124322633231777783399929063598350039046623879279277362722997293223144292893659) * (6611029150876751466065068127200641727043076268756074640245761901809839413355525438557922736643866836541464805339853180919270453119520117024953789950887128691900416 : Int) = (706963408375479237051297018747414998394966245849074012360898798277091440426907433096322525186928222402513542051044658912701177753200129605448339427437422731894935 : Int) * 7370866463876242782027512186405462145516736987367043745300806124322633231777783399929063598350039046623879279277362722997293223144292893659 * 28619173813319270415866095788747366783736260903705950823574726847661642482058551682068929595860895396283397425713650133849655641210043796644821601518991899099136 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogP6) / ((1 : Rat) - (q11EdgeS003G030082P00LogY ^ 2))))) = N3.frac (706963408375479237051297018747414998394966245849074012360898798277091440426907433096322525186928222402513542051044658912701177753200129605448339427437422731894935) (6611029150876751466065068127200641727043076268756074640245761901809839413355525438557922736643866836541464805339853180919270453119520117024953789950887128691900416) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G030082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6611029150876751466065068127200641727043076268756074640245761901809839413355525438557922736643866836541464805339853180919270453119520117024953789950887128691900416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3152384353102088673622640670395203460237062582376515693781739188103599268605959624556504600831921976347668078107763853511462427673111017715908904052203716608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((706963408375479237051297018747414998394966245849074012360898798277091440426907433096322525186928222402513542051044658912701177753200129605448339427437422731894935 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 6611029150876751466065068127200641727043076268756074640245761901809839413355525438557922736643866836541464805339853180919270453119520117024953789950887128691900416) * (3152384353102088673622640670395203460237062582376515693781739188103599268605959624556504600831921976347668078107763853511462427673111017715908904052203716608000000000000000000000 : Int) = (4707239075391358555070882372616125635555524085071400498135055382213814654222022451695718887401555769245456193770071006775867914528761111490017284067709219495021484565978772066947 : Int) * 6611029150876751466065068127200641727043076268756074640245761901809839413355525438557922736643866836541464805339853180919270453119520117024953789950887128691900416 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogP6) / ((1 : Rat) - (q11EdgeS003G030082P00LogY ^ 2))))) + ((q11EdgeS003G030082P00LogK : Rat) * L2.lo)) = N3.frac (4707239075391358555070882372616125635555524085071400498135055382213814654222022451695718887401555769245456193770071006775867914528761111490017284067709219495021484565978772066947) (3152384353102088673622640670395203460237062582376515693781739188103599268605959624556504600831921976347668078107763853511462427673111017715908904052203716608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (7370866463876242782027512186405462145516736987367043745300806124322633231777783399929063598350039046623879279277362722997293223144292893659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (28619173813319270415866095788747366783736260903705950823574726847661642482058551682068929595860895396283397425713650133849655641210043796644821601518991899099136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6611029150876751466065068127200641727043076268756074640245761901809839413355525438557922736643866836541464805339853180919270453119520117024953789950887128691900416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((788218106297624817081817960262790483168442042092210742939870295429760469879658152622530498868285881714519941125362023868418642798892066440 : Int) * 28619173813319270415866095788747366783736260903705950823574726847661642482058551682068929595860895396283397425713650133849655641210043796644821601518991899099136 + (1655098006605685871433711139514315116927382773493700401272761161880214508345668912358851363136731542760574961594735082349085728734193343505859375 : Int) * 7370866463876242782027512186405462145516736987367043745300806124322633231777783399929063598350039046623879279277362722997293223144292893659) * (6611029150876751466065068127200641727043076268756074640245761901809839413355525438557922736643866836541464805339853180919270453119520117024953789950887128691900416 : Int) = (706963408375480001706576070574287600769512701462658032811740152366676828442564221755425380885965732191843311221017414298333434520808174883055014624762122438926185 : Int) * 7370866463876242782027512186405462145516736987367043745300806124322633231777783399929063598350039046623879279277362722997293223144292893659 * 28619173813319270415866095788747366783736260903705950823574726847661642482058551682068929595860895396283397425713650133849655641210043796644821601518991899099136 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogP6) / ((1 : Rat) - (q11EdgeS003G030082P00LogY ^ 2))))) = N3.frac (706963408375480001706576070574287600769512701462658032811740152366676828442564221755425380885965732191843311221017414298333434520808174883055014624762122438926185) (6611029150876751466065068127200641727043076268756074640245761901809839413355525438557922736643866836541464805339853180919270453119520117024953789950887128691900416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6611029150876751466065068127200641727043076268756074640245761901809839413355525438557922736643866836541464805339853180919270453119520117024953789950887128691900416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1223607024111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6611029150876751466065068127200641727043076268756074640245761901809839413355525438557922736643866836541464805339853180919270453119520117024953789950887128691900416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((706963408375480001706576070574287600769512701462658032811740152366676828442564221755425380885965732191843311221017414298333434520808174883055014624762122438926185 : Int) * 1223607024111 + (1 : Int) * 6611029150876751466065068127200641727043076268756074640245761901809839413355525438557922736643866836541464805339853180919270453119520117024953789950887128691900416) * (6611029150876751466065068127200641727043076268756074640245761901809839413355525438557922736643866836541464805339853180919270453119520117024953789950887128691900416 : Int) = (706963408380882903962453468443542294557306265743961137388828155444525287704243533948805795630211836405145497421008468074060081715842266657335918009049800011374441 : Int) * 6611029150876751466065068127200641727043076268756074640245761901809839413355525438557922736643866836541464805339853180919270453119520117024953789950887128691900416 * 1223607024111 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogP6) / ((1 : Rat) - (q11EdgeS003G030082P00LogY ^ 2))))) + ((q11EdgeS003G030082P00LogUp - q11EdgeS003G030082P00LogDown) / q11EdgeS003G030082P00LogDown)) = N3.frac (706963408380882903962453468443542294557306265743961137388828155444525287704243533948805795630211836405145497421008468074060081715842266657335918009049800011374441) (6611029150876751466065068127200641727043076268756074640245761901809839413355525438557922736643866836541464805339853180919270453119520117024953789950887128691900416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G030082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6611029150876751466065068127200641727043076268756074640245761901809839413355525438557922736643866836541464805339853180919270453119520117024953789950887128691900416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3152384353102088673622640670395203460237062582376515693781739188103599268605959624556504600831921976347668078107763853511462427673111017715908904052203716608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((706963408380882903962453468443542294557306265743961137388828155444525287704243533948805795630211836405145497421008468074060081715842266657335918009049800011374441 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 6611029150876751466065068127200641727043076268756074640245761901809839413355525438557922736643866836541464805339853180919270453119520117024953789950887128691900416) * (3152384353102088673622640670395203460237062582376515693781739188103599268605959624556504600831921976347668078107763853511462427673111017715908904052203716608000000000000000000000 : Int) = (4707239075393935224250979241130129770255569745161507657025786959946351922172951914441434481345149111492345213184615847986443892604418881367320464518077822969414095869261402156413 : Int) * 6611029150876751466065068127200641727043076268756074640245761901809839413355525438557922736643866836541464805339853180919270453119520117024953789950887128691900416 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogP6) / ((1 : Rat) - (q11EdgeS003G030082P00LogY ^ 2))))) + ((q11EdgeS003G030082P00LogUp - q11EdgeS003G030082P00LogDown) / q11EdgeS003G030082P00LogDown)) + ((q11EdgeS003G030082P00LogK : Rat) * L2.hi)) = N3.frac (4707239075393935224250979241130129770255569745161507657025786959946351922172951914441434481345149111492345213184615847986443892604418881367320464518077822969414095869261402156413) (3152384353102088673622640670395203460237062582376515693781739188103599268605959624556504600831921976347668078107763853511462427673111017715908904052203716608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3152384353102088673622640670395203460237062582376515693781739188103599268605959624556504600831921976347668078107763853511462427673111017715908904052203716608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1641825208598 : Int) * 3152384353102088673622640670395203460237062582376515693781739188103599268605959624556504600831921976347668078107763853511462427673111017715908904052203716608000000000000000000000 ≤ (4707239075391358555070882372616125635555524085071400498135055382213814654222022451695718887401555769245456193770071006775867914528761111490017284067709219495021484565978772066947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1437804170064057568577780933810155964525225368867361594398159724438603517329275838775219643644814393686897016456541200243585246001710880986620024893068227647380545990576016719872 rfl
  have hInt114 : (4707239075391358555070882372616125635555524085071400498135055382213814654222022451695718887401555769245456193770071006775867914528761111490017284067709219495021484565978772066947 : Int) * 1099511627776 < ((1641825208598 : Int)+1) * 3152384353102088673622640670395203460237062582376515693781739188103599268605959624556504600831921976347668078107763853511462427673111017715908904052203716608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1714580183038031105044859736585047495711837213509154099383579463664995751276683785781284957187107582660771061651222653267877181671400136729288879159135488960619454009423983280127 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogP6) / ((1 : Rat) - (q11EdgeS003G030082P00LogY ^ 2))))) + ((q11EdgeS003G030082P00LogK : Rat) * L2.lo))) = N3.frac (1641825208598) 1099511627776 := root129_rdn_cert (1641825208598 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3152384353102088673622640670395203460237062582376515693781739188103599268605959624556504600831921976347668078107763853511462427673111017715908904052203716608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1641825208600 : Int)-1) * 3152384353102088673622640670395203460237062582376515693781739188103599268605959624556504600831921976347668078107763853511462427673111017715908904052203716608000000000000000000000 < (4707239075393935224250979241130129770255569745161507657025786959946351922172951914441434481345149111492345213184615847986443892604418881367320464518077822969414095869261402156413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1118497541410528096148068659056521731486283892709793452803147179645333924422219281085677903286107425845893827932617387221885458024239597317355106174173698018921967845814187327487 rfl
  have hInt118 : (4707239075393935224250979241130129770255569745161507657025786959946351922172951914441434481345149111492345213184615847986443892604418881367320464518077822969414095869261402156413 : Int) * 1099511627776 ≤ (1641825208600 : Int) * 3152384353102088673622640670395203460237062582376515693781739188103599268605959624556504600831921976347668078107763853511462427673111017715908904052203716608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2033886811691560577474572011338681728750778689666722240978592008458265344183740343470826697545814550501774250175146466289576969648871420398553797878030018589078032154185812672512 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogP6) / ((1 : Rat) - (q11EdgeS003G030082P00LogY ^ 2))))) + ((q11EdgeS003G030082P00LogUp - q11EdgeS003G030082P00LogDown) / q11EdgeS003G030082P00LogDown)) + ((q11EdgeS003G030082P00LogK : Rat) * L2.hi))) = N3.frac (1641825208600) 1099511627776 := root129_rup_cert (1641825208600 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G030082P00LogPositive.lo = N3.frac (820912604299) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G030082P00LogPositive.hi = N3.frac (205228151075) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1641825208598 : Int) * 549755813888 = (820912604299 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogP6) / ((1 : Rat) - (q11EdgeS003G030082P00LogY ^ 2))))) + ((q11EdgeS003G030082P00LogK : Rat) * L2.lo))) = q11EdgeS003G030082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1641825208600 : Int) * 137438953472 = (205228151075 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082P00LogY * q11EdgeS003G030082P00LogP6) / ((1 : Rat) - (q11EdgeS003G030082P00LogY ^ 2))))) + ((q11EdgeS003G030082P00LogUp - q11EdgeS003G030082P00LogDown) / q11EdgeS003G030082P00LogDown)) + ((q11EdgeS003G030082P00LogK : Rat) * L2.hi))) = q11EdgeS003G030082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G030082P00LogValue : QI := ⟨((820912604299 : Rat) / 549755813888), ((205228151075 : Rat) / 137438953472)⟩
theorem q11EdgeS003G030082P00LogValue_exact : logI q11EdgeS003G030082P00LogArgument = q11EdgeS003G030082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G030082P00LogArgument q11EdgeS003G030082P00LogK q11EdgeS003G030082P00LogPositive q11EdgeS003G030082P00LogValue q11EdgeS003G030082P00LogK_exact q11EdgeS003G030082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P00LogArgument = N3.frac (444838666520807778627363336231545361) (99931039272867182911115034025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99931039272867182911115034025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99931039272867182911115034024999999 rfl
  have hInt7 : (0 : Int) * 99931039272867182911115034025000000 < (444838666520807778627363336231545361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 444838666520807778627363336231545360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G030082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082P00LogPositive.lo = N3.frac (820912604299) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G030082P00LogPositive.hi = N3.frac (205228151075) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G030082P00LogValue.lo = N3.frac (820912604299) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G030082P00LogValue.hi = N3.frac (205228151075) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (820912604299 : Int) * 549755813888 = (820912604299 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G030082P00LogPositive.lo = q11EdgeS003G030082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (205228151075 : Int) * 137438953472 = (205228151075 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G030082P00LogPositive.hi = q11EdgeS003G030082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G030082P00AtanMagnitude : Rat := ((217900564770022077 : Rat) / 44111930078125000)
def q11EdgeS003G030082P00AtanReduced : Rat := ((44111930078125000 : Rat) / 217900564770022077)
def q11EdgeS003G030082P00AtanRatio : Rat := ((-41452844457522077 : Rat) / 915714189158213308)
def q11EdgeS003G030082P00AtanDown : Rat := ((-12443261507 : Rat) / 274877906944)
def q11EdgeS003G030082P00AtanUp : Rat := ((-49773046027 : Rat) / 1099511627776)
def q11EdgeS003G030082P00AtanIndex : Nat := 1
theorem q11EdgeS003G030082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G030082P00AtanArgument = q11EdgeS003G030082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G030082P00AtanArgument = N3.frac (217900564770022077) (44111930078125000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (44111930078125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44111930078124999 rfl
  have hInt5 : (0 : Int) * 44111930078125000 ≤ (217900564770022077 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217900564770022077 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G030082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G030082P00AtanMagnitude = N3.frac (217900564770022077) (44111930078125000) := rfl
  have hInt8 : (44111930078125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44111930078125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (217900564770022077 : Int) * 44111930078125000 = (217900564770022077 : Int) * 44111930078125000 := rfl
  have hBridge11 : q11EdgeS003G030082P00AtanArgument = q11EdgeS003G030082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G030082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G030082P00AtanMagnitude = q11EdgeS003G030082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G030082P00AtanMagnitude = N3.frac (217900564770022077) (44111930078125000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (44111930078125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44111930078124999 rfl
  have hInt5 : (1 : Int) * 44111930078125000 < (217900564770022077 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173788634691897076 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G030082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (44111930078125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (217900564770022077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (217900564770022077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 44111930078125000 * (217900564770022077 : Int) = (44111930078125000 : Int) * 1 * (217900564770022077 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G030082P00AtanMagnitude) = N3.frac (44111930078125000) (217900564770022077) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G030082P00AtanReduced = N3.frac (44111930078125000) (217900564770022077) := rfl
  have hInt14 : (217900564770022077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (217900564770022077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (44111930078125000 : Int) * 217900564770022077 = (44111930078125000 : Int) * 217900564770022077 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G030082P00AtanMagnitude) = q11EdgeS003G030082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G030082P00AtanIndex_exact : atIdx q11EdgeS003G030082P00AtanReduced = q11EdgeS003G030082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G030082P00AtanReduced = N3.frac (44111930078125000) (217900564770022077) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (217900564770022077 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217900564770022076 rfl
  have hInt12 : (1 : Int) * 217900564770022077 ≤ (44111930078125000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134994875854977923 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G030082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (217900564770022077 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217900564770022076 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (44111930078125000 : Int) * 8 < (3 : Int) * 217900564770022077 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 300806253685066230 rfl
  have hBridge25 : q11EdgeS003G030082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G030082P00AtanIndex]
theorem q11EdgeS003G030082P00AtanRatio_exact : (q11EdgeS003G030082P00AtanReduced - (q11EdgeS003G030082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G030082P00AtanReduced * ((q11EdgeS003G030082P00AtanIndex : Rat) / 4)) = q11EdgeS003G030082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G030082P00AtanReduced = N3.frac (44111930078125000) (217900564770022077) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G030082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G030082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G030082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G030082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (217900564770022077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (871602259080088308 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((44111930078125000 : Int) * 4 - (1 : Int) * 217900564770022077) * (871602259080088308 : Int) = (-41452844457522077 : Int) * 217900564770022077 * 4 := rfl
  have hBridge16 : (q11EdgeS003G030082P00AtanReduced - ((q11EdgeS003G030082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-41452844457522077) (871602259080088308) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (217900564770022077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (217900564770022077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44111930078125000 : Int) * (1 : Int) * (217900564770022077 : Int) = (11027982519531250 : Int) * 217900564770022077 * 4 := rfl
  have hBridge22 : (q11EdgeS003G030082P00AtanReduced * ((q11EdgeS003G030082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (11027982519531250) (217900564770022077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (217900564770022077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (217900564770022077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 217900564770022077 + (11027982519531250 : Int) * 1) * (217900564770022077 : Int) = (228928547289553327 : Int) * 1 * 217900564770022077 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G030082P00AtanReduced * ((q11EdgeS003G030082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (228928547289553327) (217900564770022077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (871602259080088308 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (217900564770022077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (915714189158213308 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (228928547289553327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-41452844457522077 : Int) * 217900564770022077 * (915714189158213308 : Int) = (-41452844457522077 : Int) * 871602259080088308 * (228928547289553327 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G030082P00AtanReduced - ((q11EdgeS003G030082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082P00AtanReduced * ((q11EdgeS003G030082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-41452844457522077) (915714189158213308) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G030082P00AtanRatio = N3.frac (-41452844457522077) (915714189158213308) := rfl
  have hInt35 : (915714189158213308 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (915714189158213308 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-41452844457522077 : Int) * 915714189158213308 = (-41452844457522077 : Int) * 915714189158213308 := rfl
  have hBridge38 : ((q11EdgeS003G030082P00AtanReduced - ((q11EdgeS003G030082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082P00AtanReduced * ((q11EdgeS003G030082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G030082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G030082P00AtanDown_exact : rdn q11EdgeS003G030082P00AtanRatio = q11EdgeS003G030082P00AtanDown := by
  have hBridge1 : q11EdgeS003G030082P00AtanRatio = N3.frac (-41452844457522077) (915714189158213308) := rfl
  have hInt2 : 0 < (915714189158213308 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-49773046028 : Int) * 915714189158213308 ≤ (-41452844457522077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29010983599729872 rfl
  have hInt4 : (-41452844457522077 : Int) * 1099511627776 < ((-49773046028 : Int)+1) * 915714189158213308 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 886703205558483435 rfl
  have hBridge5 : (rdn q11EdgeS003G030082P00AtanRatio) = N3.frac (-49773046028) 1099511627776 := root129_rdn_cert (-49773046028 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082P00AtanDown = N3.frac (-12443261507) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-49773046028 : Int) * 274877906944 = (-12443261507 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G030082P00AtanRatio) = q11EdgeS003G030082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G030082P00AtanUp_exact : rup q11EdgeS003G030082P00AtanRatio = q11EdgeS003G030082P00AtanUp := by
  have hBridge1 : q11EdgeS003G030082P00AtanRatio = N3.frac (-41452844457522077) (915714189158213308) := rfl
  have hInt2 : 0 < (915714189158213308 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-49773046027 : Int)-1) * 915714189158213308 < (-41452844457522077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29010983599729871 rfl
  have hInt4 : (-41452844457522077 : Int) * 1099511627776 ≤ (-49773046027 : Int) * 915714189158213308 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 886703205558483436 rfl
  have hBridge5 : (rup q11EdgeS003G030082P00AtanRatio) = N3.frac (-49773046027) 1099511627776 := root129_rup_cert (-49773046027 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082P00AtanUp = N3.frac (-49773046027) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-49773046027 : Int) * 1099511627776 = (-49773046027 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G030082P00AtanRatio) = q11EdgeS003G030082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G030082P00AtanH0 : Rat := ((8527175457597058508721760966615196379290425499699042266574621737932509532064598866071643358458482648827036019367128973 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G030082P00AtanH1 : Rat := ((37598207437320210984790418233527209736506977074299771339904425447569831396599810306460687936283 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G030082P00AtanH2 : Rat := ((298495029520487818903898120380452673531615869103739026757010529905283453 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G030082P00AtanH3 : Rat := ((564290774934334275882158542411873838713895936239 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G030082P00AtanH4 : Rat := ((829742988172673266411055 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G030082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082P00AtanP1 : Rat := ((154834756931587911049 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G030082P00AtanP2 : Rat := ((23973801954063910667499274100639536280401 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G030082P00AtanP3 : Rat := ((3711977798283512898896880030525038020067690215554815110050649 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G030082P00AtanP4 : Rat := ((574743180132678581486755168028407617828287441815179671676972120482149146496720801 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G030082P00AtanP5 : Rat := ((88990220593931134360389012061608266219873380533850169461987452169816293890805290101897963532176030249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G030082P00AtanP6 : Rat := ((13778779174949715976384054293397919345223646844976355030016818234022719208136091372254947034826933989739583761015345321201 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G030082P00AtanH6_exact : hsum (-q11EdgeS003G030082P00AtanDown ^ 2) 6 0 = q11EdgeS003G030082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G030082P00AtanDown = N3.frac (-12443261507) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12443261507 : Int) * (-12443261507 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (154834756931587911049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanDown) = N3.frac (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P00AtanDown ^ 2) = (q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanDown) := pow_two q11EdgeS003G030082P00AtanDown
  have hBridge8 : (q11EdgeS003G030082P00AtanDown ^ 2) = N3.frac (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P00AtanDown ^ 2)) = N3.frac (-154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G030082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G030082P00AtanH5_exact : hsum (-q11EdgeS003G030082P00AtanDown ^ 2) 5 1 = q11EdgeS003G030082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G030082P00AtanDown = N3.frac (-12443261507) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12443261507 : Int) * (-12443261507 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (154834756931587911049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanDown) = N3.frac (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P00AtanDown ^ 2) = (q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanDown) := pow_two q11EdgeS003G030082P00AtanDown
  have hBridge8 : (q11EdgeS003G030082P00AtanDown ^ 2) = N3.frac (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P00AtanDown ^ 2)) = N3.frac (-154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-154834756931587911049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P00AtanDown ^ 2)) * q11EdgeS003G030082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082P00AtanDown ^ 2)) * q11EdgeS003G030082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082P00AtanDown ^ 2)) * q11EdgeS003G030082P00AtanH6)) = q11EdgeS003G030082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P00AtanDown ^ 2) 5 0 q11EdgeS003G030082P00AtanH6 q11EdgeS003G030082P00AtanH5 q11EdgeS003G030082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cf431261ec81d197 : q11EdgeS003G030082P00AtanH4 = N3.frac (829742988172673266411055) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G030082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P00AtanH4_exact : hsum (-q11EdgeS003G030082P00AtanDown ^ 2) 4 2 = q11EdgeS003G030082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G030082P00AtanDown = N3.frac (-12443261507) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12443261507 : Int) * (-12443261507 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (154834756931587911049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanDown) = N3.frac (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P00AtanDown ^ 2) = (q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanDown) := pow_two q11EdgeS003G030082P00AtanDown
  have hBridge8 : (q11EdgeS003G030082P00AtanDown ^ 2) = N3.frac (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P00AtanDown ^ 2)) = N3.frac (-154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P00AtanH4 = N3.frac (829742988172673266411055) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_cf431261ec81d197
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-154834756931587911049 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-154834756931587911049 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P00AtanDown ^ 2)) * q11EdgeS003G030082P00AtanH5) = N3.frac (-154834756931587911049) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-154834756931587911049 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829742988172673266411055 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082P00AtanDown ^ 2)) * q11EdgeS003G030082P00AtanH5)) = N3.frac (829742988172673266411055) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829742988172673266411055 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829742988172673266411055 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082P00AtanDown ^ 2)) * q11EdgeS003G030082P00AtanH5)) = q11EdgeS003G030082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P00AtanDown ^ 2) 4 1 q11EdgeS003G030082P00AtanH5 q11EdgeS003G030082P00AtanH4 q11EdgeS003G030082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0cc51b106da040e9 : q11EdgeS003G030082P00AtanH3 = N3.frac (564290774934334275882158542411873838713895936239) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G030082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P00AtanH3_exact : hsum (-q11EdgeS003G030082P00AtanDown ^ 2) 3 3 = q11EdgeS003G030082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G030082P00AtanDown = N3.frac (-12443261507) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12443261507 : Int) * (-12443261507 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (154834756931587911049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanDown) = N3.frac (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P00AtanDown ^ 2) = (q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanDown) := pow_two q11EdgeS003G030082P00AtanDown
  have hBridge8 : (q11EdgeS003G030082P00AtanDown ^ 2) = N3.frac (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P00AtanDown ^ 2)) = N3.frac (-154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P00AtanH3 = N3.frac (564290774934334275882158542411873838713895936239) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0cc51b106da040e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P00AtanH4 = N3.frac (829742988172673266411055) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_cf431261ec81d197
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-154834756931587911049 : Int) * (829742988172673266411055 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-128473053889405288131814498589462184810246695 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P00AtanDown ^ 2)) * q11EdgeS003G030082P00AtanH4) = N3.frac (-128473053889405288131814498589462184810246695) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-128473053889405288131814498589462184810246695 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564290774934334275882158542411873838713895936239 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082P00AtanDown ^ 2)) * q11EdgeS003G030082P00AtanH4)) = N3.frac (564290774934334275882158542411873838713895936239) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564290774934334275882158542411873838713895936239 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564290774934334275882158542411873838713895936239 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082P00AtanDown ^ 2)) * q11EdgeS003G030082P00AtanH4)) = q11EdgeS003G030082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P00AtanDown ^ 2) 3 2 q11EdgeS003G030082P00AtanH4 q11EdgeS003G030082P00AtanH3 q11EdgeS003G030082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_07d4ea2c758c1799 : q11EdgeS003G030082P00AtanH2 = N3.frac (298495029520487818903898120380452673531615869103739026757010529905283453) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G030082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P00AtanH2_exact : hsum (-q11EdgeS003G030082P00AtanDown ^ 2) 2 4 = q11EdgeS003G030082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G030082P00AtanDown = N3.frac (-12443261507) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12443261507 : Int) * (-12443261507 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (154834756931587911049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanDown) = N3.frac (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P00AtanDown ^ 2) = (q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanDown) := pow_two q11EdgeS003G030082P00AtanDown
  have hBridge8 : (q11EdgeS003G030082P00AtanDown ^ 2) = N3.frac (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P00AtanDown ^ 2)) = N3.frac (-154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P00AtanH2 = N3.frac (298495029520487818903898120380452673531615869103739026757010529905283453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_07d4ea2c758c1799
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P00AtanH3 = N3.frac (564290774934334275882158542411873838713895936239) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0cc51b106da040e9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-154834756931587911049 : Int) * (564290774934334275882158542411873838713895936239 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-87371824975695027873948580884198275534557650678168182693260107604711 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P00AtanDown ^ 2)) * q11EdgeS003G030082P00AtanH3) = N3.frac (-87371824975695027873948580884198275534557650678168182693260107604711) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-87371824975695027873948580884198275534557650678168182693260107604711 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298495029520487818903898120380452673531615869103739026757010529905283453 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082P00AtanDown ^ 2)) * q11EdgeS003G030082P00AtanH3)) = N3.frac (298495029520487818903898120380452673531615869103739026757010529905283453) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298495029520487818903898120380452673531615869103739026757010529905283453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298495029520487818903898120380452673531615869103739026757010529905283453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082P00AtanDown ^ 2)) * q11EdgeS003G030082P00AtanH3)) = q11EdgeS003G030082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P00AtanDown ^ 2) 2 3 q11EdgeS003G030082P00AtanH3 q11EdgeS003G030082P00AtanH2 q11EdgeS003G030082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e8805018d75949b2 : q11EdgeS003G030082P00AtanH1 = N3.frac (37598207437320210984790418233527209736506977074299771339904425447569831396599810306460687936283) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G030082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P00AtanH1_exact : hsum (-q11EdgeS003G030082P00AtanDown ^ 2) 1 5 = q11EdgeS003G030082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G030082P00AtanDown = N3.frac (-12443261507) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12443261507 : Int) * (-12443261507 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (154834756931587911049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanDown) = N3.frac (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P00AtanDown ^ 2) = (q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanDown) := pow_two q11EdgeS003G030082P00AtanDown
  have hBridge8 : (q11EdgeS003G030082P00AtanDown ^ 2) = N3.frac (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P00AtanDown ^ 2)) = N3.frac (-154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P00AtanH1 = N3.frac (37598207437320210984790418233527209736506977074299771339904425447569831396599810306460687936283) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e8805018d75949b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P00AtanH2 = N3.frac (298495029520487818903898120380452673531615869103739026757010529905283453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_07d4ea2c758c1799
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-154834756931587911049 : Int) * (298495029520487818903898120380452673531615869103739026757010529905283453 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-46217405341091889450458088278098679724158840646730571851450056499135023026652023808495572197 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P00AtanDown ^ 2)) * q11EdgeS003G030082P00AtanH2) = N3.frac (-46217405341091889450458088278098679724158840646730571851450056499135023026652023808495572197) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-46217405341091889450458088278098679724158840646730571851450056499135023026652023808495572197 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37598207437320210984790418233527209736506977074299771339904425447569831396599810306460687936283 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082P00AtanDown ^ 2)) * q11EdgeS003G030082P00AtanH2)) = N3.frac (37598207437320210984790418233527209736506977074299771339904425447569831396599810306460687936283) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37598207437320210984790418233527209736506977074299771339904425447569831396599810306460687936283 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37598207437320210984790418233527209736506977074299771339904425447569831396599810306460687936283 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082P00AtanDown ^ 2)) * q11EdgeS003G030082P00AtanH2)) = q11EdgeS003G030082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P00AtanDown ^ 2) 1 4 q11EdgeS003G030082P00AtanH2 q11EdgeS003G030082P00AtanH1 q11EdgeS003G030082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5825c56075ae1c37 : q11EdgeS003G030082P00AtanH0 = N3.frac (8527175457597058508721760966615196379290425499699042266574621737932509532064598866071643358458482648827036019367128973) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G030082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P00AtanH0_exact : hsum (-q11EdgeS003G030082P00AtanDown ^ 2) 0 6 = q11EdgeS003G030082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G030082P00AtanDown = N3.frac (-12443261507) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-12443261507 : Int) * (-12443261507 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (154834756931587911049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanDown) = N3.frac (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P00AtanDown ^ 2) = (q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanDown) := pow_two q11EdgeS003G030082P00AtanDown
  have hBridge8 : (q11EdgeS003G030082P00AtanDown ^ 2) = N3.frac (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P00AtanDown ^ 2)) = N3.frac (-154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P00AtanH0 = N3.frac (8527175457597058508721760966615196379290425499699042266574621737932509532064598866071643358458482648827036019367128973) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5825c56075ae1c37
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P00AtanH1 = N3.frac (37598207437320210984790418233527209736506977074299771339904425447569831396599810306460687936283) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e8805018d75949b2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-154834756931587911049 : Int) * (37598207437320210984790418233527209736506977074299771339904425447569831396599810306460687936283 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-5821509309620895687418655072154985372155536061131027452930552424454589075265806962758677365031894635149354783690867 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P00AtanDown ^ 2)) * q11EdgeS003G030082P00AtanH1) = N3.frac (-5821509309620895687418655072154985372155536061131027452930552424454589075265806962758677365031894635149354783690867) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-5821509309620895687418655072154985372155536061131027452930552424454589075265806962758677365031894635149354783690867 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8527175457597058508721760966615196379290425499699042266574621737932509532064598866071643358458482648827036019367128973 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082P00AtanDown ^ 2)) * q11EdgeS003G030082P00AtanH1)) = N3.frac (8527175457597058508721760966615196379290425499699042266574621737932509532064598866071643358458482648827036019367128973) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8527175457597058508721760966615196379290425499699042266574621737932509532064598866071643358458482648827036019367128973 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8527175457597058508721760966615196379290425499699042266574621737932509532064598866071643358458482648827036019367128973 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082P00AtanDown ^ 2)) * q11EdgeS003G030082P00AtanH1)) = q11EdgeS003G030082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P00AtanDown ^ 2) 0 5 q11EdgeS003G030082P00AtanH1 q11EdgeS003G030082P00AtanH0 q11EdgeS003G030082P00AtanH1_exact hBridge33
theorem q11EdgeS003G030082P00AtanP0_exact : (q11EdgeS003G030082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G030082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G030082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a3a67c6893378165 : q11EdgeS003G030082P00AtanP1 = N3.frac (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G030082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P00AtanP1_exact : (q11EdgeS003G030082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G030082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G030082P00AtanP1 = N3.frac (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a3a67c6893378165
  have hBridge2 : q11EdgeS003G030082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082P00AtanDown = N3.frac (-12443261507) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12443261507 : Int) * (-12443261507 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (154834756931587911049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanDown) = N3.frac (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P00AtanDown ^ 2) = (q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanDown) := pow_two q11EdgeS003G030082P00AtanDown
  have hBridge10 : (q11EdgeS003G030082P00AtanDown ^ 2) = N3.frac (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (154834756931587911049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (154834756931587911049 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P00AtanP0 * (q11EdgeS003G030082P00AtanDown ^ 2)) = N3.frac (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (154834756931587911049 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (154834756931587911049 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P00AtanP0 * (q11EdgeS003G030082P00AtanDown ^ 2)) = q11EdgeS003G030082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P00AtanDown ^ 2) 0 q11EdgeS003G030082P00AtanP0 q11EdgeS003G030082P00AtanP1 q11EdgeS003G030082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b6f6fcfe414cc26b : q11EdgeS003G030082P00AtanP2 = N3.frac (23973801954063910667499274100639536280401) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G030082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P00AtanP2_exact : (q11EdgeS003G030082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G030082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G030082P00AtanP2 = N3.frac (23973801954063910667499274100639536280401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b6f6fcfe414cc26b
  have hBridge2 : q11EdgeS003G030082P00AtanP1 = N3.frac (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_a3a67c6893378165
  have hBridge3 : q11EdgeS003G030082P00AtanDown = N3.frac (-12443261507) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12443261507 : Int) * (-12443261507 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (154834756931587911049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanDown) = N3.frac (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P00AtanDown ^ 2) = (q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanDown) := pow_two q11EdgeS003G030082P00AtanDown
  have hBridge10 : (q11EdgeS003G030082P00AtanDown ^ 2) = N3.frac (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (154834756931587911049 : Int) * (154834756931587911049 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (23973801954063910667499274100639536280401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P00AtanP1 * (q11EdgeS003G030082P00AtanDown ^ 2)) = N3.frac (23973801954063910667499274100639536280401) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23973801954063910667499274100639536280401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (23973801954063910667499274100639536280401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P00AtanP1 * (q11EdgeS003G030082P00AtanDown ^ 2)) = q11EdgeS003G030082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P00AtanDown ^ 2) 1 q11EdgeS003G030082P00AtanP1 q11EdgeS003G030082P00AtanP2 q11EdgeS003G030082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5fb73fed540a4a06 : q11EdgeS003G030082P00AtanP3 = N3.frac (3711977798283512898896880030525038020067690215554815110050649) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G030082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P00AtanP3_exact : (q11EdgeS003G030082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G030082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G030082P00AtanP3 = N3.frac (3711977798283512898896880030525038020067690215554815110050649) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5fb73fed540a4a06
  have hBridge2 : q11EdgeS003G030082P00AtanP2 = N3.frac (23973801954063910667499274100639536280401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b6f6fcfe414cc26b
  have hBridge3 : q11EdgeS003G030082P00AtanDown = N3.frac (-12443261507) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12443261507 : Int) * (-12443261507 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (154834756931587911049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanDown) = N3.frac (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P00AtanDown ^ 2) = (q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanDown) := pow_two q11EdgeS003G030082P00AtanDown
  have hBridge10 : (q11EdgeS003G030082P00AtanDown ^ 2) = N3.frac (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23973801954063910667499274100639536280401 : Int) * (154834756931587911049 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (3711977798283512898896880030525038020067690215554815110050649 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P00AtanP2 * (q11EdgeS003G030082P00AtanDown ^ 2)) = N3.frac (3711977798283512898896880030525038020067690215554815110050649) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3711977798283512898896880030525038020067690215554815110050649 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (3711977798283512898896880030525038020067690215554815110050649 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P00AtanP2 * (q11EdgeS003G030082P00AtanDown ^ 2)) = q11EdgeS003G030082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P00AtanDown ^ 2) 2 q11EdgeS003G030082P00AtanP2 q11EdgeS003G030082P00AtanP3 q11EdgeS003G030082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_285c6375a780cd0f : q11EdgeS003G030082P00AtanP4 = N3.frac (574743180132678581486755168028407617828287441815179671676972120482149146496720801) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G030082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P00AtanP4_exact : (q11EdgeS003G030082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G030082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G030082P00AtanP4 = N3.frac (574743180132678581486755168028407617828287441815179671676972120482149146496720801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_285c6375a780cd0f
  have hBridge2 : q11EdgeS003G030082P00AtanP3 = N3.frac (3711977798283512898896880030525038020067690215554815110050649) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5fb73fed540a4a06
  have hBridge3 : q11EdgeS003G030082P00AtanDown = N3.frac (-12443261507) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12443261507 : Int) * (-12443261507 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (154834756931587911049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanDown) = N3.frac (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P00AtanDown ^ 2) = (q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanDown) := pow_two q11EdgeS003G030082P00AtanDown
  have hBridge10 : (q11EdgeS003G030082P00AtanDown ^ 2) = N3.frac (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3711977798283512898896880030525038020067690215554815110050649 : Int) * (154834756931587911049 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (574743180132678581486755168028407617828287441815179671676972120482149146496720801 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P00AtanP3 * (q11EdgeS003G030082P00AtanDown ^ 2)) = N3.frac (574743180132678581486755168028407617828287441815179671676972120482149146496720801) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (574743180132678581486755168028407617828287441815179671676972120482149146496720801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (574743180132678581486755168028407617828287441815179671676972120482149146496720801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P00AtanP3 * (q11EdgeS003G030082P00AtanDown ^ 2)) = q11EdgeS003G030082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P00AtanDown ^ 2) 3 q11EdgeS003G030082P00AtanP3 q11EdgeS003G030082P00AtanP4 q11EdgeS003G030082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_db9451c60098b5b1 : q11EdgeS003G030082P00AtanP5 = N3.frac (88990220593931134360389012061608266219873380533850169461987452169816293890805290101897963532176030249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G030082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P00AtanP5_exact : (q11EdgeS003G030082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G030082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G030082P00AtanP5 = N3.frac (88990220593931134360389012061608266219873380533850169461987452169816293890805290101897963532176030249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_db9451c60098b5b1
  have hBridge2 : q11EdgeS003G030082P00AtanP4 = N3.frac (574743180132678581486755168028407617828287441815179671676972120482149146496720801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_285c6375a780cd0f
  have hBridge3 : q11EdgeS003G030082P00AtanDown = N3.frac (-12443261507) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12443261507 : Int) * (-12443261507 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (154834756931587911049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanDown) = N3.frac (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P00AtanDown ^ 2) = (q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanDown) := pow_two q11EdgeS003G030082P00AtanDown
  have hBridge10 : (q11EdgeS003G030082P00AtanDown ^ 2) = N3.frac (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (574743180132678581486755168028407617828287441815179671676972120482149146496720801 : Int) * (154834756931587911049 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (88990220593931134360389012061608266219873380533850169461987452169816293890805290101897963532176030249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P00AtanP4 * (q11EdgeS003G030082P00AtanDown ^ 2)) = N3.frac (88990220593931134360389012061608266219873380533850169461987452169816293890805290101897963532176030249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88990220593931134360389012061608266219873380533850169461987452169816293890805290101897963532176030249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (88990220593931134360389012061608266219873380533850169461987452169816293890805290101897963532176030249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P00AtanP4 * (q11EdgeS003G030082P00AtanDown ^ 2)) = q11EdgeS003G030082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P00AtanDown ^ 2) 4 q11EdgeS003G030082P00AtanP4 q11EdgeS003G030082P00AtanP5 q11EdgeS003G030082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5fdbf956c5b29f14 : q11EdgeS003G030082P00AtanP6 = N3.frac (13778779174949715976384054293397919345223646844976355030016818234022719208136091372254947034826933989739583761015345321201) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G030082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P00AtanP6_exact : (q11EdgeS003G030082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G030082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G030082P00AtanP6 = N3.frac (13778779174949715976384054293397919345223646844976355030016818234022719208136091372254947034826933989739583761015345321201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5fdbf956c5b29f14
  have hBridge2 : q11EdgeS003G030082P00AtanP5 = N3.frac (88990220593931134360389012061608266219873380533850169461987452169816293890805290101897963532176030249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_db9451c60098b5b1
  have hBridge3 : q11EdgeS003G030082P00AtanDown = N3.frac (-12443261507) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-12443261507 : Int) * (-12443261507 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (154834756931587911049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanDown) = N3.frac (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P00AtanDown ^ 2) = (q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanDown) := pow_two q11EdgeS003G030082P00AtanDown
  have hBridge10 : (q11EdgeS003G030082P00AtanDown ^ 2) = N3.frac (154834756931587911049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (88990220593931134360389012061608266219873380533850169461987452169816293890805290101897963532176030249 : Int) * (154834756931587911049 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (13778779174949715976384054293397919345223646844976355030016818234022719208136091372254947034826933989739583761015345321201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P00AtanP5 * (q11EdgeS003G030082P00AtanDown ^ 2)) = N3.frac (13778779174949715976384054293397919345223646844976355030016818234022719208136091372254947034826933989739583761015345321201) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13778779174949715976384054293397919345223646844976355030016818234022719208136091372254947034826933989739583761015345321201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (13778779174949715976384054293397919345223646844976355030016818234022719208136091372254947034826933989739583761015345321201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P00AtanP5 * (q11EdgeS003G030082P00AtanDown ^ 2)) = q11EdgeS003G030082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P00AtanDown ^ 2) 5 q11EdgeS003G030082P00AtanP5 q11EdgeS003G030082P00AtanP6 q11EdgeS003G030082P00AtanP5_exact hBridge19
def q11EdgeS003G030082P00AtanSeries : QI := ⟨((-104222731319300946294765332780152437057848851829719325574626214673811140629864254477491733012913433236737225688073052857471734354940099119288739026050603 : Rat) / (45045 * 2 ^ 494)), ((-104222731317205556285099052616267817514772898122901550794105458974850853314143833100943185983254248941039034694703813278182947432122452542667865038905813 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G030082P00AtanShifted : QI := ⟨((43886631220116822703051972683052666624368989150537890504870095570707619500378479978517785024496314836739614245473828035901507043395115363746958122795796858802486527941 : Rat) / (4295825958251953125 * 2 ^ 494)), ((43886631220316654666998705100329137094538696235765165390012728363093254422004715057464863764521306059321057475079490916131763577663645475806307418023749719187925874747 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G030082P00AtanPositive : QI := ⟨((301244721002550609633183289157022596007804279111454637911795246313286562619522044397271338411392256588478744738795759518896151892038420936867639379505335919089082058693 : Rat) / (4295825958251953125 * 2 ^ 494)), ((301244721002750441598228608788744252962837924065557171986331985381737382115292425767205330198098000485734556627874039554133395958434792934304531284611988317065317038139 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS003G030082P00AtanValue : QI := ⟨((753745513313 : Rat) / 549755813888), ((376872756657 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_83c16c1b4665093b : q11EdgeS003G030082P00AtanSeries.lo = N3.frac (-104222731319300946294765332780152437057848851829719325574626214673811140629864254477491733012913433236737225688073052857471734354940099119288739026050603) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G030082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c2ea841b095053a : q11EdgeS003G030082P00AtanSeries.hi = N3.frac (-104222731317205556285099052616267817514772898122901550794105458974850853314143833100943185983254248941039034694703813278182947432122452542667865038905813) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G030082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P00AtanSeries_exact : atser q11EdgeS003G030082P00AtanRatio = q11EdgeS003G030082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G030082P00AtanRatio q11EdgeS003G030082P00AtanDown q11EdgeS003G030082P00AtanUp q11EdgeS003G030082P00AtanH0 q11EdgeS003G030082P00AtanP6 q11EdgeS003G030082P00AtanSeries
    q11EdgeS003G030082P00AtanDown_exact q11EdgeS003G030082P00AtanUp_exact q11EdgeS003G030082P00AtanH0_exact q11EdgeS003G030082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P00AtanDown = N3.frac (-12443261507) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G030082P00AtanUp = N3.frac (-49773046027) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G030082P00AtanH0 = N3.frac (8527175457597058508721760966615196379290425499699042266574621737932509532064598866071643358458482648827036019367128973) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5825c56075ae1c37
  have hBridge7 : q11EdgeS003G030082P00AtanP6 = N3.frac (13778779174949715976384054293397919345223646844976355030016818234022719208136091372254947034826933989739583761015345321201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5fdbf956c5b29f14
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-12443261507 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12443261506 rfl
  have hBridge11 : q11EdgeS003G030082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-12443261507 : Int) * (8527175457597058508721760966615196379290425499699042266574621737932509532064598866071643358458482648827036019367128973 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-106105874134952588858004312009137985187670323594056332720434023414701037624250005307585128106538640001776856000693502450835342311 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanH0) = N3.frac (-106105874134952588858004312009137985187670323594056332720434023414701037624250005307585128106538640001776856000693502450835342311) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G030082P00AtanDown) = N3.frac (12443261507) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-12443261507) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (12443261507 : Int) * (13778779174949715976384054293397919345223646844976355030016818234022719208136091372254947034826933989739583761015345321201 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (171452952521105019469522623837636414022312049092256274870174103894030619686069346989814790228785776121356495567644533671612954309907 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G030082P00AtanDown) * q11EdgeS003G030082P00AtanP6) = N3.frac (171452952521105019469522623837636414022312049092256274870174103894030619686069346989814790228785776121356495567644533671612954309907) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (171452952521105019469522623837636414022312049092256274870174103894030619686069346989814790228785776121356495567644533671612954309907 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (171452952521105019469522623837636414022312049092256274870174103894030619686069346989814790228785776121356495567644533671612954309907 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G030082P00AtanDown) * q11EdgeS003G030082P00AtanP6) / (13 : Rat)) = N3.frac (171452952521105019469522623837636414022312049092256274870174103894030619686069346989814790228785776121356495567644533671612954309907) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-106105874134952588858004312009137985187670323594056332720434023414701037624250005307585128106538640001776856000693502450835342311 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (171452952521105019469522623837636414022312049092256274870174103894030619686069346989814790228785776121356495567644533671612954309907 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-104222731319300946294765332780152437057848851829719325574626214673811140629864254477491733012913433236737225688073052857471734354940099119288739026050603 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanH0) - (((-q11EdgeS003G030082P00AtanDown) * q11EdgeS003G030082P00AtanP6) / (13 : Rat))) = N3.frac (-104222731319300946294765332780152437057848851829719325574626214673811140629864254477491733012913433236737225688073052857471734354940099119288739026050603) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-106105874134952588858004312009137985187670323594056332720434023414701037624250005307585128106538640001776856000693502450835342311 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (171452952521105019469522623837636414022312049092256274870174103894030619686069346989814790228785776121356495567644533671612954309907 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-104222731319300945106596371808894652134057068634898976400003714464475155779557714491859538588452858597320729402587624336471220071163480775010965658395093 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanH0) + (((-q11EdgeS003G030082P00AtanDown) * q11EdgeS003G030082P00AtanP6) / (13 : Rat))) = N3.frac (-104222731319300945106596371808894652134057068634898976400003714464475155779557714491859538588452858597320729402587624336471220071163480775010965658395093) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-49773046027 : Int) * 274877906944 - (-12443261507 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G030082P00AtanUp - q11EdgeS003G030082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-104222731319300945106596371808894652134057068634898976400003714464475155779557714491859538588452858597320729402587624336471220071163480775010965658395093 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-104222731317205556285099052616267817514772898122901550794105458974850853314143833100943185983254248941039034694703813278182947432122452542667865038905813 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanH0) + (((-q11EdgeS003G030082P00AtanDown) * q11EdgeS003G030082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G030082P00AtanUp - q11EdgeS003G030082P00AtanDown)) = N3.frac (-104222731317205556285099052616267817514772898122901550794105458974850853314143833100943185983254248941039034694703813278182947432122452542667865038905813) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G030082P00AtanSeries.lo = N3.frac (-104222731319300946294765332780152437057848851829719325574626214673811140629864254477491733012913433236737225688073052857471734354940099119288739026050603) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_83c16c1b4665093b
  have hBridge53 : q11EdgeS003G030082P00AtanSeries.hi = N3.frac (-104222731317205556285099052616267817514772898122901550794105458974850853314143833100943185983254248941039034694703813278182947432122452542667865038905813) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1c2ea841b095053a
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-104222731319300946294765332780152437057848851829719325574626214673811140629864254477491733012913433236737225688073052857471734354940099119288739026050603 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-104222731319300946294765332780152437057848851829719325574626214673811140629864254477491733012913433236737225688073052857471734354940099119288739026050603 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanH0) - (((-q11EdgeS003G030082P00AtanDown) * q11EdgeS003G030082P00AtanP6) / (13 : Rat))) = q11EdgeS003G030082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-104222731317205556285099052616267817514772898122901550794105458974850853314143833100943185983254248941039034694703813278182947432122452542667865038905813 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-104222731317205556285099052616267817514772898122901550794105458974850853314143833100943185983254248941039034694703813278182947432122452542667865038905813 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G030082P00AtanDown * q11EdgeS003G030082P00AtanH0) + (((-q11EdgeS003G030082P00AtanDown) * q11EdgeS003G030082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G030082P00AtanUp - q11EdgeS003G030082P00AtanDown)) = q11EdgeS003G030082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_bd4102b6417e3cdb : q11EdgeS003G030082P00AtanShifted.lo = N3.frac (43886631220116822703051972683052666624368989150537890504870095570707619500378479978517785024496314836739614245473828035901507043395115363746958122795796858802486527941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G030082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_18c7c6da5252f0ad : q11EdgeS003G030082P00AtanShifted.hi = N3.frac (43886631220316654666998705100329137094538696235765165390012728363093254422004715057464863764521306059321057475079490916131763577663645475806307418023749719187925874747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G030082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P00AtanShifted_exact : atanS q11EdgeS003G030082P00AtanReduced = q11EdgeS003G030082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G030082P00AtanReduced q11EdgeS003G030082P00AtanRatio q11EdgeS003G030082P00AtanIndex q11EdgeS003G030082P00AtanSeries q11EdgeS003G030082P00AtanShifted
    q11EdgeS003G030082P00AtanIndex_exact q11EdgeS003G030082P00AtanRatio_exact q11EdgeS003G030082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G030082P00AtanSeries.lo = N3.frac (-104222731319300946294765332780152437057848851829719325574626214673811140629864254477491733012913433236737225688073052857471734354940099119288739026050603) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_83c16c1b4665093b
  have hBridge9 : q11EdgeS003G030082P00AtanSeries.hi = N3.frac (-104222731317205556285099052616267817514772898122901550794105458974850853314143833100943185983254248941039034694703813278182947432122452542667865038905813) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1c2ea841b095053a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-104222731319300946294765332780152437057848851829719325574626214673811140629864254477491733012913433236737225688073052857471734354940099119288739026050603 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (43886631220116822703051972683052666624368989150537890504870095570707619500378479978517785024496314836739614245473828035901507043395115363746958122795796858802486527941 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G030082P00AtanSeries.lo) = N3.frac (43886631220116822703051972683052666624368989150537890504870095570707619500378479978517785024496314836739614245473828035901507043395115363746958122795796858802486527941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-104222731317205556285099052616267817514772898122901550794105458974850853314143833100943185983254248941039034694703813278182947432122452542667865038905813 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (43886631220316654666998705100329137094538696235765165390012728363093254422004715057464863764521306059321057475079490916131763577663645475806307418023749719187925874747 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G030082P00AtanSeries.hi) = N3.frac (43886631220316654666998705100329137094538696235765165390012728363093254422004715057464863764521306059321057475079490916131763577663645475806307418023749719187925874747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G030082P00AtanShifted.lo = N3.frac (43886631220116822703051972683052666624368989150537890504870095570707619500378479978517785024496314836739614245473828035901507043395115363746958122795796858802486527941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bd4102b6417e3cdb
  have hBridge21 : q11EdgeS003G030082P00AtanShifted.hi = N3.frac (43886631220316654666998705100329137094538696235765165390012728363093254422004715057464863764521306059321057475079490916131763577663645475806307418023749719187925874747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_18c7c6da5252f0ad
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (43886631220116822703051972683052666624368989150537890504870095570707619500378479978517785024496314836739614245473828035901507043395115363746958122795796858802486527941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (43886631220116822703051972683052666624368989150537890504870095570707619500378479978517785024496314836739614245473828035901507043395115363746958122795796858802486527941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G030082P00AtanSeries.lo) = q11EdgeS003G030082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (43886631220316654666998705100329137094538696235765165390012728363093254422004715057464863764521306059321057475079490916131763577663645475806307418023749719187925874747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (43886631220316654666998705100329137094538696235765165390012728363093254422004715057464863764521306059321057475079490916131763577663645475806307418023749719187925874747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G030082P00AtanSeries.hi) = q11EdgeS003G030082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G030082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0862f35aa772ee38 : q11EdgeS003G030082P00AtanPositive.lo = N3.frac (301244721002550609633183289157022596007804279111454637911795246313286562619522044397271338411392256588478744738795759518896151892038420936867639379505335919089082058693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G030082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_98d382b23db38375 : q11EdgeS003G030082P00AtanPositive.hi = N3.frac (301244721002750441598228608788744252962837924065557171986331985381737382115292425767205330198098000485734556627874039554133395958434792934304531284611988317065317038139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G030082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P00AtanPositive_exact : atanP q11EdgeS003G030082P00AtanMagnitude = q11EdgeS003G030082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G030082P00AtanMagnitude q11EdgeS003G030082P00AtanReduced q11EdgeS003G030082P00AtanShifted q11EdgeS003G030082P00AtanPositive
    q11EdgeS003G030082P00AtanReduced_exact q11EdgeS003G030082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P00AtanMagnitude = N3.frac (217900564770022077) (44111930078125000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (44111930078125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44111930078124999 rfl
  have hInt7 : (1 : Int) * 44111930078125000 < (217900564770022077 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173788634691897076 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G030082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G030082P00AtanShifted.lo = N3.frac (43886631220116822703051972683052666624368989150537890504870095570707619500378479978517785024496314836739614245473828035901507043395115363746958122795796858802486527941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bd4102b6417e3cdb
  have hBridge24 : q11EdgeS003G030082P00AtanShifted.hi = N3.frac (43886631220316654666998705100329137094538696235765165390012728363093254422004715057464863764521306059321057475079490916131763577663645475806307418023749719187925874747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_18c7c6da5252f0ad
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (43886631220316654666998705100329137094538696235765165390012728363093254422004715057464863764521306059321057475079490916131763577663645475806307418023749719187925874747 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (301244721002550609633183289157022596007804279111454637911795246313286562619522044397271338411392256588478744738795759518896151892038420936867639379505335919089082058693 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G030082P00AtanShifted.hi) = N3.frac (301244721002550609633183289157022596007804279111454637911795246313286562619522044397271338411392256588478744738795759518896151892038420936867639379505335919089082058693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (43886631220116822703051972683052666624368989150537890504870095570707619500378479978517785024496314836739614245473828035901507043395115363746958122795796858802486527941 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (301244721002750441598228608788744252962837924065557171986331985381737382115292425767205330198098000485734556627874039554133395958434792934304531284611988317065317038139 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G030082P00AtanShifted.lo) = N3.frac (301244721002750441598228608788744252962837924065557171986331985381737382115292425767205330198098000485734556627874039554133395958434792934304531284611988317065317038139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G030082P00AtanPositive.lo = N3.frac (301244721002550609633183289157022596007804279111454637911795246313286562619522044397271338411392256588478744738795759518896151892038420936867639379505335919089082058693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0862f35aa772ee38
  have hBridge46 : q11EdgeS003G030082P00AtanPositive.hi = N3.frac (301244721002750441598228608788744252962837924065557171986331985381737382115292425767205330198098000485734556627874039554133395958434792934304531284611988317065317038139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_98d382b23db38375
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (301244721002550609633183289157022596007804279111454637911795246313286562619522044397271338411392256588478744738795759518896151892038420936867639379505335919089082058693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (301244721002550609633183289157022596007804279111454637911795246313286562619522044397271338411392256588478744738795759518896151892038420936867639379505335919089082058693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G030082P00AtanShifted.hi) = q11EdgeS003G030082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (301244721002750441598228608788744252962837924065557171986331985381737382115292425767205330198098000485734556627874039554133395958434792934304531284611988317065317038139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (301244721002750441598228608788744252962837924065557171986331985381737382115292425767205330198098000485734556627874039554133395958434792934304531284611988317065317038139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G030082P00AtanShifted.lo) = q11EdgeS003G030082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G030082P00AtanValue_exact : atanI q11EdgeS003G030082P00AtanArgument = q11EdgeS003G030082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G030082P00AtanArgument q11EdgeS003G030082P00AtanMagnitude q11EdgeS003G030082P00AtanPositive q11EdgeS003G030082P00AtanValue
    q11EdgeS003G030082P00AtanMagnitude_exact q11EdgeS003G030082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P00AtanArgument = N3.frac (217900564770022077) (44111930078125000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (44111930078125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44111930078124999 rfl
  have hInt7 : (0 : Int) * 44111930078125000 ≤ (217900564770022077 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217900564770022077 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G030082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082P00AtanPositive.lo = N3.frac (301244721002550609633183289157022596007804279111454637911795246313286562619522044397271338411392256588478744738795759518896151892038420936867639379505335919089082058693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0862f35aa772ee38
  have hBridge10 : q11EdgeS003G030082P00AtanPositive.hi = N3.frac (301244721002750441598228608788744252962837924065557171986331985381737382115292425767205330198098000485734556627874039554133395958434792934304531284611988317065317038139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_98d382b23db38375
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1507491026626 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (301244721002550609633183289157022596007804279111454637911795246313286562619522044397271338411392256588478744738795759518896151892038420936867639379505335919089082058693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7037231290922950430995927841753921602750783035131282702235427866175346507269966105047036731522993134017073508729283297671368520019717492319575547317645503177601056768 rfl
  have hInt13 : (301244721002550609633183289157022596007804279111454637911795246313286562619522044397271338411392256588478744738795759518896151892038420936867639379505335919089082058693 : Int) * 1099511627776 < ((1507491026626 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 212680211598114346541791645933297916276070472177905632126593830331207262828880568829826695163000437867380432916839093777837153455720190025839550980682354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS003G030082P00AtanPositive.lo) = N3.frac (1507491026626) 1099511627776 := root129_rdn_cert (1507491026626 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1507491026628 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (301244721002750441598228608788744252962837924065557171986331985381737382115292425767205330198098000485734556627874039554133395958434792934304531284611988317065317038139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7037357570541775342696238047616684055655577322490054140740600064440304355547566244420374037715391769532804913225768005835243866941328392133554004381535917718963748863 rfl
  have hInt17 : (301244721002750441598228608788744252962837924065557171986331985381737382115292425767205330198098000485734556627874039554133395958434792934304531284611988317065317038139 : Int) * 1099511627776 ≤ (1507491026628 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 212680085318495521630091335727435153823165677890546860688088658132942304980602968690453357856808039231864701512342609069673278108798579126025572523618464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS003G030082P00AtanPositive.hi) = N3.frac (1507491026628) 1099511627776 := root129_rup_cert (1507491026628 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G030082P00AtanValue.lo = N3.frac (753745513313) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G030082P00AtanValue.hi = N3.frac (376872756657) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1507491026626 : Int) * 549755813888 = (753745513313 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G030082P00AtanPositive.lo) = q11EdgeS003G030082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1507491026628 : Int) * 274877906944 = (376872756657 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G030082P00AtanPositive.hi) = q11EdgeS003G030082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G030082P00 : EV := ⟨⟨((27480756453 : Rat) / 549755813888), ((27480756455 : Rat) / 549755813888)⟩, ⟨((820912604299 : Rat) / 1099511627776), ((205228151075 : Rat) / 274877906944)⟩, ⟨((753745513313 : Rat) / 549755813888), ((376872756657 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G030082P00AtU_exact : edge q11EdgeS003G030082P00U q11EdgeS003G030082Y = q11EdgeS003G030082P00 := by
  refine q11Edge082_exact q11EdgeS003G030082P00U q11EdgeS003G030082Y q11EdgeS003G030082P00LogArgument q11EdgeS003G030082P00AtanArgument q11EdgeS003G030082P00LogValue q11EdgeS003G030082P00AtanValue q11EdgeS003G030082P00
    q11EdgeS003G030082P00LogArgument_exact q11EdgeS003G030082P00AtanArgument_exact q11EdgeS003G030082P00LogValue_exact q11EdgeS003G030082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P00U = N3.frac (653701694310066231) (316118710728845000) := rfl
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
  have hInt18 : (0 : Int) * 316118710728845000 ≤ (653701694310066231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 653701694310066231 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G030082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63223742145769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63223742145768 rfl
  have hInt22 : (0 : Int) * 63223742145769 ≤ (26467158046875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26467158046875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G030082P00LogValue.lo = N3.frac (820912604299) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G030082P00LogValue.hi = N3.frac (205228151075) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (820912604299 : Int) * (1099511627776 : Int) = (820912604299 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P00LogValue.lo) = N3.frac (820912604299) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (205228151075 : Int) * (274877906944 : Int) = (205228151075 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P00LogValue.hi) = N3.frac (205228151075) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G030082P00AtanValue.lo = N3.frac (753745513313) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G030082P00AtanValue.hi = N3.frac (376872756657) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((820912604299 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-278599023477 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P00LogValue.lo) - (1 : Rat)) = N3.frac (-278599023477) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (653701694310066231 : Int) * (-278599023477 : Int) * (347576198203922841306398720000 : Int) = (-182120653680044819207793905187 : Int) * 316118710728845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P00LogValue.lo) - (1 : Rat))) = N3.frac (-182120653680044819207793905187) (347576198203922841306398720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (34757619820392284130639872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26467158046875 : Int) * (753745513313 : Int) * (34757619820392284130639872 : Int) = (19949501627978095390546875 : Int) * 63223742145769 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G030082Y * q11EdgeS003G030082P00AtanValue.lo) = N3.frac (19949501627978095390546875) (34757619820392284130639872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (34757619820392284130639872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-182120653680044819207793905187 : Int) * 34757619820392284130639872 + (19949501627978095390546875 : Int) * 347576198203922841306398720000) * (347576198203922841306398720000 : Int) = (17374362599736134697674844813 : Int) * 347576198203922841306398720000 * 34757619820392284130639872 := rfl
  have hBridge57 : ((q11EdgeS003G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P00AtanValue.lo)) = N3.frac (17374362599736134697674844813) (347576198203922841306398720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((205228151075 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-69649755869 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P00LogValue.hi) - (1 : Rat)) = N3.frac (-69649755869) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86894049550980710326599680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (653701694310066231 : Int) * (-69649755869 : Int) * (86894049550980710326599680000 : Int) = (-45530163419847779378370959739 : Int) * 316118710728845000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P00LogValue.hi) - (1 : Rat))) = N3.frac (-45530163419847779378370959739) (86894049550980710326599680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (17378809910196142065319936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26467158046875 : Int) * (376872756657 : Int) * (17378809910196142065319936 : Int) = (9974750814002281274296875 : Int) * 63223742145769 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G030082Y * q11EdgeS003G030082P00AtanValue.hi) = N3.frac (9974750814002281274296875) (17378809910196142065319936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86894049550980710326599680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (17378809910196142065319936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86894049550980710326599680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-45530163419847779378370959739 : Int) * 17378809910196142065319936 + (9974750814002281274296875 : Int) * 86894049550980710326599680000) * (86894049550980710326599680000 : Int) = (4343590650163626993113415261 : Int) * 86894049550980710326599680000 * 17378809910196142065319936 := rfl
  have hBridge77 : ((q11EdgeS003G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P00AtanValue.hi)) = N3.frac (4343590650163626993113415261) (86894049550980710326599680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (347576198203922841306398720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (54961512906 : Int) * 347576198203922841306398720000 ≤ (17374362599736134697674844813 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203013347237039113047940005888 rfl
  have hInt80 : (17374362599736134697674844813 : Int) * 1099511627776 < ((54961512906 : Int)+1) * 347576198203922841306398720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144562850966883728258458714111 rfl
  have hBridge81 : (rdn ((q11EdgeS003G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P00AtanValue.lo))) = N3.frac (54961512906) 1099511627776 := root129_rdn_cert (54961512906 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86894049550980710326599680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((54961512910 : Int)-1) * 86894049550980710326599680000 < (4343590650163626993113415261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42511711720825637409480769535 rfl
  have hInt84 : (4343590650163626993113415261 : Int) * 1099511627776 ≤ (54961512910 : Int) * 86894049550980710326599680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44382337830155072917118910464 rfl
  have hBridge85 : (rup ((q11EdgeS003G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P00AtanValue.hi))) = N3.frac (54961512910) 1099511627776 := root129_rup_cert (54961512910 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G030082P00.g.lo = N3.frac (27480756453) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (54961512906 : Int) * 549755813888 = (27480756453 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P00AtanValue.lo))) = q11EdgeS003G030082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G030082P00.g.hi = N3.frac (27480756455) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (54961512910 : Int) * 549755813888 = (27480756455 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P00AtanValue.hi))) = q11EdgeS003G030082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G030082P00.l.lo = N3.frac (820912604299) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (820912604299 : Int) * 1099511627776 = (820912604299 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P00LogValue.lo) = q11EdgeS003G030082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G030082P00.l.hi = N3.frac (205228151075) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (205228151075 : Int) * 274877906944 = (205228151075 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P00LogValue.hi) = q11EdgeS003G030082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G030082P00.a.lo = N3.frac (753745513313) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (753745513313 : Int) * 549755813888 = (753745513313 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G030082P00AtanValue.lo = q11EdgeS003G030082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G030082P00.a.hi = N3.frac (376872756657) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (376872756657 : Int) * 274877906944 = (376872756657 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G030082P00AtanValue.hi = q11EdgeS003G030082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G030082P00_exact : edge (q11EdgeS003G030082X - pinnedEdge 0) q11EdgeS003G030082Y = q11EdgeS003G030082P00 := by
  rw [q11EdgeS003G030082P00U_exact]
  exact q11EdgeS003G030082P00AtU_exact

end Li2Lean.P0.Q11Data
end
