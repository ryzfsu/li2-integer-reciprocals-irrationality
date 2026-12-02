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
def q11EdgeS003G030082P02U : Rat := ((574672016627854981 : Rat) / 316118710728845000)
def q11EdgeS003G030082P02LogArgument : Rat := ((347760688072082133385456909791510361 : Rat) / 99931039272867182911115034025000000)
def q11EdgeS003G030082P02AtanArgument : Rat := ((574672016627854981 : Rat) / 132335790234375000)
theorem q11EdgeS003G030082P02U_exact : q11EdgeS003G030082X - pinnedEdge 2 = q11EdgeS003G030082P02U := by
  have hBridge1 : q11EdgeS003G030082X = N3.frac (732731371992277481) (316118710728845000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((732731371992277481 : Int) * 32 - (16 : Int) * 316118710728845000) * (316118710728845000 : Int) = (574672016627854981 : Int) * 316118710728845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G030082X - pinnedEdge 2) = N3.frac (574672016627854981) (316118710728845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G030082P02U = N3.frac (574672016627854981) (316118710728845000) := rfl
  have hInt9 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (574672016627854981 : Int) * 316118710728845000 = (574672016627854981 : Int) * 316118710728845000 := rfl
  have hBridge12 : (q11EdgeS003G030082X - pinnedEdge 2) = q11EdgeS003G030082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G030082P02LogArgument_exact : q11EdgeS003G030082P02U ^ 2 + q11EdgeS003G030082Y ^ 2 = q11EdgeS003G030082P02LogArgument := by
  have hBridge1 : q11EdgeS003G030082P02U = N3.frac (574672016627854981) (316118710728845000) := rfl
  have hInt2 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (574672016627854981 : Int) * (574672016627854981 : Int) * (99931039272867182911115034025000000 : Int) = (330247926695125631768025269166510361 : Int) * 316118710728845000 * 316118710728845000 := rfl
  have hBridge6 : (q11EdgeS003G030082P02U * q11EdgeS003G030082P02U) = N3.frac (330247926695125631768025269166510361) (99931039272867182911115034025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P02U ^ 2) = (q11EdgeS003G030082P02U * q11EdgeS003G030082P02U) := pow_two q11EdgeS003G030082P02U
  have hBridge8 : (q11EdgeS003G030082P02U ^ 2) = N3.frac (330247926695125631768025269166510361) (99931039272867182911115034025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((330247926695125631768025269166510361 : Int) * 3997241570914687316444601361 + (700510455078260064697265625 : Int) * 99931039272867182911115034025000000) * (99931039272867182911115034025000000 : Int) = (347760688072082133385456909791510361 : Int) * 99931039272867182911115034025000000 * 3997241570914687316444601361 := rfl
  have hBridge21 : ((q11EdgeS003G030082P02U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = N3.frac (347760688072082133385456909791510361) (99931039272867182911115034025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G030082P02LogArgument = N3.frac (347760688072082133385456909791510361) (99931039272867182911115034025000000) := rfl
  have hInt23 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (347760688072082133385456909791510361 : Int) * 99931039272867182911115034025000000 = (347760688072082133385456909791510361 : Int) * 99931039272867182911115034025000000 := rfl
  have hBridge26 : ((q11EdgeS003G030082P02U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = q11EdgeS003G030082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G030082P02AtanArgument_exact : q11EdgeS003G030082P02U / q11EdgeS003G030082Y = q11EdgeS003G030082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G030082P02U = N3.frac (574672016627854981) (316118710728845000) := rfl
  have hBridge2 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26467158046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (574672016627854981 : Int) * 63223742145769 * (132335790234375000 : Int) = (574672016627854981 : Int) * 316118710728845000 * (26467158046875 : Int) := rfl
  have hBridge8 : (q11EdgeS003G030082P02U / q11EdgeS003G030082Y) = N3.frac (574672016627854981) (132335790234375000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G030082P02AtanArgument = N3.frac (574672016627854981) (132335790234375000) := rfl
  have hInt10 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (574672016627854981 : Int) * 132335790234375000 = (574672016627854981 : Int) * 132335790234375000 := rfl
  have hBridge13 : (q11EdgeS003G030082P02U / q11EdgeS003G030082Y) = q11EdgeS003G030082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G030082P02LogK : Int := 2
def q11EdgeS003G030082P02LogDown : Rat := ((956576962975 : Rat) / 1099511627776)
def q11EdgeS003G030082P02LogUp : Rat := ((29893030093 : Rat) / 34359738368)
def q11EdgeS003G030082P02LogY : Rat := ((-142934664801 : Rat) / 2056088590751)
theorem q11EdgeS003G030082P02LogK_exact : logRed q11EdgeS003G030082P02LogArgument = q11EdgeS003G030082P02LogK := by
  have hBridge1 : q11EdgeS003G030082P02LogArgument = N3.frac (347760688072082133385456909791510361) (99931039272867182911115034025000000) := rfl
  have hInt2 : (99931039272867182911115034025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4519593615147370073924611380723241 : Int) * 347760688072082133385456909791510361 + (-15728216146317907852943112752952477 : Int) * 99931039272867182911115034025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G030082P02LogArgument.num = (347760688072082133385456909791510361 : Int) ∧ q11EdgeS003G030082P02LogArgument.den = (99931039272867182911115034025000000 : Nat) := N3.canonical hInt2 (4519593615147370073924611380723241) (-15728216146317907852943112752952477) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 118 ≤ 347760688072082133385456909791510361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (347760688072082133385456909791510361 : Nat) < 2 ^ (118 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 347760688072082133385456909791510361 = 118 := N3.log2 hInt5 hInt6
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
  have hInt21 : (347760688072082133385456909791510361 : Int) * 1 * (399724157091468731644460136100000000 : Int) = (347760688072082133385456909791510361 : Int) * 99931039272867182911115034025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G030082P02LogArgument / pow2z (2 : Int)) = N3.frac (347760688072082133385456909791510361) (399724157091468731644460136100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (347760688072082133385456909791510361 : Int) * 3 ≤ (4 : Int) * 399724157091468731644460136100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 555614564149628526421469815025468917 rfl
  have hBridge42 : (q11EdgeS003G030082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (399724157091468731644460136100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399724157091468731644460136099999999 rfl
  have hInt45 : (2 : Int) * 399724157091468731644460136100000000 ≤ (347760688072082133385456909791510361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 243833750033308936867450457174531083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G030082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (118 : Int) - 116 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G030082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G030082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 347760688072082133385456909791510361 : Int) - (Nat.log2 99931039272867182911115034025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G030082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G030082P02LogDown_exact : rdn (q11EdgeS003G030082P02LogArgument / pow2z q11EdgeS003G030082P02LogK) = q11EdgeS003G030082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G030082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G030082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G030082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P02LogArgument = N3.frac (347760688072082133385456909791510361) (99931039272867182911115034025000000) := rfl
  have hInt10 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (399724157091468731644460136100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (347760688072082133385456909791510361 : Int) * 1 * (399724157091468731644460136100000000 : Int) = (347760688072082133385456909791510361 : Int) * 99931039272867182911115034025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P02LogArgument / pow2z q11EdgeS003G030082P02LogK) = N3.frac (347760688072082133385456909791510361) (399724157091468731644460136100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (399724157091468731644460136100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (956576962975 : Int) * 399724157091468731644460136100000000 ≤ (347760688072082133385456909791510361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 337845101577526056377188911179387136 rfl
  have hInt18 : (347760688072082133385456909791510361 : Int) * 1099511627776 < ((956576962975 : Int)+1) * 399724157091468731644460136100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61879055513942675267271224920612863 rfl
  have hBridge19 : (rdn (q11EdgeS003G030082P02LogArgument / pow2z q11EdgeS003G030082P02LogK)) = N3.frac (956576962975) 1099511627776 := root129_rdn_cert (956576962975 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G030082P02LogDown = N3.frac (956576962975) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (956576962975 : Int) * 1099511627776 = (956576962975 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G030082P02LogArgument / pow2z q11EdgeS003G030082P02LogK)) = q11EdgeS003G030082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G030082P02LogUp_exact : rup (q11EdgeS003G030082P02LogArgument / pow2z q11EdgeS003G030082P02LogK) = q11EdgeS003G030082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G030082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G030082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G030082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P02LogArgument = N3.frac (347760688072082133385456909791510361) (99931039272867182911115034025000000) := rfl
  have hInt10 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (399724157091468731644460136100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (347760688072082133385456909791510361 : Int) * 1 * (399724157091468731644460136100000000 : Int) = (347760688072082133385456909791510361 : Int) * 99931039272867182911115034025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P02LogArgument / pow2z q11EdgeS003G030082P02LogK) = N3.frac (347760688072082133385456909791510361) (399724157091468731644460136100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (399724157091468731644460136100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((956576962976 : Int)-1) * 399724157091468731644460136100000000 < (347760688072082133385456909791510361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337845101577526056377188911179387135 rfl
  have hInt18 : (347760688072082133385456909791510361 : Int) * 1099511627776 ≤ (956576962976 : Int) * 399724157091468731644460136100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61879055513942675267271224920612864 rfl
  have hBridge19 : (rup (q11EdgeS003G030082P02LogArgument / pow2z q11EdgeS003G030082P02LogK)) = N3.frac (956576962976) 1099511627776 := root129_rup_cert (956576962976 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G030082P02LogUp = N3.frac (29893030093) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (956576962976 : Int) * 34359738368 = (29893030093 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G030082P02LogArgument / pow2z q11EdgeS003G030082P02LogK)) = q11EdgeS003G030082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G030082P02LogY_exact : logCoordinate q11EdgeS003G030082P02LogDown = q11EdgeS003G030082P02LogY := by
  have hBridge1 : q11EdgeS003G030082P02LogDown = N3.frac (956576962975) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((956576962975 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-142934664801 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G030082P02LogDown - (1 : Rat)) = N3.frac (-142934664801) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((956576962975 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2056088590751 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G030082P02LogDown + (1 : Rat)) = N3.frac (2056088590751) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-142934664801 : Int) * 1099511627776 * (2056088590751 : Int) = (-142934664801 : Int) * 1099511627776 * (2056088590751 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G030082P02LogDown - (1 : Rat)) / (q11EdgeS003G030082P02LogDown + (1 : Rat))) = N3.frac (-142934664801) (2056088590751) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G030082P02LogDown = ((q11EdgeS003G030082P02LogDown - (1 : Rat)) / (q11EdgeS003G030082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G030082P02LogDown = N3.frac (-142934664801) (2056088590751) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G030082P02LogY = N3.frac (-142934664801) (2056088590751) := rfl
  have hInt23 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-142934664801 : Int) * 2056088590751 = (-142934664801 : Int) * 2056088590751 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G030082P02LogDown = q11EdgeS003G030082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G030082P02LogH0 : Rat := ((520690960898539208075547617061135696829968137497542879872861087377874064342526190935656383996549721139639669482290441032384012 : Rat) / 519851092930977592328327550329076854876529019764787255261170262263288553625213506248186972443543201953785012239548951882200385)
def q11EdgeS003G030082P02LogH1 : Rat := ((123326707549797045668943879324018221023159984426916040321805437314959345690960789694563132815225893281 : Rat) / 368906722814240257409633294672317789614549068293262648295760725290295490789458194968324537376357281155)
def q11EdgeS003G030082P02LogH2 : Rat := ((5837728321441151392927582955763726424798199326706199331206940469796141710432 : Rat) / 29087853123956896919277915070886961703626594579730386444365091791157049320385)
def q11EdgeS003G030082P02LogH3 : Rat := ((197331204079731385582037933457540680005592787167671 : Rat) / 1376125422013960175221558654130321475330641334576077)
def q11EdgeS003G030082P02LogH4 : Rat := ((46686376088796732845510420 : Rat) / 418522529008626883111656099)
def q11EdgeS003G030082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082P02LogP1 : Rat := ((20430318401774228369601 : Rat) / 4227500293016433162744001)
def q11EdgeS003G030082P02LogP2 : Rat := ((417397909997874661013670508224297022660899201 : Rat) / 17871758727454028249630631871822356822475861488001)
def q11EdgeS003G030082P02LogP3 : Rat := ((8527572201491681861131749332897641972913597474865604140082833588801 : Rat) / 75552865257030901089033545638667432996432713194104899855493744912096232001)
def q11EdgeS003G030082P02LogP4 : Rat := ((174221015270593875898133620188725589027392974811560206841724884003472145689746597882438401 : Rat) / 319399760012329227194487701014993757242033825362132163026632662589000424925937831141406525866976001)
def q11EdgeS003G030082P02LogP5 : Rat := ((3559390814258602909562732522474092816563471177065414839573733511385846508376781840725118546760673643276543448001 : Rat) / 1350262579041500239813837793062537285393581869518927935743299382502048191234320795449836292061151173905935096726101173720001)
def q11EdgeS003G030082P02LogP6 : Rat := ((72719487651653689542687847072002433768724177745362156234794223268904485601396487393936835022338841873454438372149267875713653152617601 : Rat) / 5708235448547067007681093022859704607541646256928989384892861021652474933831317801559442921408672090401028438125650991392123435575739918422016464001)
theorem q11EdgeS003G030082P02LogH6_exact : hsum (q11EdgeS003G030082P02LogY ^ 2) 6 0 = q11EdgeS003G030082P02LogH6 := by
  have hBridge1 : q11EdgeS003G030082P02LogY = N3.frac (-142934664801) (2056088590751) := rfl
  have hInt2 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142934664801 : Int) * (-142934664801 : Int) * (4227500293016433162744001 : Int) = (20430318401774228369601 : Int) * 2056088590751 * 2056088590751 := rfl
  have hBridge6 : (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogY) = N3.frac (20430318401774228369601) (4227500293016433162744001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P02LogY ^ 2) = (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogY) := pow_two q11EdgeS003G030082P02LogY
  have hBridge8 : (q11EdgeS003G030082P02LogY ^ 2) = N3.frac (20430318401774228369601) (4227500293016433162744001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G030082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G030082P02LogH5_exact : hsum (q11EdgeS003G030082P02LogY ^ 2) 5 1 = q11EdgeS003G030082P02LogH5 := by
  have hBridge1 : q11EdgeS003G030082P02LogY = N3.frac (-142934664801) (2056088590751) := rfl
  have hInt2 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142934664801 : Int) * (-142934664801 : Int) * (4227500293016433162744001 : Int) = (20430318401774228369601 : Int) * 2056088590751 * 2056088590751 := rfl
  have hBridge6 : (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogY) = N3.frac (20430318401774228369601) (4227500293016433162744001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P02LogY ^ 2) = (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogY) := pow_two q11EdgeS003G030082P02LogY
  have hBridge8 : (q11EdgeS003G030082P02LogY ^ 2) = N3.frac (20430318401774228369601) (4227500293016433162744001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20430318401774228369601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4227500293016433162744001 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G030082P02LogY ^ 2) * q11EdgeS003G030082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082P02LogY ^ 2) * q11EdgeS003G030082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082P02LogY ^ 2) * q11EdgeS003G030082P02LogH6)) = q11EdgeS003G030082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P02LogY ^ 2) 5 0 q11EdgeS003G030082P02LogH6 q11EdgeS003G030082P02LogH5 q11EdgeS003G030082P02LogH6_exact hBridge32
theorem q11EdgeS003G030082P02LogH4_exact : hsum (q11EdgeS003G030082P02LogY ^ 2) 4 2 = q11EdgeS003G030082P02LogH4 := by
  have hBridge1 : q11EdgeS003G030082P02LogY = N3.frac (-142934664801) (2056088590751) := rfl
  have hInt2 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142934664801 : Int) * (-142934664801 : Int) * (4227500293016433162744001 : Int) = (20430318401774228369601 : Int) * 2056088590751 * 2056088590751 := rfl
  have hBridge6 : (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogY) = N3.frac (20430318401774228369601) (4227500293016433162744001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P02LogY ^ 2) = (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogY) := pow_two q11EdgeS003G030082P02LogY
  have hBridge8 : (q11EdgeS003G030082P02LogY ^ 2) = N3.frac (20430318401774228369601) (4227500293016433162744001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P02LogH4 = N3.frac (46686376088796732845510420) (418522529008626883111656099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46502503223180764790184011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20430318401774228369601 : Int) * (1 : Int) * (46502503223180764790184011 : Int) = (20430318401774228369601 : Int) * 4227500293016433162744001 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G030082P02LogY ^ 2) * q11EdgeS003G030082P02LogH5) = N3.frac (20430318401774228369601) (46502503223180764790184011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46502503223180764790184011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (418522529008626883111656099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46502503223180764790184011 + (20430318401774228369601 : Int) * 9) * (418522529008626883111656099 : Int) = (46686376088796732845510420 : Int) * 9 * 46502503223180764790184011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082P02LogY ^ 2) * q11EdgeS003G030082P02LogH5)) = N3.frac (46686376088796732845510420) (418522529008626883111656099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (418522529008626883111656099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (418522529008626883111656099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46686376088796732845510420 : Int) * 418522529008626883111656099 = (46686376088796732845510420 : Int) * 418522529008626883111656099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082P02LogY ^ 2) * q11EdgeS003G030082P02LogH5)) = q11EdgeS003G030082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P02LogY ^ 2) 4 1 q11EdgeS003G030082P02LogH5 q11EdgeS003G030082P02LogH4 q11EdgeS003G030082P02LogH5_exact hBridge32
theorem q11EdgeS003G030082P02LogH3_exact : hsum (q11EdgeS003G030082P02LogY ^ 2) 3 3 = q11EdgeS003G030082P02LogH3 := by
  have hBridge1 : q11EdgeS003G030082P02LogY = N3.frac (-142934664801) (2056088590751) := rfl
  have hInt2 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142934664801 : Int) * (-142934664801 : Int) * (4227500293016433162744001 : Int) = (20430318401774228369601 : Int) * 2056088590751 * 2056088590751 := rfl
  have hBridge6 : (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogY) = N3.frac (20430318401774228369601) (4227500293016433162744001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P02LogY ^ 2) = (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogY) := pow_two q11EdgeS003G030082P02LogY
  have hBridge8 : (q11EdgeS003G030082P02LogY ^ 2) = N3.frac (20430318401774228369601) (4227500293016433162744001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P02LogH3 = N3.frac (197331204079731385582037933457540680005592787167671) (1376125422013960175221558654130321475330641334576077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P02LogH4 = N3.frac (46686376088796732845510420) (418522529008626883111656099) := rfl
  have hInt19 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (418522529008626883111656099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (196589346001994310745936950590045925047234476368011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20430318401774228369601 : Int) * (46686376088796732845510420 : Int) * (196589346001994310745936950590045925047234476368011 : Int) = (105979725391010690871568981070679279765472971380 : Int) * 4227500293016433162744001 * 418522529008626883111656099 := rfl
  have hBridge23 : ((q11EdgeS003G030082P02LogY ^ 2) * q11EdgeS003G030082P02LogH4) = N3.frac (105979725391010690871568981070679279765472971380) (196589346001994310745936950590045925047234476368011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (196589346001994310745936950590045925047234476368011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1376125422013960175221558654130321475330641334576077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 196589346001994310745936950590045925047234476368011 + (105979725391010690871568981070679279765472971380 : Int) * 7) * (1376125422013960175221558654130321475330641334576077 : Int) = (197331204079731385582037933457540680005592787167671 : Int) * 7 * 196589346001994310745936950590045925047234476368011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082P02LogY ^ 2) * q11EdgeS003G030082P02LogH4)) = N3.frac (197331204079731385582037933457540680005592787167671) (1376125422013960175221558654130321475330641334576077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1376125422013960175221558654130321475330641334576077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1376125422013960175221558654130321475330641334576077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197331204079731385582037933457540680005592787167671 : Int) * 1376125422013960175221558654130321475330641334576077 = (197331204079731385582037933457540680005592787167671 : Int) * 1376125422013960175221558654130321475330641334576077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082P02LogY ^ 2) * q11EdgeS003G030082P02LogH4)) = q11EdgeS003G030082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P02LogY ^ 2) 3 2 q11EdgeS003G030082P02LogH4 q11EdgeS003G030082P02LogH3 q11EdgeS003G030082P02LogH4_exact hBridge32
theorem q11EdgeS003G030082P02LogH2_exact : hsum (q11EdgeS003G030082P02LogY ^ 2) 2 4 = q11EdgeS003G030082P02LogH2 := by
  have hBridge1 : q11EdgeS003G030082P02LogY = N3.frac (-142934664801) (2056088590751) := rfl
  have hInt2 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142934664801 : Int) * (-142934664801 : Int) * (4227500293016433162744001 : Int) = (20430318401774228369601 : Int) * 2056088590751 * 2056088590751 := rfl
  have hBridge6 : (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogY) = N3.frac (20430318401774228369601) (4227500293016433162744001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P02LogY ^ 2) = (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogY) := pow_two q11EdgeS003G030082P02LogY
  have hBridge8 : (q11EdgeS003G030082P02LogY ^ 2) = N3.frac (20430318401774228369601) (4227500293016433162744001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P02LogH2 = N3.frac (5837728321441151392927582955763726424798199326706199331206940469796141710432) (29087853123956896919277915070886961703626594579730386444365091791157049320385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P02LogH3 = N3.frac (197331204079731385582037933457540680005592787167671) (1376125422013960175221558654130321475330641334576077) := rfl
  have hInt19 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1376125422013960175221558654130321475330641334576077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5817570624791379383855583014177392340725318915946077288873018358231409864077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20430318401774228369601 : Int) * (197331204079731385582037933457540680005592787167671 : Int) * (5817570624791379383855583014177392340725318915946077288873018358231409864077 : Int) = (4031539329954401814399988317266816814576082152024408466784422312946369271 : Int) * 4227500293016433162744001 * 1376125422013960175221558654130321475330641334576077 := rfl
  have hBridge23 : ((q11EdgeS003G030082P02LogY ^ 2) * q11EdgeS003G030082P02LogH3) = N3.frac (4031539329954401814399988317266816814576082152024408466784422312946369271) (5817570624791379383855583014177392340725318915946077288873018358231409864077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5817570624791379383855583014177392340725318915946077288873018358231409864077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29087853123956896919277915070886961703626594579730386444365091791157049320385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5817570624791379383855583014177392340725318915946077288873018358231409864077 + (4031539329954401814399988317266816814576082152024408466784422312946369271 : Int) * 5) * (29087853123956896919277915070886961703626594579730386444365091791157049320385 : Int) = (5837728321441151392927582955763726424798199326706199331206940469796141710432 : Int) * 5 * 5817570624791379383855583014177392340725318915946077288873018358231409864077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082P02LogY ^ 2) * q11EdgeS003G030082P02LogH3)) = N3.frac (5837728321441151392927582955763726424798199326706199331206940469796141710432) (29087853123956896919277915070886961703626594579730386444365091791157049320385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29087853123956896919277915070886961703626594579730386444365091791157049320385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29087853123956896919277915070886961703626594579730386444365091791157049320385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5837728321441151392927582955763726424798199326706199331206940469796141710432 : Int) * 29087853123956896919277915070886961703626594579730386444365091791157049320385 = (5837728321441151392927582955763726424798199326706199331206940469796141710432 : Int) * 29087853123956896919277915070886961703626594579730386444365091791157049320385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082P02LogY ^ 2) * q11EdgeS003G030082P02LogH3)) = q11EdgeS003G030082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P02LogY ^ 2) 2 3 q11EdgeS003G030082P02LogH3 q11EdgeS003G030082P02LogH2 q11EdgeS003G030082P02LogH3_exact hBridge32
theorem q11EdgeS003G030082P02LogH1_exact : hsum (q11EdgeS003G030082P02LogY ^ 2) 1 5 = q11EdgeS003G030082P02LogH1 := by
  have hBridge1 : q11EdgeS003G030082P02LogY = N3.frac (-142934664801) (2056088590751) := rfl
  have hInt2 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142934664801 : Int) * (-142934664801 : Int) * (4227500293016433162744001 : Int) = (20430318401774228369601 : Int) * 2056088590751 * 2056088590751 := rfl
  have hBridge6 : (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogY) = N3.frac (20430318401774228369601) (4227500293016433162744001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P02LogY ^ 2) = (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogY) := pow_two q11EdgeS003G030082P02LogY
  have hBridge8 : (q11EdgeS003G030082P02LogY ^ 2) = N3.frac (20430318401774228369601) (4227500293016433162744001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P02LogH1 = N3.frac (123326707549797045668943879324018221023159984426916040321805437314959345690960789694563132815225893281) (368906722814240257409633294672317789614549068293262648295760725290295490789458194968324537376357281155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P02LogH2 = N3.frac (5837728321441151392927582955763726424798199326706199331206940469796141710432) (29087853123956896919277915070886961703626594579730386444365091791157049320385) := rfl
  have hInt19 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29087853123956896919277915070886961703626594579730386444365091791157049320385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (122968907604746752469877764890772596538183022764420882765253575096765163596486064989441512458785760385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20430318401774228369601 : Int) * (5837728321441151392927582955763726424798199326706199331206940469796141710432 : Int) * (122968907604746752469877764890772596538183022764420882765253575096765163596486064989441512458785760385 : Int) = (119266648350097733022038144415208161658987220831719185517287406064727364824908235040540118813377632 : Int) * 4227500293016433162744001 * 29087853123956896919277915070886961703626594579730386444365091791157049320385 := rfl
  have hBridge23 : ((q11EdgeS003G030082P02LogY ^ 2) * q11EdgeS003G030082P02LogH2) = N3.frac (119266648350097733022038144415208161658987220831719185517287406064727364824908235040540118813377632) (122968907604746752469877764890772596538183022764420882765253575096765163596486064989441512458785760385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (122968907604746752469877764890772596538183022764420882765253575096765163596486064989441512458785760385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (368906722814240257409633294672317789614549068293262648295760725290295490789458194968324537376357281155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 122968907604746752469877764890772596538183022764420882765253575096765163596486064989441512458785760385 + (119266648350097733022038144415208161658987220831719185517287406064727364824908235040540118813377632 : Int) * 3) * (368906722814240257409633294672317789614549068293262648295760725290295490789458194968324537376357281155 : Int) = (123326707549797045668943879324018221023159984426916040321805437314959345690960789694563132815225893281 : Int) * 3 * 122968907604746752469877764890772596538183022764420882765253575096765163596486064989441512458785760385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082P02LogY ^ 2) * q11EdgeS003G030082P02LogH2)) = N3.frac (123326707549797045668943879324018221023159984426916040321805437314959345690960789694563132815225893281) (368906722814240257409633294672317789614549068293262648295760725290295490789458194968324537376357281155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (368906722814240257409633294672317789614549068293262648295760725290295490789458194968324537376357281155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (368906722814240257409633294672317789614549068293262648295760725290295490789458194968324537376357281155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (123326707549797045668943879324018221023159984426916040321805437314959345690960789694563132815225893281 : Int) * 368906722814240257409633294672317789614549068293262648295760725290295490789458194968324537376357281155 = (123326707549797045668943879324018221023159984426916040321805437314959345690960789694563132815225893281 : Int) * 368906722814240257409633294672317789614549068293262648295760725290295490789458194968324537376357281155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082P02LogY ^ 2) * q11EdgeS003G030082P02LogH2)) = q11EdgeS003G030082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P02LogY ^ 2) 1 4 q11EdgeS003G030082P02LogH2 q11EdgeS003G030082P02LogH1 q11EdgeS003G030082P02LogH2_exact hBridge32
theorem q11EdgeS003G030082P02LogH0_exact : hsum (q11EdgeS003G030082P02LogY ^ 2) 0 6 = q11EdgeS003G030082P02LogH0 := by
  have hBridge1 : q11EdgeS003G030082P02LogY = N3.frac (-142934664801) (2056088590751) := rfl
  have hInt2 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142934664801 : Int) * (-142934664801 : Int) * (4227500293016433162744001 : Int) = (20430318401774228369601 : Int) * 2056088590751 * 2056088590751 := rfl
  have hBridge6 : (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogY) = N3.frac (20430318401774228369601) (4227500293016433162744001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P02LogY ^ 2) = (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogY) := pow_two q11EdgeS003G030082P02LogY
  have hBridge8 : (q11EdgeS003G030082P02LogY ^ 2) = N3.frac (20430318401774228369601) (4227500293016433162744001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P02LogH0 = N3.frac (520690960898539208075547617061135696829968137497542879872861087377874064342526190935656383996549721139639669482290441032384012) (519851092930977592328327550329076854876529019764787255261170262263288553625213506248186972443543201953785012239548951882200385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P02LogH1 = N3.frac (123326707549797045668943879324018221023159984426916040321805437314959345690960789694563132815225893281) (368906722814240257409633294672317789614549068293262648295760725290295490789458194968324537376357281155) := rfl
  have hInt19 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (368906722814240257409633294672317789614549068293262648295760725290295490789458194968324537376357281155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (519851092930977592328327550329076854876529019764787255261170262263288553625213506248186972443543201953785012239548951882200385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20430318401774228369601 : Int) * (123326707549797045668943879324018221023159984426916040321805437314959345690960789694563132815225893281 : Int) * (519851092930977592328327550329076854876529019764787255261170262263288553625213506248186972443543201953785012239548951882200385 : Int) = (839867967561615747220066732058841953439117732755624611690825114585510717312684687469411553006519185854657242741489150183627 : Int) * 4227500293016433162744001 * 368906722814240257409633294672317789614549068293262648295760725290295490789458194968324537376357281155 := rfl
  have hBridge23 : ((q11EdgeS003G030082P02LogY ^ 2) * q11EdgeS003G030082P02LogH1) = N3.frac (839867967561615747220066732058841953439117732755624611690825114585510717312684687469411553006519185854657242741489150183627) (519851092930977592328327550329076854876529019764787255261170262263288553625213506248186972443543201953785012239548951882200385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (519851092930977592328327550329076854876529019764787255261170262263288553625213506248186972443543201953785012239548951882200385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (519851092930977592328327550329076854876529019764787255261170262263288553625213506248186972443543201953785012239548951882200385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 519851092930977592328327550329076854876529019764787255261170262263288553625213506248186972443543201953785012239548951882200385 + (839867967561615747220066732058841953439117732755624611690825114585510717312684687469411553006519185854657242741489150183627 : Int) * 1) * (519851092930977592328327550329076854876529019764787255261170262263288553625213506248186972443543201953785012239548951882200385 : Int) = (520690960898539208075547617061135696829968137497542879872861087377874064342526190935656383996549721139639669482290441032384012 : Int) * 1 * 519851092930977592328327550329076854876529019764787255261170262263288553625213506248186972443543201953785012239548951882200385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082P02LogY ^ 2) * q11EdgeS003G030082P02LogH1)) = N3.frac (520690960898539208075547617061135696829968137497542879872861087377874064342526190935656383996549721139639669482290441032384012) (519851092930977592328327550329076854876529019764787255261170262263288553625213506248186972443543201953785012239548951882200385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (519851092930977592328327550329076854876529019764787255261170262263288553625213506248186972443543201953785012239548951882200385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (519851092930977592328327550329076854876529019764787255261170262263288553625213506248186972443543201953785012239548951882200385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (520690960898539208075547617061135696829968137497542879872861087377874064342526190935656383996549721139639669482290441032384012 : Int) * 519851092930977592328327550329076854876529019764787255261170262263288553625213506248186972443543201953785012239548951882200385 = (520690960898539208075547617061135696829968137497542879872861087377874064342526190935656383996549721139639669482290441032384012 : Int) * 519851092930977592328327550329076854876529019764787255261170262263288553625213506248186972443543201953785012239548951882200385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082P02LogY ^ 2) * q11EdgeS003G030082P02LogH1)) = q11EdgeS003G030082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P02LogY ^ 2) 0 5 q11EdgeS003G030082P02LogH1 q11EdgeS003G030082P02LogH0 q11EdgeS003G030082P02LogH1_exact hBridge32
theorem q11EdgeS003G030082P02LogP0_exact : (q11EdgeS003G030082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G030082P02LogP0 := by
  have hBridge1 : q11EdgeS003G030082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G030082P02LogP1_exact : (q11EdgeS003G030082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G030082P02LogP1 := by
  have hBridge1 : q11EdgeS003G030082P02LogP1 = N3.frac (20430318401774228369601) (4227500293016433162744001) := rfl
  have hBridge2 : q11EdgeS003G030082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082P02LogY = N3.frac (-142934664801) (2056088590751) := rfl
  have hInt4 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142934664801 : Int) * (-142934664801 : Int) * (4227500293016433162744001 : Int) = (20430318401774228369601 : Int) * 2056088590751 * 2056088590751 := rfl
  have hBridge8 : (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogY) = N3.frac (20430318401774228369601) (4227500293016433162744001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P02LogY ^ 2) = (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogY) := pow_two q11EdgeS003G030082P02LogY
  have hBridge10 : (q11EdgeS003G030082P02LogY ^ 2) = N3.frac (20430318401774228369601) (4227500293016433162744001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (20430318401774228369601 : Int) * (4227500293016433162744001 : Int) = (20430318401774228369601 : Int) * 1 * 4227500293016433162744001 := rfl
  have hBridge15 : (q11EdgeS003G030082P02LogP0 * (q11EdgeS003G030082P02LogY ^ 2)) = N3.frac (20430318401774228369601) (4227500293016433162744001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20430318401774228369601 : Int) * 4227500293016433162744001 = (20430318401774228369601 : Int) * 4227500293016433162744001 := rfl
  have hBridge19 : (q11EdgeS003G030082P02LogP0 * (q11EdgeS003G030082P02LogY ^ 2)) = q11EdgeS003G030082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P02LogY ^ 2) 0 q11EdgeS003G030082P02LogP0 q11EdgeS003G030082P02LogP1 q11EdgeS003G030082P02LogP0_exact hBridge19
theorem q11EdgeS003G030082P02LogP2_exact : (q11EdgeS003G030082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G030082P02LogP2 := by
  have hBridge1 : q11EdgeS003G030082P02LogP2 = N3.frac (417397909997874661013670508224297022660899201) (17871758727454028249630631871822356822475861488001) := rfl
  have hBridge2 : q11EdgeS003G030082P02LogP1 = N3.frac (20430318401774228369601) (4227500293016433162744001) := rfl
  have hBridge3 : q11EdgeS003G030082P02LogY = N3.frac (-142934664801) (2056088590751) := rfl
  have hInt4 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142934664801 : Int) * (-142934664801 : Int) * (4227500293016433162744001 : Int) = (20430318401774228369601 : Int) * 2056088590751 * 2056088590751 := rfl
  have hBridge8 : (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogY) = N3.frac (20430318401774228369601) (4227500293016433162744001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P02LogY ^ 2) = (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogY) := pow_two q11EdgeS003G030082P02LogY
  have hBridge10 : (q11EdgeS003G030082P02LogY ^ 2) = N3.frac (20430318401774228369601) (4227500293016433162744001) := hBridge9.trans hBridge8
  have hInt11 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17871758727454028249630631871822356822475861488001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20430318401774228369601 : Int) * (20430318401774228369601 : Int) * (17871758727454028249630631871822356822475861488001 : Int) = (417397909997874661013670508224297022660899201 : Int) * 4227500293016433162744001 * 4227500293016433162744001 := rfl
  have hBridge15 : (q11EdgeS003G030082P02LogP1 * (q11EdgeS003G030082P02LogY ^ 2)) = N3.frac (417397909997874661013670508224297022660899201) (17871758727454028249630631871822356822475861488001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17871758727454028249630631871822356822475861488001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17871758727454028249630631871822356822475861488001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (417397909997874661013670508224297022660899201 : Int) * 17871758727454028249630631871822356822475861488001 = (417397909997874661013670508224297022660899201 : Int) * 17871758727454028249630631871822356822475861488001 := rfl
  have hBridge19 : (q11EdgeS003G030082P02LogP1 * (q11EdgeS003G030082P02LogY ^ 2)) = q11EdgeS003G030082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P02LogY ^ 2) 1 q11EdgeS003G030082P02LogP1 q11EdgeS003G030082P02LogP2 q11EdgeS003G030082P02LogP1_exact hBridge19
theorem q11EdgeS003G030082P02LogP3_exact : (q11EdgeS003G030082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G030082P02LogP3 := by
  have hBridge1 : q11EdgeS003G030082P02LogP3 = N3.frac (8527572201491681861131749332897641972913597474865604140082833588801) (75552865257030901089033545638667432996432713194104899855493744912096232001) := rfl
  have hBridge2 : q11EdgeS003G030082P02LogP2 = N3.frac (417397909997874661013670508224297022660899201) (17871758727454028249630631871822356822475861488001) := rfl
  have hBridge3 : q11EdgeS003G030082P02LogY = N3.frac (-142934664801) (2056088590751) := rfl
  have hInt4 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142934664801 : Int) * (-142934664801 : Int) * (4227500293016433162744001 : Int) = (20430318401774228369601 : Int) * 2056088590751 * 2056088590751 := rfl
  have hBridge8 : (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogY) = N3.frac (20430318401774228369601) (4227500293016433162744001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P02LogY ^ 2) = (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogY) := pow_two q11EdgeS003G030082P02LogY
  have hBridge10 : (q11EdgeS003G030082P02LogY ^ 2) = N3.frac (20430318401774228369601) (4227500293016433162744001) := hBridge9.trans hBridge8
  have hInt11 : (17871758727454028249630631871822356822475861488001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (75552865257030901089033545638667432996432713194104899855493744912096232001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (417397909997874661013670508224297022660899201 : Int) * (20430318401774228369601 : Int) * (75552865257030901089033545638667432996432713194104899855493744912096232001 : Int) = (8527572201491681861131749332897641972913597474865604140082833588801 : Int) * 17871758727454028249630631871822356822475861488001 * 4227500293016433162744001 := rfl
  have hBridge15 : (q11EdgeS003G030082P02LogP2 * (q11EdgeS003G030082P02LogY ^ 2)) = N3.frac (8527572201491681861131749332897641972913597474865604140082833588801) (75552865257030901089033545638667432996432713194104899855493744912096232001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (75552865257030901089033545638667432996432713194104899855493744912096232001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (75552865257030901089033545638667432996432713194104899855493744912096232001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8527572201491681861131749332897641972913597474865604140082833588801 : Int) * 75552865257030901089033545638667432996432713194104899855493744912096232001 = (8527572201491681861131749332897641972913597474865604140082833588801 : Int) * 75552865257030901089033545638667432996432713194104899855493744912096232001 := rfl
  have hBridge19 : (q11EdgeS003G030082P02LogP2 * (q11EdgeS003G030082P02LogY ^ 2)) = q11EdgeS003G030082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P02LogY ^ 2) 2 q11EdgeS003G030082P02LogP2 q11EdgeS003G030082P02LogP3 q11EdgeS003G030082P02LogP2_exact hBridge19
theorem q11EdgeS003G030082P02LogP4_exact : (q11EdgeS003G030082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G030082P02LogP4 := by
  have hBridge1 : q11EdgeS003G030082P02LogP4 = N3.frac (174221015270593875898133620188725589027392974811560206841724884003472145689746597882438401) (319399760012329227194487701014993757242033825362132163026632662589000424925937831141406525866976001) := rfl
  have hBridge2 : q11EdgeS003G030082P02LogP3 = N3.frac (8527572201491681861131749332897641972913597474865604140082833588801) (75552865257030901089033545638667432996432713194104899855493744912096232001) := rfl
  have hBridge3 : q11EdgeS003G030082P02LogY = N3.frac (-142934664801) (2056088590751) := rfl
  have hInt4 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142934664801 : Int) * (-142934664801 : Int) * (4227500293016433162744001 : Int) = (20430318401774228369601 : Int) * 2056088590751 * 2056088590751 := rfl
  have hBridge8 : (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogY) = N3.frac (20430318401774228369601) (4227500293016433162744001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P02LogY ^ 2) = (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogY) := pow_two q11EdgeS003G030082P02LogY
  have hBridge10 : (q11EdgeS003G030082P02LogY ^ 2) = N3.frac (20430318401774228369601) (4227500293016433162744001) := hBridge9.trans hBridge8
  have hInt11 : (75552865257030901089033545638667432996432713194104899855493744912096232001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (319399760012329227194487701014993757242033825362132163026632662589000424925937831141406525866976001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8527572201491681861131749332897641972913597474865604140082833588801 : Int) * (20430318401774228369601 : Int) * (319399760012329227194487701014993757242033825362132163026632662589000424925937831141406525866976001 : Int) = (174221015270593875898133620188725589027392974811560206841724884003472145689746597882438401 : Int) * 75552865257030901089033545638667432996432713194104899855493744912096232001 * 4227500293016433162744001 := rfl
  have hBridge15 : (q11EdgeS003G030082P02LogP3 * (q11EdgeS003G030082P02LogY ^ 2)) = N3.frac (174221015270593875898133620188725589027392974811560206841724884003472145689746597882438401) (319399760012329227194487701014993757242033825362132163026632662589000424925937831141406525866976001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (319399760012329227194487701014993757242033825362132163026632662589000424925937831141406525866976001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (319399760012329227194487701014993757242033825362132163026632662589000424925937831141406525866976001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (174221015270593875898133620188725589027392974811560206841724884003472145689746597882438401 : Int) * 319399760012329227194487701014993757242033825362132163026632662589000424925937831141406525866976001 = (174221015270593875898133620188725589027392974811560206841724884003472145689746597882438401 : Int) * 319399760012329227194487701014993757242033825362132163026632662589000424925937831141406525866976001 := rfl
  have hBridge19 : (q11EdgeS003G030082P02LogP3 * (q11EdgeS003G030082P02LogY ^ 2)) = q11EdgeS003G030082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P02LogY ^ 2) 3 q11EdgeS003G030082P02LogP3 q11EdgeS003G030082P02LogP4 q11EdgeS003G030082P02LogP3_exact hBridge19
theorem q11EdgeS003G030082P02LogP5_exact : (q11EdgeS003G030082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G030082P02LogP5 := by
  have hBridge1 : q11EdgeS003G030082P02LogP5 = N3.frac (3559390814258602909562732522474092816563471177065414839573733511385846508376781840725118546760673643276543448001) (1350262579041500239813837793062537285393581869518927935743299382502048191234320795449836292061151173905935096726101173720001) := rfl
  have hBridge2 : q11EdgeS003G030082P02LogP4 = N3.frac (174221015270593875898133620188725589027392974811560206841724884003472145689746597882438401) (319399760012329227194487701014993757242033825362132163026632662589000424925937831141406525866976001) := rfl
  have hBridge3 : q11EdgeS003G030082P02LogY = N3.frac (-142934664801) (2056088590751) := rfl
  have hInt4 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142934664801 : Int) * (-142934664801 : Int) * (4227500293016433162744001 : Int) = (20430318401774228369601 : Int) * 2056088590751 * 2056088590751 := rfl
  have hBridge8 : (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogY) = N3.frac (20430318401774228369601) (4227500293016433162744001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P02LogY ^ 2) = (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogY) := pow_two q11EdgeS003G030082P02LogY
  have hBridge10 : (q11EdgeS003G030082P02LogY ^ 2) = N3.frac (20430318401774228369601) (4227500293016433162744001) := hBridge9.trans hBridge8
  have hInt11 : (319399760012329227194487701014993757242033825362132163026632662589000424925937831141406525866976001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1350262579041500239813837793062537285393581869518927935743299382502048191234320795449836292061151173905935096726101173720001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (174221015270593875898133620188725589027392974811560206841724884003472145689746597882438401 : Int) * (20430318401774228369601 : Int) * (1350262579041500239813837793062537285393581869518927935743299382502048191234320795449836292061151173905935096726101173720001 : Int) = (3559390814258602909562732522474092816563471177065414839573733511385846508376781840725118546760673643276543448001 : Int) * 319399760012329227194487701014993757242033825362132163026632662589000424925937831141406525866976001 * 4227500293016433162744001 := rfl
  have hBridge15 : (q11EdgeS003G030082P02LogP4 * (q11EdgeS003G030082P02LogY ^ 2)) = N3.frac (3559390814258602909562732522474092816563471177065414839573733511385846508376781840725118546760673643276543448001) (1350262579041500239813837793062537285393581869518927935743299382502048191234320795449836292061151173905935096726101173720001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1350262579041500239813837793062537285393581869518927935743299382502048191234320795449836292061151173905935096726101173720001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1350262579041500239813837793062537285393581869518927935743299382502048191234320795449836292061151173905935096726101173720001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3559390814258602909562732522474092816563471177065414839573733511385846508376781840725118546760673643276543448001 : Int) * 1350262579041500239813837793062537285393581869518927935743299382502048191234320795449836292061151173905935096726101173720001 = (3559390814258602909562732522474092816563471177065414839573733511385846508376781840725118546760673643276543448001 : Int) * 1350262579041500239813837793062537285393581869518927935743299382502048191234320795449836292061151173905935096726101173720001 := rfl
  have hBridge19 : (q11EdgeS003G030082P02LogP4 * (q11EdgeS003G030082P02LogY ^ 2)) = q11EdgeS003G030082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P02LogY ^ 2) 4 q11EdgeS003G030082P02LogP4 q11EdgeS003G030082P02LogP5 q11EdgeS003G030082P02LogP4_exact hBridge19
theorem q11EdgeS003G030082P02LogP6_exact : (q11EdgeS003G030082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G030082P02LogP6 := by
  have hBridge1 : q11EdgeS003G030082P02LogP6 = N3.frac (72719487651653689542687847072002433768724177745362156234794223268904485601396487393936835022338841873454438372149267875713653152617601) (5708235448547067007681093022859704607541646256928989384892861021652474933831317801559442921408672090401028438125650991392123435575739918422016464001) := rfl
  have hBridge2 : q11EdgeS003G030082P02LogP5 = N3.frac (3559390814258602909562732522474092816563471177065414839573733511385846508376781840725118546760673643276543448001) (1350262579041500239813837793062537285393581869518927935743299382502048191234320795449836292061151173905935096726101173720001) := rfl
  have hBridge3 : q11EdgeS003G030082P02LogY = N3.frac (-142934664801) (2056088590751) := rfl
  have hInt4 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142934664801 : Int) * (-142934664801 : Int) * (4227500293016433162744001 : Int) = (20430318401774228369601 : Int) * 2056088590751 * 2056088590751 := rfl
  have hBridge8 : (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogY) = N3.frac (20430318401774228369601) (4227500293016433162744001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P02LogY ^ 2) = (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogY) := pow_two q11EdgeS003G030082P02LogY
  have hBridge10 : (q11EdgeS003G030082P02LogY ^ 2) = N3.frac (20430318401774228369601) (4227500293016433162744001) := hBridge9.trans hBridge8
  have hInt11 : (1350262579041500239813837793062537285393581869518927935743299382502048191234320795449836292061151173905935096726101173720001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5708235448547067007681093022859704607541646256928989384892861021652474933831317801559442921408672090401028438125650991392123435575739918422016464001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3559390814258602909562732522474092816563471177065414839573733511385846508376781840725118546760673643276543448001 : Int) * (20430318401774228369601 : Int) * (5708235448547067007681093022859704607541646256928989384892861021652474933831317801559442921408672090401028438125650991392123435575739918422016464001 : Int) = (72719487651653689542687847072002433768724177745362156234794223268904485601396487393936835022338841873454438372149267875713653152617601 : Int) * 1350262579041500239813837793062537285393581869518927935743299382502048191234320795449836292061151173905935096726101173720001 * 4227500293016433162744001 := rfl
  have hBridge15 : (q11EdgeS003G030082P02LogP5 * (q11EdgeS003G030082P02LogY ^ 2)) = N3.frac (72719487651653689542687847072002433768724177745362156234794223268904485601396487393936835022338841873454438372149267875713653152617601) (5708235448547067007681093022859704607541646256928989384892861021652474933831317801559442921408672090401028438125650991392123435575739918422016464001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5708235448547067007681093022859704607541646256928989384892861021652474933831317801559442921408672090401028438125650991392123435575739918422016464001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5708235448547067007681093022859704607541646256928989384892861021652474933831317801559442921408672090401028438125650991392123435575739918422016464001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72719487651653689542687847072002433768724177745362156234794223268904485601396487393936835022338841873454438372149267875713653152617601 : Int) * 5708235448547067007681093022859704607541646256928989384892861021652474933831317801559442921408672090401028438125650991392123435575739918422016464001 = (72719487651653689542687847072002433768724177745362156234794223268904485601396487393936835022338841873454438372149267875713653152617601 : Int) * 5708235448547067007681093022859704607541646256928989384892861021652474933831317801559442921408672090401028438125650991392123435575739918422016464001 := rfl
  have hBridge19 : (q11EdgeS003G030082P02LogP5 * (q11EdgeS003G030082P02LogY ^ 2)) = q11EdgeS003G030082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P02LogY ^ 2) 5 q11EdgeS003G030082P02LogP5 q11EdgeS003G030082P02LogP6 q11EdgeS003G030082P02LogP5_exact hBridge19
def q11EdgeS003G030082P02LogPositive : QI := ⟨((685564314999 : Rat) / 549755813888), ((85695539375 : Rat) / 68719476736)⟩
theorem q11EdgeS003G030082P02LogPositive_exact : logPos q11EdgeS003G030082P02LogArgument q11EdgeS003G030082P02LogK = q11EdgeS003G030082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G030082P02LogArgument q11EdgeS003G030082P02LogK q11EdgeS003G030082P02LogDown q11EdgeS003G030082P02LogUp q11EdgeS003G030082P02LogY q11EdgeS003G030082P02LogH0 q11EdgeS003G030082P02LogP6 q11EdgeS003G030082P02LogPositive
    q11EdgeS003G030082P02LogDown_exact q11EdgeS003G030082P02LogUp_exact q11EdgeS003G030082P02LogY_exact q11EdgeS003G030082P02LogH0_exact q11EdgeS003G030082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P02LogDown = N3.frac (956576962975) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G030082P02LogUp = N3.frac (29893030093) (34359738368) := rfl
  have hBridge6 : q11EdgeS003G030082P02LogY = N3.frac (-142934664801) (2056088590751) := rfl
  have hBridge7 : q11EdgeS003G030082P02LogH0 = N3.frac (520690960898539208075547617061135696829968137497542879872861087377874064342526190935656383996549721139639669482290441032384012) (519851092930977592328327550329076854876529019764787255261170262263288553625213506248186972443543201953785012239548951882200385) := rfl
  have hBridge8 : q11EdgeS003G030082P02LogP6 = N3.frac (72719487651653689542687847072002433768724177745362156234794223268904485601396487393936835022338841873454438372149267875713653152617601) (5708235448547067007681093022859704607541646256928989384892861021652474933831317801559442921408672090401028438125650991392123435575739918422016464001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (956576962975 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 956576962974 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G030082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2056088590751 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2056088590750 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-142934664801 : Int) * 1 < (0 : Int) * 2056088590751 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142934664800 rfl
  have hBridge16 : q11EdgeS003G030082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G030082P02LogY) = N3.frac (142934664801) (2056088590751) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-142934664801) (2056088590751))
  have hInt18 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (519851092930977592328327550329076854876529019764787255261170262263288553625213506248186972443543201953785012239548951882200385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1068859901064820855923109981852839656841853894354536853163264874987994037946134330283326285420202013014344015646039490903352498555639639135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-142934664801 : Int) * (520690960898539208075547617061135696829968137497542879872861087377874064342526190935656383996549721139639669482290441032384012 : Int) * (1068859901064820855923109981852839656841853894354536853163264874987994037946134330283326285420202013014344015646039490903352498555639639135 : Int) = (-74424787960943299476834390929147739550767054024721570495751609021192801410790487550951369805462575131624419871373613394690265141131561612 : Int) * 2056088590751 * 519851092930977592328327550329076854876529019764787255261170262263288553625213506248186972443543201953785012239548951882200385 := rfl
  have hBridge22 : (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogH0) = N3.frac (-74424787960943299476834390929147739550767054024721570495751609021192801410790487550951369805462575131624419871373613394690265141131561612) (1068859901064820855923109981852839656841853894354536853163264874987994037946134330283326285420202013014344015646039490903352498555639639135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1068859901064820855923109981852839656841853894354536853163264874987994037946134330283326285420202013014344015646039490903352498555639639135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1068859901064820855923109981852839656841853894354536853163264874987994037946134330283326285420202013014344015646039490903352498555639639135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-74424787960943299476834390929147739550767054024721570495751609021192801410790487550951369805462575131624419871373613394690265141131561612 : Int) * (1068859901064820855923109981852839656841853894354536853163264874987994037946134330283326285420202013014344015646039490903352498555639639135 : Int) = (-148849575921886598953668781858295479101534108049443140991503218042385602821580975101902739610925150263248839742747226789380530282263123224 : Int) * 1 * 1068859901064820855923109981852839656841853894354536853163264874987994037946134330283326285420202013014344015646039490903352498555639639135 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogH0)) = N3.frac (-148849575921886598953668781858295479101534108049443140991503218042385602821580975101902739610925150263248839742747226789380530282263123224) (1068859901064820855923109981852839656841853894354536853163264874987994037946134330283326285420202013014344015646039490903352498555639639135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5708235448547067007681093022859704607541646256928989384892861021652474933831317801559442921408672090401028438125650991392123435575739918422016464001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11736637779078041374317385045798948674504444978951679853463000947129935283972586191757574466435779046102915835786844346755897106294363627192419535159536213054751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (142934664801 : Int) * (72719487651653689542687847072002433768724177745362156234794223268904485601396487393936835022338841873454438372149267875713653152617601 : Int) * (11736637779078041374317385045798948674504444978951679853463000947129935283972586191757574466435779046102915835786844346755897106294363627192419535159536213054751 : Int) = (10394135591989578768119006401813017182588793503457683733770904556152017135920937823151183553684839710224753008668867697752688342028573694667762401 : Int) * 2056088590751 * 5708235448547067007681093022859704607541646256928989384892861021652474933831317801559442921408672090401028438125650991392123435575739918422016464001 := rfl
  have hBridge32 : ((-q11EdgeS003G030082P02LogY) * q11EdgeS003G030082P02LogP6) = N3.frac (10394135591989578768119006401813017182588793503457683733770904556152017135920937823151183553684839710224753008668867697752688342028573694667762401) (11736637779078041374317385045798948674504444978951679853463000947129935283972586191757574466435779046102915835786844346755897106294363627192419535159536213054751) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2056088590751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-142934664801 : Int) * (-142934664801 : Int) * (4227500293016433162744001 : Int) = (20430318401774228369601 : Int) * 2056088590751 * 2056088590751 := rfl
  have hBridge37 : (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogY) = N3.frac (20430318401774228369601) (4227500293016433162744001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G030082P02LogY ^ 2) = (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogY) := pow_two q11EdgeS003G030082P02LogY
  have hBridge39 : (q11EdgeS003G030082P02LogY ^ 2) = N3.frac (20430318401774228369601) (4227500293016433162744001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4227500293016433162744001 - (20430318401774228369601 : Int) * 1) * (4227500293016433162744001 : Int) = (4207069974614658934374400 : Int) * 1 * 4227500293016433162744001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G030082P02LogY ^ 2)) = N3.frac (4207069974614658934374400) (4227500293016433162744001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (11736637779078041374317385045798948674504444978951679853463000947129935283972586191757574466435779046102915835786844346755897106294363627192419535159536213054751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4227500293016433162744001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (11679917913868578541369157029906758189100948911654501284230953022457763224359190695229642527054731968300369901756917940874246199661673826887571449943104579174400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4207069974614658934374400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (10394135591989578768119006401813017182588793503457683733770904556152017135920937823151183553684839710224753008668867697752688342028573694667762401 : Int) * 4227500293016433162744001 * (11679917913868578541369157029906758189100948911654501284230953022457763224359190695229642527054731968300369901756917940874246199661673826887571449943104579174400 : Int) = (10394135591989578768119006401813017182588793503457683733770904556152017135920937823151183553684839710224753008668867697752688342028573694667762401 : Int) * 11736637779078041374317385045798948674504444978951679853463000947129935283972586191757574466435779046102915835786844346755897106294363627192419535159536213054751 * (4207069974614658934374400 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G030082P02LogY) * q11EdgeS003G030082P02LogP6) / ((1 : Rat) - (q11EdgeS003G030082P02LogY ^ 2))) = N3.frac (10394135591989578768119006401813017182588793503457683733770904556152017135920937823151183553684839710224753008668867697752688342028573694667762401) (11679917913868578541369157029906758189100948911654501284230953022457763224359190695229642527054731968300369901756917940874246199661673826887571449943104579174400) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (11679917913868578541369157029906758189100948911654501284230953022457763224359190695229642527054731968300369901756917940874246199661673826887571449943104579174400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (5839958956934289270684578514953379094550474455827250642115476511228881612179595347614821263527365984150184950878458970437123099830836913443785724971552289587200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (10394135591989578768119006401813017182588793503457683733770904556152017135920937823151183553684839710224753008668867697752688342028573694667762401 : Int) * (5839958956934289270684578514953379094550474455827250642115476511228881612179595347614821263527365984150184950878458970437123099830836913443785724971552289587200 : Int) = (10394135591989578768119006401813017182588793503457683733770904556152017135920937823151183553684839710224753008668867697752688342028573694667762401 : Int) * 1 * 11679917913868578541369157029906758189100948911654501284230953022457763224359190695229642527054731968300369901756917940874246199661673826887571449943104579174400 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G030082P02LogY) * q11EdgeS003G030082P02LogP6) / ((1 : Rat) - (q11EdgeS003G030082P02LogY ^ 2)))) = N3.frac (10394135591989578768119006401813017182588793503457683733770904556152017135920937823151183553684839710224753008668867697752688342028573694667762401) (5839958956934289270684578514953379094550474455827250642115476511228881612179595347614821263527365984150184950878458970437123099830836913443785724971552289587200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G030082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G030082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G030082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G030082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((29893030093 : Int) * 1099511627776 - (956576962975 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G030082P02LogUp - q11EdgeS003G030082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (956576962975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (956576962975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (956576962975 : Int) = (1 : Int) * 1099511627776 * (956576962975 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G030082P02LogUp - q11EdgeS003G030082P02LogDown) / q11EdgeS003G030082P02LogDown) = N3.frac (1) (956576962975) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1068859901064820855923109981852839656841853894354536853163264874987994037946134330283326285420202013014344015646039490903352498555639639135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5839958956934289270684578514953379094550474455827250642115476511228881612179595347614821263527365984150184950878458970437123099830836913443785724971552289587200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (449676839683940273842712545651410190280386533098698299442891691364623884137828841766341237291607180779564241217641340723658478686974442335171500822809526298214400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-148849575921886598953668781858295479101534108049443140991503218042385602821580975101902739610925150263248839742747226789380530282263123224 : Int) * 5839958956934289270684578514953379094550474455827250642115476511228881612179595347614821263527365984150184950878458970437123099830836913443785724971552289587200 - (10394135591989578768119006401813017182588793503457683733770904556152017135920937823151183553684839710224753008668867697752688342028573694667762401 : Int) * 1068859901064820855923109981852839656841853894354536853163264874987994037946134330283326285420202013014344015646039490903352498555639639135) * (449676839683940273842712545651410190280386533098698299442891691364623884137828841766341237291607180779564241217641340723658478686974442335171500822809526298214400 : Int) = (-62622058159510220509359374667974419607729006950422859925052535055613111560379234289638078925480346482437194002355534262876213628833564102677047914379869072811437 : Int) * 1068859901064820855923109981852839656841853894354536853163264874987994037946134330283326285420202013014344015646039490903352498555639639135 * 5839958956934289270684578514953379094550474455827250642115476511228881612179595347614821263527365984150184950878458970437123099830836913443785724971552289587200 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082P02LogY) * q11EdgeS003G030082P02LogP6) / ((1 : Rat) - (q11EdgeS003G030082P02LogY ^ 2))))) = N3.frac (-62622058159510220509359374667974419607729006950422859925052535055613111560379234289638078925480346482437194002355534262876213628833564102677047914379869072811437) (449676839683940273842712545651410190280386533098698299442891691364623884137828841766341237291607180779564241217641340723658478686974442335171500822809526298214400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G030082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (449676839683940273842712545651410190280386533098698299442891691364623884137828841766341237291607180779564241217641340723658478686974442335171500822809526298214400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8576905053786092259268046296146587186439257299398389805658181979458310778385712466551613565284865966407093834259821714852494786967743727401189819770994688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-62622058159510220509359374667974419607729006950422859925052535055613111560379234289638078925480346482437194002355534262876213628833564102677047914379869072811437 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 449676839683940273842712545651410190280386533098698299442891691364623884137828841766341237291607180779564241217641340723658478686974442335171500822809526298214400) * (8576905053786092259268046296146587186439257299398389805658181979458310778385712466551613565284865966407093834259821714852494786967743727401189819770994688000000000000000000000 : Int) = (10695694141779885062496449217129303534607522890894540452172096651782781528967894120009290205424837444883047497806634855713879865302632329024185968606826719067603385532411988167 : Int) * 449676839683940273842712545651410190280386533098698299442891691364623884137828841766341237291607180779564241217641340723658478686974442335171500822809526298214400 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082P02LogY) * q11EdgeS003G030082P02LogP6) / ((1 : Rat) - (q11EdgeS003G030082P02LogY ^ 2))))) + ((q11EdgeS003G030082P02LogK : Rat) * L2.lo)) = N3.frac (10695694141779885062496449217129303534607522890894540452172096651782781528967894120009290205424837444883047497806634855713879865302632329024185968606826719067603385532411988167) (8576905053786092259268046296146587186439257299398389805658181979458310778385712466551613565284865966407093834259821714852494786967743727401189819770994688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1068859901064820855923109981852839656841853894354536853163264874987994037946134330283326285420202013014344015646039490903352498555639639135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5839958956934289270684578514953379094550474455827250642115476511228881612179595347614821263527365984150184950878458970437123099830836913443785724971552289587200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (449676839683940273842712545651410190280386533098698299442891691364623884137828841766341237291607180779564241217641340723658478686974442335171500822809526298214400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-148849575921886598953668781858295479101534108049443140991503218042385602821580975101902739610925150263248839742747226789380530282263123224 : Int) * 5839958956934289270684578514953379094550474455827250642115476511228881612179595347614821263527365984150184950878458970437123099830836913443785724971552289587200 + (10394135591989578768119006401813017182588793503457683733770904556152017135920937823151183553684839710224753008668867697752688342028573694667762401 : Int) * 1068859901064820855923109981852839656841853894354536853163264874987994037946134330283326285420202013014344015646039490903352498555639639135) * (449676839683940273842712545651410190280386533098698299442891691364623884137828841766341237291607180779564241217641340723658478686974442335171500822809526298214400 : Int) = (-62622058159508619812478208272844129280743127745776741250853002572318110841077586878999147101055581200169926537040159650912878623208110188672375514030890237401683 : Int) * 1068859901064820855923109981852839656841853894354536853163264874987994037946134330283326285420202013014344015646039490903352498555639639135 * 5839958956934289270684578514953379094550474455827250642115476511228881612179595347614821263527365984150184950878458970437123099830836913443785724971552289587200 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082P02LogY) * q11EdgeS003G030082P02LogP6) / ((1 : Rat) - (q11EdgeS003G030082P02LogY ^ 2))))) = N3.frac (-62622058159508619812478208272844129280743127745776741250853002572318110841077586878999147101055581200169926537040159650912878623208110188672375514030890237401683) (449676839683940273842712545651410190280386533098698299442891691364623884137828841766341237291607180779564241217641340723658478686974442335171500822809526298214400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (449676839683940273842712545651410190280386533098698299442891691364623884137828841766341237291607180779564241217641340723658478686974442335171500822809526298214400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (956576962975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (449676839683940273842712545651410190280386533098698299442891691364623884137828841766341237291607180779564241217641340723658478686974442335171500822809526298214400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-62622058159508619812478208272844129280743127745776741250853002572318110841077586878999147101055581200169926537040159650912878623208110188672375514030890237401683 : Int) * 956576962975 + (1 : Int) * 449676839683940273842712545651410190280386533098698299442891691364623884137828841766341237291607180779564241217641340723658478686974442335171500822809526298214400) * (449676839683940273842712545651410190280386533098698299442891691364623884137828841766341237291607180779564241217641340723658478686974442335171500822809526298214400 : Int) = (-62622058159038530256604498074849788389845811925143896438538073951409262018123709089751492193336950922028288980446498320880950106051820808519404302618813004356179 : Int) * 449676839683940273842712545651410190280386533098698299442891691364623884137828841766341237291607180779564241217641340723658478686974442335171500822809526298214400 * 956576962975 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082P02LogY) * q11EdgeS003G030082P02LogP6) / ((1 : Rat) - (q11EdgeS003G030082P02LogY ^ 2))))) + ((q11EdgeS003G030082P02LogUp - q11EdgeS003G030082P02LogDown) / q11EdgeS003G030082P02LogDown)) = N3.frac (-62622058159038530256604498074849788389845811925143896438538073951409262018123709089751492193336950922028288980446498320880950106051820808519404302618813004356179) (449676839683940273842712545651410190280386533098698299442891691364623884137828841766341237291607180779564241217641340723658478686974442335171500822809526298214400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G030082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (449676839683940273842712545651410190280386533098698299442891691364623884137828841766341237291607180779564241217641340723658478686974442335171500822809526298214400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8576905053786092259268046296146587186439257299398389805658181979458310778385712466551613565284865966407093834259821714852494786967743727401189819770994688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-62622058159038530256604498074849788389845811925143896438538073951409262018123709089751492193336950922028288980446498320880950106051820808519404302618813004356179 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 449676839683940273842712545651410190280386533098698299442891691364623884137828841766341237291607180779564241217641340723658478686974442335171500822809526298214400) * (8576905053786092259268046296146587186439257299398389805658181979458310778385712466551613565284865966407093834259821714852494786967743727401189819770994688000000000000000000000 : Int) = (10695694141788881840100632991552759951034536671804684950369179823062712523786415783343485046817717946514623797407088238273739942306436077643360173798152954898398692723223508793 : Int) * 449676839683940273842712545651410190280386533098698299442891691364623884137828841766341237291607180779564241217641340723658478686974442335171500822809526298214400 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082P02LogY) * q11EdgeS003G030082P02LogP6) / ((1 : Rat) - (q11EdgeS003G030082P02LogY ^ 2))))) + ((q11EdgeS003G030082P02LogUp - q11EdgeS003G030082P02LogDown) / q11EdgeS003G030082P02LogDown)) + ((q11EdgeS003G030082P02LogK : Rat) * L2.hi)) = N3.frac (10695694141788881840100632991552759951034536671804684950369179823062712523786415783343485046817717946514623797407088238273739942306436077643360173798152954898398692723223508793) (8576905053786092259268046296146587186439257299398389805658181979458310778385712466551613565284865966407093834259821714852494786967743727401189819770994688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8576905053786092259268046296146587186439257299398389805658181979458310778385712466551613565284865966407093834259821714852494786967743727401189819770994688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1371128629998 : Int) * 8576905053786092259268046296146587186439257299398389805658181979458310778385712466551613565284865966407093834259821714852494786967743727401189819770994688000000000000000000000 ≤ (10695694141779885062496449217129303534607522890894540452172096651782781528967894120009290205424837444883047497806634855713879865302632329024185968606826719067603385532411988167 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1981572563429432652453115679787578293901897479948538314440135561156436854170458883685839520741376943594655637394759307889573374273353518482800172814604789910793516954620526592 rfl
  have hInt115 : (10695694141779885062496449217129303534607522890894540452172096651782781528967894120009290205424837444883047497806634855713879865302632329024185968606826719067603385532411988167 : Int) * 1099511627776 < ((1371128629998 : Int)+1) * 8576905053786092259268046296146587186439257299398389805658181979458310778385712466551613565284865966407093834259821714852494786967743727401189819770994688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6595332490356659606814930616359008892537359819449851491218046418301873924215253582865774044543489022812438196865062406962921412694390208918389646956389898089206483045379473407 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082P02LogY) * q11EdgeS003G030082P02LogP6) / ((1 : Rat) - (q11EdgeS003G030082P02LogY ^ 2))))) + ((q11EdgeS003G030082P02LogK : Rat) * L2.lo))) = N3.frac (1371128629998) 1099511627776 := root129_rdn_cert (1371128629998 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8576905053786092259268046296146587186439257299398389805658181979458310778385712466551613565284865966407093834259821714852494786967743727401189819770994688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1371128630000 : Int)-1) * 8576905053786092259268046296146587186439257299398389805658181979458310778385712466551613565284865966407093834259821714852494786967743727401189819770994688000000000000000000000 < (10695694141788881840100632991552759951034536671804684950369179823062712523786415783343485046817717946514623797407088238273739942306436077643360173798152954898398692723223508793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3296729097958103637367229725498619254759852184595763418035095055565901842284371959362409441842391991624718889131940618286043175224552465907749427616214019941926390861679034367 rfl
  have hInt119 : (10695694141788881840100632991552759951034536671804684950369179823062712523786415783343485046817717946514623797407088238273739942306436077643360173798152954898398692723223508793 : Int) * 1099511627776 ≤ (1371128630000 : Int) * 8576905053786092259268046296146587186439257299398389805658181979458310778385712466551613565284865966407093834259821714852494786967743727401189819770994688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5280175955827988621900816570647967931679405114802626387623086923892408936101340507189204123442473974782374945127881096566451611743191261493440392154780668058073609138320965632 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082P02LogY) * q11EdgeS003G030082P02LogP6) / ((1 : Rat) - (q11EdgeS003G030082P02LogY ^ 2))))) + ((q11EdgeS003G030082P02LogUp - q11EdgeS003G030082P02LogDown) / q11EdgeS003G030082P02LogDown)) + ((q11EdgeS003G030082P02LogK : Rat) * L2.hi))) = N3.frac (1371128630000) 1099511627776 := root129_rup_cert (1371128630000 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G030082P02LogPositive.lo = N3.frac (685564314999) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G030082P02LogPositive.hi = N3.frac (85695539375) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1371128629998 : Int) * 549755813888 = (685564314999 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082P02LogY) * q11EdgeS003G030082P02LogP6) / ((1 : Rat) - (q11EdgeS003G030082P02LogY ^ 2))))) + ((q11EdgeS003G030082P02LogK : Rat) * L2.lo))) = q11EdgeS003G030082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1371128630000 : Int) * 68719476736 = (85695539375 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G030082P02LogY * q11EdgeS003G030082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082P02LogY) * q11EdgeS003G030082P02LogP6) / ((1 : Rat) - (q11EdgeS003G030082P02LogY ^ 2))))) + ((q11EdgeS003G030082P02LogUp - q11EdgeS003G030082P02LogDown) / q11EdgeS003G030082P02LogDown)) + ((q11EdgeS003G030082P02LogK : Rat) * L2.hi))) = q11EdgeS003G030082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G030082P02LogValue : QI := ⟨((685564314999 : Rat) / 549755813888), ((85695539375 : Rat) / 68719476736)⟩
theorem q11EdgeS003G030082P02LogValue_exact : logI q11EdgeS003G030082P02LogArgument = q11EdgeS003G030082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G030082P02LogArgument q11EdgeS003G030082P02LogK q11EdgeS003G030082P02LogPositive q11EdgeS003G030082P02LogValue q11EdgeS003G030082P02LogK_exact q11EdgeS003G030082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P02LogArgument = N3.frac (347760688072082133385456909791510361) (99931039272867182911115034025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99931039272867182911115034025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99931039272867182911115034024999999 rfl
  have hInt7 : (0 : Int) * 99931039272867182911115034025000000 < (347760688072082133385456909791510361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 347760688072082133385456909791510360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G030082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082P02LogPositive.lo = N3.frac (685564314999) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G030082P02LogPositive.hi = N3.frac (85695539375) (68719476736) := rfl
  have hBridge11 : q11EdgeS003G030082P02LogValue.lo = N3.frac (685564314999) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G030082P02LogValue.hi = N3.frac (85695539375) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (685564314999 : Int) * 549755813888 = (685564314999 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G030082P02LogPositive.lo = q11EdgeS003G030082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (85695539375 : Int) * 68719476736 = (85695539375 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS003G030082P02LogPositive.hi = q11EdgeS003G030082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G030082P02AtanMagnitude : Rat := ((574672016627854981 : Rat) / 132335790234375000)
def q11EdgeS003G030082P02AtanReduced : Rat := ((132335790234375000 : Rat) / 574672016627854981)
def q11EdgeS003G030082P02AtanRatio : Rat := ((-45328855690354981 : Rat) / 2431023856745794924)
def q11EdgeS003G030082P02AtanDown : Rat := ((-20501486963 : Rat) / 1099511627776)
def q11EdgeS003G030082P02AtanUp : Rat := ((-10250743481 : Rat) / 549755813888)
def q11EdgeS003G030082P02AtanIndex : Nat := 1
theorem q11EdgeS003G030082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G030082P02AtanArgument = q11EdgeS003G030082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G030082P02AtanArgument = N3.frac (574672016627854981) (132335790234375000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt5 : (0 : Int) * 132335790234375000 ≤ (574672016627854981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 574672016627854981 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G030082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G030082P02AtanMagnitude = N3.frac (574672016627854981) (132335790234375000) := rfl
  have hInt8 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (574672016627854981 : Int) * 132335790234375000 = (574672016627854981 : Int) * 132335790234375000 := rfl
  have hBridge11 : q11EdgeS003G030082P02AtanArgument = q11EdgeS003G030082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G030082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G030082P02AtanMagnitude = q11EdgeS003G030082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G030082P02AtanMagnitude = N3.frac (574672016627854981) (132335790234375000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt5 : (1 : Int) * 132335790234375000 < (574672016627854981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 442336226393479980 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G030082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (132335790234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (574672016627854981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (574672016627854981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 132335790234375000 * (574672016627854981 : Int) = (132335790234375000 : Int) * 1 * (574672016627854981 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G030082P02AtanMagnitude) = N3.frac (132335790234375000) (574672016627854981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G030082P02AtanReduced = N3.frac (132335790234375000) (574672016627854981) := rfl
  have hInt14 : (574672016627854981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (574672016627854981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (132335790234375000 : Int) * 574672016627854981 = (132335790234375000 : Int) * 574672016627854981 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G030082P02AtanMagnitude) = q11EdgeS003G030082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G030082P02AtanIndex_exact : atIdx q11EdgeS003G030082P02AtanReduced = q11EdgeS003G030082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G030082P02AtanReduced = N3.frac (132335790234375000) (574672016627854981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (574672016627854981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574672016627854980 rfl
  have hInt12 : (1 : Int) * 574672016627854981 ≤ (132335790234375000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 484014305247145019 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G030082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (574672016627854981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574672016627854980 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (132335790234375000 : Int) * 8 < (3 : Int) * 574672016627854981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 665329728008564942 rfl
  have hBridge25 : q11EdgeS003G030082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G030082P02AtanIndex]
theorem q11EdgeS003G030082P02AtanRatio_exact : (q11EdgeS003G030082P02AtanReduced - (q11EdgeS003G030082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G030082P02AtanReduced * ((q11EdgeS003G030082P02AtanIndex : Rat) / 4)) = q11EdgeS003G030082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G030082P02AtanReduced = N3.frac (132335790234375000) (574672016627854981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G030082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G030082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G030082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G030082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (574672016627854981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2298688066511419924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((132335790234375000 : Int) * 4 - (1 : Int) * 574672016627854981) * (2298688066511419924 : Int) = (-45328855690354981 : Int) * 574672016627854981 * 4 := rfl
  have hBridge16 : (q11EdgeS003G030082P02AtanReduced - ((q11EdgeS003G030082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-45328855690354981) (2298688066511419924) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (574672016627854981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (574672016627854981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (132335790234375000 : Int) * (1 : Int) * (574672016627854981 : Int) = (33083947558593750 : Int) * 574672016627854981 * 4 := rfl
  have hBridge22 : (q11EdgeS003G030082P02AtanReduced * ((q11EdgeS003G030082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (33083947558593750) (574672016627854981) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (574672016627854981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (574672016627854981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 574672016627854981 + (33083947558593750 : Int) * 1) * (574672016627854981 : Int) = (607755964186448731 : Int) * 1 * 574672016627854981 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G030082P02AtanReduced * ((q11EdgeS003G030082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (607755964186448731) (574672016627854981) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2298688066511419924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (574672016627854981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2431023856745794924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (607755964186448731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-45328855690354981 : Int) * 574672016627854981 * (2431023856745794924 : Int) = (-45328855690354981 : Int) * 2298688066511419924 * (607755964186448731 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G030082P02AtanReduced - ((q11EdgeS003G030082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082P02AtanReduced * ((q11EdgeS003G030082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-45328855690354981) (2431023856745794924) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G030082P02AtanRatio = N3.frac (-45328855690354981) (2431023856745794924) := rfl
  have hInt35 : (2431023856745794924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2431023856745794924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-45328855690354981 : Int) * 2431023856745794924 = (-45328855690354981 : Int) * 2431023856745794924 := rfl
  have hBridge38 : ((q11EdgeS003G030082P02AtanReduced - ((q11EdgeS003G030082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082P02AtanReduced * ((q11EdgeS003G030082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G030082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G030082P02AtanDown_exact : rdn q11EdgeS003G030082P02AtanRatio = q11EdgeS003G030082P02AtanDown := by
  have hBridge1 : q11EdgeS003G030082P02AtanRatio = N3.frac (-45328855690354981) (2431023856745794924) := rfl
  have hInt2 : 0 < (2431023856745794924 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-20501486963 : Int) * 2431023856745794924 ≤ (-45328855690354981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 490288856878023556 rfl
  have hInt4 : (-45328855690354981 : Int) * 1099511627776 < ((-20501486963 : Int)+1) * 2431023856745794924 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1940734999867771367 rfl
  have hBridge5 : (rdn q11EdgeS003G030082P02AtanRatio) = N3.frac (-20501486963) 1099511627776 := root129_rdn_cert (-20501486963 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082P02AtanDown = N3.frac (-20501486963) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-20501486963 : Int) * 1099511627776 = (-20501486963 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G030082P02AtanRatio) = q11EdgeS003G030082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G030082P02AtanUp_exact : rup q11EdgeS003G030082P02AtanRatio = q11EdgeS003G030082P02AtanUp := by
  have hBridge1 : q11EdgeS003G030082P02AtanRatio = N3.frac (-45328855690354981) (2431023856745794924) := rfl
  have hInt2 : 0 < (2431023856745794924 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-20501486962 : Int)-1) * 2431023856745794924 < (-45328855690354981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 490288856878023555 rfl
  have hInt4 : (-45328855690354981 : Int) * 1099511627776 ≤ (-20501486962 : Int) * 2431023856745794924 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1940734999867771368 rfl
  have hBridge5 : (rup q11EdgeS003G030082P02AtanRatio) = N3.frac (-20501486962) 1099511627776 := root129_rup_cert (-20501486962 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082P02AtanUp = N3.frac (-10250743481) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-20501486962 : Int) * 549755813888 = (-10250743481 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G030082P02AtanRatio) = q11EdgeS003G030082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G030082P02AtanH0 : Rat := ((8946459109337314332003239111593272777876722494349372495065174767248565710430085397994564493593336255445011259592634811005613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G030082P02AtanH1 : Rat := ((2466550514995245558239136251346755965309845765797037639423615764727048613854322390284087335177315483 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G030082P02AtanH2 : Rat := ((1224121026934742714246844820529835360118055509878074279635242859388799474013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G030082P02AtanH3 : Rat := ((144649547617276224450807529615986976466294403900079 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G030082P02AtanH4 : Rat := ((13294401217051674391097615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G030082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082P02AtanP1 : Rat := ((420310967694058963369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G030082P02AtanP2 : Rat := ((176661309563916277579001780278850883830161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G030082P02AtanP3 : Rat := ((74252685976909364319612394228112577253604385861377987916372409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G030082P02AtanP4 : Rat := ((31209218296837856845029178953342150264172637942904499123424688786021945453493285921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G030082P02AtanP5 : Rat := ((13117576743319050351401894001631859884307552139048171406323736565897248660746847052199208233130782427849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G030082P02AtanP6 : Rat := ((5513461374785512559100742956780900332657643230632211291379372023693611299383246589558128915486136497685141853259757976463281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G030082P02AtanH6_exact : hsum (-q11EdgeS003G030082P02AtanDown ^ 2) 6 0 = q11EdgeS003G030082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G030082P02AtanDown = N3.frac (-20501486963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20501486963 : Int) * (-20501486963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (420310967694058963369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanDown) = N3.frac (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P02AtanDown ^ 2) = (q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanDown) := pow_two q11EdgeS003G030082P02AtanDown
  have hBridge8 : (q11EdgeS003G030082P02AtanDown ^ 2) = N3.frac (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P02AtanDown ^ 2)) = N3.frac (-420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G030082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G030082P02AtanH5_exact : hsum (-q11EdgeS003G030082P02AtanDown ^ 2) 5 1 = q11EdgeS003G030082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G030082P02AtanDown = N3.frac (-20501486963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20501486963 : Int) * (-20501486963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (420310967694058963369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanDown) = N3.frac (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P02AtanDown ^ 2) = (q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanDown) := pow_two q11EdgeS003G030082P02AtanDown
  have hBridge8 : (q11EdgeS003G030082P02AtanDown ^ 2) = N3.frac (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P02AtanDown ^ 2)) = N3.frac (-420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-420310967694058963369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P02AtanDown ^ 2)) * q11EdgeS003G030082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082P02AtanDown ^ 2)) * q11EdgeS003G030082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082P02AtanDown ^ 2)) * q11EdgeS003G030082P02AtanH6)) = q11EdgeS003G030082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P02AtanDown ^ 2) 5 0 q11EdgeS003G030082P02AtanH6 q11EdgeS003G030082P02AtanH5 q11EdgeS003G030082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ece104aac15a4e9e : q11EdgeS003G030082P02AtanH4 = N3.frac (13294401217051674391097615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G030082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P02AtanH4_exact : hsum (-q11EdgeS003G030082P02AtanDown ^ 2) 4 2 = q11EdgeS003G030082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G030082P02AtanDown = N3.frac (-20501486963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20501486963 : Int) * (-20501486963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (420310967694058963369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanDown) = N3.frac (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P02AtanDown ^ 2) = (q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanDown) := pow_two q11EdgeS003G030082P02AtanDown
  have hBridge8 : (q11EdgeS003G030082P02AtanDown ^ 2) = N3.frac (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P02AtanDown ^ 2)) = N3.frac (-420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P02AtanH4 = N3.frac (13294401217051674391097615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ece104aac15a4e9e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-420310967694058963369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-420310967694058963369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P02AtanDown ^ 2)) * q11EdgeS003G030082P02AtanH5) = N3.frac (-420310967694058963369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-420310967694058963369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294401217051674391097615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082P02AtanDown ^ 2)) * q11EdgeS003G030082P02AtanH5)) = N3.frac (13294401217051674391097615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294401217051674391097615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294401217051674391097615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082P02AtanDown ^ 2)) * q11EdgeS003G030082P02AtanH5)) = q11EdgeS003G030082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P02AtanDown ^ 2) 4 1 q11EdgeS003G030082P02AtanH5 q11EdgeS003G030082P02AtanH4 q11EdgeS003G030082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2da34a0da510d572 : q11EdgeS003G030082P02AtanH3 = N3.frac (144649547617276224450807529615986976466294403900079) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G030082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P02AtanH3_exact : hsum (-q11EdgeS003G030082P02AtanDown ^ 2) 3 3 = q11EdgeS003G030082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G030082P02AtanDown = N3.frac (-20501486963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20501486963 : Int) * (-20501486963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (420310967694058963369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanDown) = N3.frac (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P02AtanDown ^ 2) = (q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanDown) := pow_two q11EdgeS003G030082P02AtanDown
  have hBridge8 : (q11EdgeS003G030082P02AtanDown ^ 2) = N3.frac (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P02AtanDown ^ 2)) = N3.frac (-420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P02AtanH3 = N3.frac (144649547617276224450807529615986976466294403900079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2da34a0da510d572
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P02AtanH4 = N3.frac (13294401217051674391097615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ece104aac15a4e9e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-420310967694058963369 : Int) * (13294401217051674391097615 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-5587782640452064479609831846434639948988264935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P02AtanDown ^ 2)) * q11EdgeS003G030082P02AtanH4) = N3.frac (-5587782640452064479609831846434639948988264935) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-5587782640452064479609831846434639948988264935 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144649547617276224450807529615986976466294403900079 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082P02AtanDown ^ 2)) * q11EdgeS003G030082P02AtanH4)) = N3.frac (144649547617276224450807529615986976466294403900079) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144649547617276224450807529615986976466294403900079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144649547617276224450807529615986976466294403900079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082P02AtanDown ^ 2)) * q11EdgeS003G030082P02AtanH4)) = q11EdgeS003G030082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P02AtanDown ^ 2) 3 2 q11EdgeS003G030082P02AtanH4 q11EdgeS003G030082P02AtanH3 q11EdgeS003G030082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_56e744b3fcccf64a : q11EdgeS003G030082P02AtanH2 = N3.frac (1224121026934742714246844820529835360118055509878074279635242859388799474013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G030082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P02AtanH2_exact : hsum (-q11EdgeS003G030082P02AtanDown ^ 2) 2 4 = q11EdgeS003G030082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G030082P02AtanDown = N3.frac (-20501486963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20501486963 : Int) * (-20501486963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (420310967694058963369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanDown) = N3.frac (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P02AtanDown ^ 2) = (q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanDown) := pow_two q11EdgeS003G030082P02AtanDown
  have hBridge8 : (q11EdgeS003G030082P02AtanDown ^ 2) = N3.frac (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P02AtanDown ^ 2)) = N3.frac (-420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P02AtanH2 = N3.frac (1224121026934742714246844820529835360118055509878074279635242859388799474013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_56e744b3fcccf64a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P02AtanH3 = N3.frac (144649547617276224450807529615986976466294403900079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2da34a0da510d572
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-420310967694058963369 : Int) * (144649547617276224450807529615986976466294403900079 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-60797791335525230876069497001434270078166131345931668606047621397206151 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P02AtanDown ^ 2)) * q11EdgeS003G030082P02AtanH3) = N3.frac (-60797791335525230876069497001434270078166131345931668606047621397206151) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-60797791335525230876069497001434270078166131345931668606047621397206151 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224121026934742714246844820529835360118055509878074279635242859388799474013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082P02AtanDown ^ 2)) * q11EdgeS003G030082P02AtanH3)) = N3.frac (1224121026934742714246844820529835360118055509878074279635242859388799474013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224121026934742714246844820529835360118055509878074279635242859388799474013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224121026934742714246844820529835360118055509878074279635242859388799474013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082P02AtanDown ^ 2)) * q11EdgeS003G030082P02AtanH3)) = q11EdgeS003G030082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P02AtanDown ^ 2) 2 3 q11EdgeS003G030082P02AtanH3 q11EdgeS003G030082P02AtanH2 q11EdgeS003G030082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_70dab69e48e3fae7 : q11EdgeS003G030082P02AtanH1 = N3.frac (2466550514995245558239136251346755965309845765797037639423615764727048613854322390284087335177315483) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G030082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P02AtanH1_exact : hsum (-q11EdgeS003G030082P02AtanDown ^ 2) 1 5 = q11EdgeS003G030082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G030082P02AtanDown = N3.frac (-20501486963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20501486963 : Int) * (-20501486963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (420310967694058963369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanDown) = N3.frac (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P02AtanDown ^ 2) = (q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanDown) := pow_two q11EdgeS003G030082P02AtanDown
  have hBridge8 : (q11EdgeS003G030082P02AtanDown ^ 2) = N3.frac (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P02AtanDown ^ 2)) = N3.frac (-420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P02AtanH1 = N3.frac (2466550514995245558239136251346755965309845765797037639423615764727048613854322390284087335177315483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_70dab69e48e3fae7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P02AtanH2 = N3.frac (1224121026934742714246844820529835360118055509878074279635242859388799474013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_56e744b3fcccf64a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-420310967694058963369 : Int) * (1224121026934742714246844820529835360118055509878074279635242859388799474013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-514511493405586927113819279076727056277957524896309865217292307615169422317444992433875234429797 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P02AtanDown ^ 2)) * q11EdgeS003G030082P02AtanH2) = N3.frac (-514511493405586927113819279076727056277957524896309865217292307615169422317444992433875234429797) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-514511493405586927113819279076727056277957524896309865217292307615169422317444992433875234429797 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466550514995245558239136251346755965309845765797037639423615764727048613854322390284087335177315483 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082P02AtanDown ^ 2)) * q11EdgeS003G030082P02AtanH2)) = N3.frac (2466550514995245558239136251346755965309845765797037639423615764727048613854322390284087335177315483) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466550514995245558239136251346755965309845765797037639423615764727048613854322390284087335177315483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466550514995245558239136251346755965309845765797037639423615764727048613854322390284087335177315483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082P02AtanDown ^ 2)) * q11EdgeS003G030082P02AtanH2)) = q11EdgeS003G030082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P02AtanDown ^ 2) 1 4 q11EdgeS003G030082P02AtanH2 q11EdgeS003G030082P02AtanH1 q11EdgeS003G030082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b2ee0fbab5c950a5 : q11EdgeS003G030082P02AtanH0 = N3.frac (8946459109337314332003239111593272777876722494349372495065174767248565710430085397994564493593336255445011259592634811005613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G030082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P02AtanH0_exact : hsum (-q11EdgeS003G030082P02AtanDown ^ 2) 0 6 = q11EdgeS003G030082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G030082P02AtanDown = N3.frac (-20501486963) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20501486963 : Int) * (-20501486963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (420310967694058963369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanDown) = N3.frac (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P02AtanDown ^ 2) = (q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanDown) := pow_two q11EdgeS003G030082P02AtanDown
  have hBridge8 : (q11EdgeS003G030082P02AtanDown ^ 2) = N3.frac (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P02AtanDown ^ 2)) = N3.frac (-420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P02AtanH0 = N3.frac (8946459109337314332003239111593272777876722494349372495065174767248565710430085397994564493593336255445011259592634811005613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b2ee0fbab5c950a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P02AtanH1 = N3.frac (2466550514995245558239136251346755965309845765797037639423615764727048613854322390284087335177315483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_70dab69e48e3fae7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-420310967694058963369 : Int) * (2466550514995245558239136251346755965309845765797037639423615764727048613854322390284087335177315483 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1036718233823931154520819397163366675708077803886976893059903164778299858269341397156655522341330480393231292935253542227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P02AtanDown ^ 2)) * q11EdgeS003G030082P02AtanH1) = N3.frac (-1036718233823931154520819397163366675708077803886976893059903164778299858269341397156655522341330480393231292935253542227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1036718233823931154520819397163366675708077803886976893059903164778299858269341397156655522341330480393231292935253542227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946459109337314332003239111593272777876722494349372495065174767248565710430085397994564493593336255445011259592634811005613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082P02AtanDown ^ 2)) * q11EdgeS003G030082P02AtanH1)) = N3.frac (8946459109337314332003239111593272777876722494349372495065174767248565710430085397994564493593336255445011259592634811005613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946459109337314332003239111593272777876722494349372495065174767248565710430085397994564493593336255445011259592634811005613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946459109337314332003239111593272777876722494349372495065174767248565710430085397994564493593336255445011259592634811005613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082P02AtanDown ^ 2)) * q11EdgeS003G030082P02AtanH1)) = q11EdgeS003G030082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P02AtanDown ^ 2) 0 5 q11EdgeS003G030082P02AtanH1 q11EdgeS003G030082P02AtanH0 q11EdgeS003G030082P02AtanH1_exact hBridge33
theorem q11EdgeS003G030082P02AtanP0_exact : (q11EdgeS003G030082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G030082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G030082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_81974717925eceb4 : q11EdgeS003G030082P02AtanP1 = N3.frac (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G030082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P02AtanP1_exact : (q11EdgeS003G030082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G030082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G030082P02AtanP1 = N3.frac (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_81974717925eceb4
  have hBridge2 : q11EdgeS003G030082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082P02AtanDown = N3.frac (-20501486963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20501486963 : Int) * (-20501486963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (420310967694058963369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanDown) = N3.frac (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P02AtanDown ^ 2) = (q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanDown) := pow_two q11EdgeS003G030082P02AtanDown
  have hBridge10 : (q11EdgeS003G030082P02AtanDown ^ 2) = N3.frac (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (420310967694058963369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (420310967694058963369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P02AtanP0 * (q11EdgeS003G030082P02AtanDown ^ 2)) = N3.frac (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (420310967694058963369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (420310967694058963369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P02AtanP0 * (q11EdgeS003G030082P02AtanDown ^ 2)) = q11EdgeS003G030082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P02AtanDown ^ 2) 0 q11EdgeS003G030082P02AtanP0 q11EdgeS003G030082P02AtanP1 q11EdgeS003G030082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f8b2dfdd0f8a8dcb : q11EdgeS003G030082P02AtanP2 = N3.frac (176661309563916277579001780278850883830161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G030082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P02AtanP2_exact : (q11EdgeS003G030082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G030082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G030082P02AtanP2 = N3.frac (176661309563916277579001780278850883830161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f8b2dfdd0f8a8dcb
  have hBridge2 : q11EdgeS003G030082P02AtanP1 = N3.frac (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_81974717925eceb4
  have hBridge3 : q11EdgeS003G030082P02AtanDown = N3.frac (-20501486963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20501486963 : Int) * (-20501486963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (420310967694058963369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanDown) = N3.frac (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P02AtanDown ^ 2) = (q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanDown) := pow_two q11EdgeS003G030082P02AtanDown
  have hBridge10 : (q11EdgeS003G030082P02AtanDown ^ 2) = N3.frac (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (420310967694058963369 : Int) * (420310967694058963369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (176661309563916277579001780278850883830161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P02AtanP1 * (q11EdgeS003G030082P02AtanDown ^ 2)) = N3.frac (176661309563916277579001780278850883830161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (176661309563916277579001780278850883830161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (176661309563916277579001780278850883830161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P02AtanP1 * (q11EdgeS003G030082P02AtanDown ^ 2)) = q11EdgeS003G030082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P02AtanDown ^ 2) 1 q11EdgeS003G030082P02AtanP1 q11EdgeS003G030082P02AtanP2 q11EdgeS003G030082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8ca915df18a8fff9 : q11EdgeS003G030082P02AtanP3 = N3.frac (74252685976909364319612394228112577253604385861377987916372409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G030082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P02AtanP3_exact : (q11EdgeS003G030082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G030082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G030082P02AtanP3 = N3.frac (74252685976909364319612394228112577253604385861377987916372409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8ca915df18a8fff9
  have hBridge2 : q11EdgeS003G030082P02AtanP2 = N3.frac (176661309563916277579001780278850883830161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f8b2dfdd0f8a8dcb
  have hBridge3 : q11EdgeS003G030082P02AtanDown = N3.frac (-20501486963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20501486963 : Int) * (-20501486963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (420310967694058963369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanDown) = N3.frac (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P02AtanDown ^ 2) = (q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanDown) := pow_two q11EdgeS003G030082P02AtanDown
  have hBridge10 : (q11EdgeS003G030082P02AtanDown ^ 2) = N3.frac (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (176661309563916277579001780278850883830161 : Int) * (420310967694058963369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (74252685976909364319612394228112577253604385861377987916372409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P02AtanP2 * (q11EdgeS003G030082P02AtanDown ^ 2)) = N3.frac (74252685976909364319612394228112577253604385861377987916372409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74252685976909364319612394228112577253604385861377987916372409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (74252685976909364319612394228112577253604385861377987916372409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P02AtanP2 * (q11EdgeS003G030082P02AtanDown ^ 2)) = q11EdgeS003G030082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P02AtanDown ^ 2) 2 q11EdgeS003G030082P02AtanP2 q11EdgeS003G030082P02AtanP3 q11EdgeS003G030082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_40de59f6fe7b83a4 : q11EdgeS003G030082P02AtanP4 = N3.frac (31209218296837856845029178953342150264172637942904499123424688786021945453493285921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G030082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P02AtanP4_exact : (q11EdgeS003G030082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G030082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G030082P02AtanP4 = N3.frac (31209218296837856845029178953342150264172637942904499123424688786021945453493285921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_40de59f6fe7b83a4
  have hBridge2 : q11EdgeS003G030082P02AtanP3 = N3.frac (74252685976909364319612394228112577253604385861377987916372409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8ca915df18a8fff9
  have hBridge3 : q11EdgeS003G030082P02AtanDown = N3.frac (-20501486963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20501486963 : Int) * (-20501486963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (420310967694058963369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanDown) = N3.frac (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P02AtanDown ^ 2) = (q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanDown) := pow_two q11EdgeS003G030082P02AtanDown
  have hBridge10 : (q11EdgeS003G030082P02AtanDown ^ 2) = N3.frac (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74252685976909364319612394228112577253604385861377987916372409 : Int) * (420310967694058963369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (31209218296837856845029178953342150264172637942904499123424688786021945453493285921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P02AtanP3 * (q11EdgeS003G030082P02AtanDown ^ 2)) = N3.frac (31209218296837856845029178953342150264172637942904499123424688786021945453493285921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31209218296837856845029178953342150264172637942904499123424688786021945453493285921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (31209218296837856845029178953342150264172637942904499123424688786021945453493285921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P02AtanP3 * (q11EdgeS003G030082P02AtanDown ^ 2)) = q11EdgeS003G030082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P02AtanDown ^ 2) 3 q11EdgeS003G030082P02AtanP3 q11EdgeS003G030082P02AtanP4 q11EdgeS003G030082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_05b47fdcf9455777 : q11EdgeS003G030082P02AtanP5 = N3.frac (13117576743319050351401894001631859884307552139048171406323736565897248660746847052199208233130782427849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G030082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P02AtanP5_exact : (q11EdgeS003G030082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G030082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G030082P02AtanP5 = N3.frac (13117576743319050351401894001631859884307552139048171406323736565897248660746847052199208233130782427849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_05b47fdcf9455777
  have hBridge2 : q11EdgeS003G030082P02AtanP4 = N3.frac (31209218296837856845029178953342150264172637942904499123424688786021945453493285921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_40de59f6fe7b83a4
  have hBridge3 : q11EdgeS003G030082P02AtanDown = N3.frac (-20501486963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20501486963 : Int) * (-20501486963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (420310967694058963369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanDown) = N3.frac (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P02AtanDown ^ 2) = (q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanDown) := pow_two q11EdgeS003G030082P02AtanDown
  have hBridge10 : (q11EdgeS003G030082P02AtanDown ^ 2) = N3.frac (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31209218296837856845029178953342150264172637942904499123424688786021945453493285921 : Int) * (420310967694058963369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (13117576743319050351401894001631859884307552139048171406323736565897248660746847052199208233130782427849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P02AtanP4 * (q11EdgeS003G030082P02AtanDown ^ 2)) = N3.frac (13117576743319050351401894001631859884307552139048171406323736565897248660746847052199208233130782427849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13117576743319050351401894001631859884307552139048171406323736565897248660746847052199208233130782427849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (13117576743319050351401894001631859884307552139048171406323736565897248660746847052199208233130782427849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P02AtanP4 * (q11EdgeS003G030082P02AtanDown ^ 2)) = q11EdgeS003G030082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P02AtanDown ^ 2) 4 q11EdgeS003G030082P02AtanP4 q11EdgeS003G030082P02AtanP5 q11EdgeS003G030082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ceb958c4475be2cc : q11EdgeS003G030082P02AtanP6 = N3.frac (5513461374785512559100742956780900332657643230632211291379372023693611299383246589558128915486136497685141853259757976463281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G030082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P02AtanP6_exact : (q11EdgeS003G030082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G030082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G030082P02AtanP6 = N3.frac (5513461374785512559100742956780900332657643230632211291379372023693611299383246589558128915486136497685141853259757976463281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ceb958c4475be2cc
  have hBridge2 : q11EdgeS003G030082P02AtanP5 = N3.frac (13117576743319050351401894001631859884307552139048171406323736565897248660746847052199208233130782427849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_05b47fdcf9455777
  have hBridge3 : q11EdgeS003G030082P02AtanDown = N3.frac (-20501486963) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20501486963 : Int) * (-20501486963 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (420310967694058963369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanDown) = N3.frac (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P02AtanDown ^ 2) = (q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanDown) := pow_two q11EdgeS003G030082P02AtanDown
  have hBridge10 : (q11EdgeS003G030082P02AtanDown ^ 2) = N3.frac (420310967694058963369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13117576743319050351401894001631859884307552139048171406323736565897248660746847052199208233130782427849 : Int) * (420310967694058963369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5513461374785512559100742956780900332657643230632211291379372023693611299383246589558128915486136497685141853259757976463281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P02AtanP5 * (q11EdgeS003G030082P02AtanDown ^ 2)) = N3.frac (5513461374785512559100742956780900332657643230632211291379372023693611299383246589558128915486136497685141853259757976463281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5513461374785512559100742956780900332657643230632211291379372023693611299383246589558128915486136497685141853259757976463281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5513461374785512559100742956780900332657643230632211291379372023693611299383246589558128915486136497685141853259757976463281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P02AtanP5 * (q11EdgeS003G030082P02AtanDown ^ 2)) = q11EdgeS003G030082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P02AtanDown ^ 2) 5 q11EdgeS003G030082P02AtanP5 q11EdgeS003G030082P02AtanP6 q11EdgeS003G030082P02AtanP5_exact hBridge19
def q11EdgeS003G030082P02AtanSeries : QI := ⟨((-2882567913405168406802434244768633454384641884031350537048294340323892637400428635061434494937345777115130295006404468690625489677290762046536226030798901450267 : Rat) / (45045 * 2 ^ 520)), ((-2882567913264549243352667048001530954317032588613191773846672250395104589583579901248770143789842971521752968635701883949695032570358272612718194510428000643557 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G030082P02AtanShifted : QI := ⟨((3337304347981373532573428260433852906522125441380895473279476263268918410327091472001724918779617187553653514286220011544097703953289336232528216082067402459088586969770472149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3337304347994784021060575783109146429803124531281177390915729982887119021439974309328888342684384245207198705610863890973903723684196942804116750577403757384935392266131754283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G030082P02AtanPositive : QI := ⟨((19824068630465712908912392844756252027126308282650749166972052343785498132744727343279717605015503106279478120386989203436325491775535152602987021401211186758549527466014257877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19824068630479123397473265307397886405674679437497830686514105383885703670578747610444826202349794446595381762366043259245562356849705730873880651557102245449439924525007260971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G030082P02AtanValue : QI := ⟨((184781381129 : Rat) / 137438953472), ((739125524517 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_20b71cf7c479b72f : q11EdgeS003G030082P02AtanSeries.lo = N3.frac (-2882567913405168406802434244768633454384641884031350537048294340323892637400428635061434494937345777115130295006404468690625489677290762046536226030798901450267) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a93d257ef9705abc : q11EdgeS003G030082P02AtanSeries.hi = N3.frac (-2882567913264549243352667048001530954317032588613191773846672250395104589583579901248770143789842971521752968635701883949695032570358272612718194510428000643557) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P02AtanSeries_exact : atser q11EdgeS003G030082P02AtanRatio = q11EdgeS003G030082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G030082P02AtanRatio q11EdgeS003G030082P02AtanDown q11EdgeS003G030082P02AtanUp q11EdgeS003G030082P02AtanH0 q11EdgeS003G030082P02AtanP6 q11EdgeS003G030082P02AtanSeries
    q11EdgeS003G030082P02AtanDown_exact q11EdgeS003G030082P02AtanUp_exact q11EdgeS003G030082P02AtanH0_exact q11EdgeS003G030082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P02AtanDown = N3.frac (-20501486963) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G030082P02AtanUp = N3.frac (-10250743481) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G030082P02AtanH0 = N3.frac (8946459109337314332003239111593272777876722494349372495065174767248565710430085397994564493593336255445011259592634811005613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b2ee0fbab5c950a5
  have hBridge7 : q11EdgeS003G030082P02AtanP6 = N3.frac (5513461374785512559100742956780900332657643230632211291379372023693611299383246589558128915486136497685141853259757976463281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ceb958c4475be2cc
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-20501486963 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20501486962 rfl
  have hBridge11 : q11EdgeS003G030082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-20501486963 : Int) * (8946459109337314332003239111593272777876722494349372495065174767248565710430085397994564493593336255445011259592634811005613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-183415714795091541346997460320101184014142421039072501374809462326063029292831228909962230310266480264681136101926611268651543839323319 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanH0) = N3.frac (-183415714795091541346997460320101184014142421039072501374809462326063029292831228909962230310266480264681136101926611268651543839323319) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G030082P02AtanDown) = N3.frac (20501486963) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-20501486963) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (20501486963 : Int) * (5513461374785512559100742956780900332657643230632211291379372023693611299383246589558128915486136497685141853259757976463281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (113034156496169242651676648732057700617383035835111482038075589830881499160695119896440191891512356214530415383410587206997216269705603 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G030082P02AtanDown) * q11EdgeS003G030082P02AtanP6) = N3.frac (113034156496169242651676648732057700617383035835111482038075589830881499160695119896440191891512356214530415383410587206997216269705603) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (113034156496169242651676648732057700617383035835111482038075589830881499160695119896440191891512356214530415383410587206997216269705603 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (113034156496169242651676648732057700617383035835111482038075589830881499160695119896440191891512356214530415383410587206997216269705603 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G030082P02AtanDown) * q11EdgeS003G030082P02AtanP6) / (13 : Rat)) = N3.frac (113034156496169242651676648732057700617383035835111482038075589830881499160695119896440191891512356214530415383410587206997216269705603) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-183415714795091541346997460320101184014142421039072501374809462326063029292831228909962230310266480264681136101926611268651543839323319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (113034156496169242651676648732057700617383035835111482038075589830881499160695119896440191891512356214530415383410587206997216269705603 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-2882567913405168406802434244768633454384641884031350537048294340323892637400428635061434494937345777115130295006404468690625489677290762046536226030798901450267 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanH0) - (((-q11EdgeS003G030082P02AtanDown) * q11EdgeS003G030082P02AtanP6) / (13 : Rat))) = N3.frac (-2882567913405168406802434244768633454384641884031350537048294340323892637400428635061434494937345777115130295006404468690625489677290762046536226030798901450267) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-183415714795091541346997460320101184014142421039072501374809462326063029292831228909962230310266480264681136101926611268651543839323319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (113034156496169242651676648732057700617383035835111482038075589830881499160695119896440191891512356214530415383410587206997216269705603 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-2882567913405168406801650918064115001533065764855637377183015875885555314829904771223906486148162159934247964476596288062058793898683726677191735322049841621477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanH0) + (((-q11EdgeS003G030082P02AtanDown) * q11EdgeS003G030082P02AtanP6) / (13 : Rat))) = N3.frac (-2882567913405168406801650918064115001533065764855637377183015875885555314829904771223906486148162159934247964476596288062058793898683726677191735322049841621477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-10250743481 : Int) * 1099511627776 - (-20501486963 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G030082P02AtanUp - q11EdgeS003G030082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-2882567913405168406801650918064115001533065764855637377183015875885555314829904771223906486148162159934247964476596288062058793898683726677191735322049841621477 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-2882567913264549243352667048001530954317032588613191773846672250395104589583579901248770143789842971521752968635701883949695032570358272612718194510428000643557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanH0) + (((-q11EdgeS003G030082P02AtanDown) * q11EdgeS003G030082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G030082P02AtanUp - q11EdgeS003G030082P02AtanDown)) = N3.frac (-2882567913264549243352667048001530954317032588613191773846672250395104589583579901248770143789842971521752968635701883949695032570358272612718194510428000643557) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G030082P02AtanSeries.lo = N3.frac (-2882567913405168406802434244768633454384641884031350537048294340323892637400428635061434494937345777115130295006404468690625489677290762046536226030798901450267) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20b71cf7c479b72f
  have hBridge53 : q11EdgeS003G030082P02AtanSeries.hi = N3.frac (-2882567913264549243352667048001530954317032588613191773846672250395104589583579901248770143789842971521752968635701883949695032570358272612718194510428000643557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a93d257ef9705abc
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-2882567913405168406802434244768633454384641884031350537048294340323892637400428635061434494937345777115130295006404468690625489677290762046536226030798901450267 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-2882567913405168406802434244768633454384641884031350537048294340323892637400428635061434494937345777115130295006404468690625489677290762046536226030798901450267 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanH0) - (((-q11EdgeS003G030082P02AtanDown) * q11EdgeS003G030082P02AtanP6) / (13 : Rat))) = q11EdgeS003G030082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-2882567913264549243352667048001530954317032588613191773846672250395104589583579901248770143789842971521752968635701883949695032570358272612718194510428000643557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-2882567913264549243352667048001530954317032588613191773846672250395104589583579901248770143789842971521752968635701883949695032570358272612718194510428000643557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G030082P02AtanDown * q11EdgeS003G030082P02AtanH0) + (((-q11EdgeS003G030082P02AtanDown) * q11EdgeS003G030082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G030082P02AtanUp - q11EdgeS003G030082P02AtanDown)) = q11EdgeS003G030082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c220e11a4c1cdf2e : q11EdgeS003G030082P02AtanShifted.lo = N3.frac (3337304347981373532573428260433852906522125441380895473279476263268918410327091472001724918779617187553653514286220011544097703953289336232528216082067402459088586969770472149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b9b89f176787aa3a : q11EdgeS003G030082P02AtanShifted.hi = N3.frac (3337304347994784021060575783109146429803124531281177390915729982887119021439974309328888342684384245207198705610863890973903723684196942804116750577403757384935392266131754283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P02AtanShifted_exact : atanS q11EdgeS003G030082P02AtanReduced = q11EdgeS003G030082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G030082P02AtanReduced q11EdgeS003G030082P02AtanRatio q11EdgeS003G030082P02AtanIndex q11EdgeS003G030082P02AtanSeries q11EdgeS003G030082P02AtanShifted
    q11EdgeS003G030082P02AtanIndex_exact q11EdgeS003G030082P02AtanRatio_exact q11EdgeS003G030082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G030082P02AtanSeries.lo = N3.frac (-2882567913405168406802434244768633454384641884031350537048294340323892637400428635061434494937345777115130295006404468690625489677290762046536226030798901450267) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20b71cf7c479b72f
  have hBridge9 : q11EdgeS003G030082P02AtanSeries.hi = N3.frac (-2882567913264549243352667048001530954317032588613191773846672250395104589583579901248770143789842971521752968635701883949695032570358272612718194510428000643557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a93d257ef9705abc
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-2882567913405168406802434244768633454384641884031350537048294340323892637400428635061434494937345777115130295006404468690625489677290762046536226030798901450267 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3337304347981373532573428260433852906522125441380895473279476263268918410327091472001724918779617187553653514286220011544097703953289336232528216082067402459088586969770472149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G030082P02AtanSeries.lo) = N3.frac (3337304347981373532573428260433852906522125441380895473279476263268918410327091472001724918779617187553653514286220011544097703953289336232528216082067402459088586969770472149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-2882567913264549243352667048001530954317032588613191773846672250395104589583579901248770143789842971521752968635701883949695032570358272612718194510428000643557 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3337304347994784021060575783109146429803124531281177390915729982887119021439974309328888342684384245207198705610863890973903723684196942804116750577403757384935392266131754283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G030082P02AtanSeries.hi) = N3.frac (3337304347994784021060575783109146429803124531281177390915729982887119021439974309328888342684384245207198705610863890973903723684196942804116750577403757384935392266131754283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G030082P02AtanShifted.lo = N3.frac (3337304347981373532573428260433852906522125441380895473279476263268918410327091472001724918779617187553653514286220011544097703953289336232528216082067402459088586969770472149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c220e11a4c1cdf2e
  have hBridge21 : q11EdgeS003G030082P02AtanShifted.hi = N3.frac (3337304347994784021060575783109146429803124531281177390915729982887119021439974309328888342684384245207198705610863890973903723684196942804116750577403757384935392266131754283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9b89f176787aa3a
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3337304347981373532573428260433852906522125441380895473279476263268918410327091472001724918779617187553653514286220011544097703953289336232528216082067402459088586969770472149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3337304347981373532573428260433852906522125441380895473279476263268918410327091472001724918779617187553653514286220011544097703953289336232528216082067402459088586969770472149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G030082P02AtanSeries.lo) = q11EdgeS003G030082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3337304347994784021060575783109146429803124531281177390915729982887119021439974309328888342684384245207198705610863890973903723684196942804116750577403757384935392266131754283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3337304347994784021060575783109146429803124531281177390915729982887119021439974309328888342684384245207198705610863890973903723684196942804116750577403757384935392266131754283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G030082P02AtanSeries.hi) = q11EdgeS003G030082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G030082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_cec74a59a1e5088a : q11EdgeS003G030082P02AtanPositive.lo = N3.frac (19824068630465712908912392844756252027126308282650749166972052343785498132744727343279717605015503106279478120386989203436325491775535152602987021401211186758549527466014257877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e02db2acea71e943 : q11EdgeS003G030082P02AtanPositive.hi = N3.frac (19824068630479123397473265307397886405674679437497830686514105383885703670578747610444826202349794446595381762366043259245562356849705730873880651557102245449439924525007260971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P02AtanPositive_exact : atanP q11EdgeS003G030082P02AtanMagnitude = q11EdgeS003G030082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G030082P02AtanMagnitude q11EdgeS003G030082P02AtanReduced q11EdgeS003G030082P02AtanShifted q11EdgeS003G030082P02AtanPositive
    q11EdgeS003G030082P02AtanReduced_exact q11EdgeS003G030082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P02AtanMagnitude = N3.frac (574672016627854981) (132335790234375000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt7 : (1 : Int) * 132335790234375000 < (574672016627854981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 442336226393479980 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G030082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G030082P02AtanShifted.lo = N3.frac (3337304347981373532573428260433852906522125441380895473279476263268918410327091472001724918779617187553653514286220011544097703953289336232528216082067402459088586969770472149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c220e11a4c1cdf2e
  have hBridge24 : q11EdgeS003G030082P02AtanShifted.hi = N3.frac (3337304347994784021060575783109146429803124531281177390915729982887119021439974309328888342684384245207198705610863890973903723684196942804116750577403757384935392266131754283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9b89f176787aa3a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3337304347994784021060575783109146429803124531281177390915729982887119021439974309328888342684384245207198705610863890973903723684196942804116750577403757384935392266131754283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19824068630465712908912392844756252027126308282650749166972052343785498132744727343279717605015503106279478120386989203436325491775535152602987021401211186758549527466014257877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G030082P02AtanShifted.hi) = N3.frac (19824068630465712908912392844756252027126308282650749166972052343785498132744727343279717605015503106279478120386989203436325491775535152602987021401211186758549527466014257877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3337304347981373532573428260433852906522125441380895473279476263268918410327091472001724918779617187553653514286220011544097703953289336232528216082067402459088586969770472149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19824068630479123397473265307397886405674679437497830686514105383885703670578747610444826202349794446595381762366043259245562356849705730873880651557102245449439924525007260971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G030082P02AtanShifted.lo) = N3.frac (19824068630479123397473265307397886405674679437497830686514105383885703670578747610444826202349794446595381762366043259245562356849705730873880651557102245449439924525007260971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G030082P02AtanPositive.lo = N3.frac (19824068630465712908912392844756252027126308282650749166972052343785498132744727343279717605015503106279478120386989203436325491775535152602987021401211186758549527466014257877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cec74a59a1e5088a
  have hBridge46 : q11EdgeS003G030082P02AtanPositive.hi = N3.frac (19824068630479123397473265307397886405674679437497830686514105383885703670578747610444826202349794446595381762366043259245562356849705730873880651557102245449439924525007260971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e02db2acea71e943
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19824068630465712908912392844756252027126308282650749166972052343785498132744727343279717605015503106279478120386989203436325491775535152602987021401211186758549527466014257877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19824068630465712908912392844756252027126308282650749166972052343785498132744727343279717605015503106279478120386989203436325491775535152602987021401211186758549527466014257877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G030082P02AtanShifted.hi) = q11EdgeS003G030082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19824068630479123397473265307397886405674679437497830686514105383885703670578747610444826202349794446595381762366043259245562356849705730873880651557102245449439924525007260971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19824068630479123397473265307397886405674679437497830686514105383885703670578747610444826202349794446595381762366043259245562356849705730873880651557102245449439924525007260971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G030082P02AtanShifted.lo) = q11EdgeS003G030082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G030082P02AtanValue_exact : atanI q11EdgeS003G030082P02AtanArgument = q11EdgeS003G030082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G030082P02AtanArgument q11EdgeS003G030082P02AtanMagnitude q11EdgeS003G030082P02AtanPositive q11EdgeS003G030082P02AtanValue
    q11EdgeS003G030082P02AtanMagnitude_exact q11EdgeS003G030082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P02AtanArgument = N3.frac (574672016627854981) (132335790234375000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (132335790234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132335790234374999 rfl
  have hInt7 : (0 : Int) * 132335790234375000 ≤ (574672016627854981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 574672016627854981 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G030082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082P02AtanPositive.lo = N3.frac (19824068630465712908912392844756252027126308282650749166972052343785498132744727343279717605015503106279478120386989203436325491775535152602987021401211186758549527466014257877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cec74a59a1e5088a
  have hBridge10 : q11EdgeS003G030082P02AtanPositive.hi = N3.frac (19824068630479123397473265307397886405674679437497830686514105383885703670578747610444826202349794446595381762366043259245562356849705730873880651557102245449439924525007260971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e02db2acea71e943
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1478251049032 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19824068630465712908912392844756252027126308282650749166972052343785498132744727343279717605015503106279478120386989203436325491775535152602987021401211186758549527466014257877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13576611539993504625412574632980538011606955860578532378518933418074894621044330557790016078974356175067380454114789102661991312480908516748371090933105884872957197164899991552 rfl
  have hInt13 : (19824068630465712908912392844756252027126308282650749166972052343785498132744727343279717605015503106279478120386989203436325491775535152602987021401211186758549527466014257877 : Int) * 1099511627776 < ((1478251049032 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1168376453274666428061838356379382369552908235822452965708552549514140064860525974681674051907679100818788614537805237199027819630032236260347261593238307127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G030082P02AtanPositive.lo) = N3.frac (1478251049032) 1099511627776 := root129_rdn_cert (1478251049032 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1478251049034 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19824068630479123397473265307397886405674679437497830686514105383885703670578747610444826202349794446595381762366043259245562356849705730873880651557102245449439924525007260971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13576611653561642633775326150382362049766645678827839239797840506539037196022432832157131962252308351937662384970969216849547668087438538593151315351613786013317128443444330495 rfl
  have hInt17 : (19824068630479123397473265307397886405674679437497830686514105383885703670578747610444826202349794446595381762366043259245562356849705730873880651557102245449439924525007260971 : Int) * 1099511627776 ≤ (1478251049034 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1168376339706528419699086838977558331393218417573146104429645461049997489882423700314558168629726923948506683681625123011471464023502214415567037174730405986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G030082P02AtanPositive.hi) = N3.frac (1478251049034) 1099511627776 := root129_rup_cert (1478251049034 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G030082P02AtanValue.lo = N3.frac (184781381129) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G030082P02AtanValue.hi = N3.frac (739125524517) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1478251049032 : Int) * 137438953472 = (184781381129 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G030082P02AtanPositive.lo) = q11EdgeS003G030082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1478251049034 : Int) * 549755813888 = (739125524517 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G030082P02AtanPositive.hi) = q11EdgeS003G030082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G030082P02 : EV := ⟨⟨((-66839473335 : Rat) / 549755813888), ((-66839473333 : Rat) / 549755813888)⟩, ⟨((685564314999 : Rat) / 1099511627776), ((85695539375 : Rat) / 137438953472)⟩, ⟨((184781381129 : Rat) / 137438953472), ((739125524517 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G030082P02AtU_exact : edge q11EdgeS003G030082P02U q11EdgeS003G030082Y = q11EdgeS003G030082P02 := by
  refine q11Edge082_exact q11EdgeS003G030082P02U q11EdgeS003G030082Y q11EdgeS003G030082P02LogArgument q11EdgeS003G030082P02AtanArgument q11EdgeS003G030082P02LogValue q11EdgeS003G030082P02AtanValue q11EdgeS003G030082P02
    q11EdgeS003G030082P02LogArgument_exact q11EdgeS003G030082P02AtanArgument_exact q11EdgeS003G030082P02LogValue_exact q11EdgeS003G030082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P02U = N3.frac (574672016627854981) (316118710728845000) := rfl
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
  have hInt18 : (0 : Int) * 316118710728845000 ≤ (574672016627854981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 574672016627854981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G030082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63223742145769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63223742145768 rfl
  have hInt22 : (0 : Int) * 63223742145769 ≤ (26467158046875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26467158046875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G030082P02LogValue.lo = N3.frac (685564314999) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G030082P02LogValue.hi = N3.frac (85695539375) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (685564314999 : Int) * (1099511627776 : Int) = (685564314999 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P02LogValue.lo) = N3.frac (685564314999) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (85695539375 : Int) * (137438953472 : Int) = (85695539375 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P02LogValue.hi) = N3.frac (85695539375) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G030082P02AtanValue.lo = N3.frac (184781381129) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G030082P02AtanValue.hi = N3.frac (739125524517) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((685564314999 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-413947312777 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P02LogValue.lo) - (1 : Rat)) = N3.frac (-413947312777) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (574672016627854981 : Int) * (-413947312777 : Int) * (347576198203922841306398720000 : Int) = (-237883937011240030630604392237 : Int) * 316118710728845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P02LogValue.lo) - (1 : Rat))) = N3.frac (-237883937011240030630604392237) (347576198203922841306398720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8689404955098071032659968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26467158046875 : Int) * (184781381129 : Int) * (8689404955098071032659968 : Int) = (4890638018461088622421875 : Int) * 63223742145769 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G030082Y * q11EdgeS003G030082P02AtanValue.lo) = N3.frac (4890638018461088622421875) (8689404955098071032659968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8689404955098071032659968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (347576198203922841306398720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-237883937011240030630604392237 : Int) * 8689404955098071032659968 + (4890638018461088622421875 : Int) * 347576198203922841306398720000) * (347576198203922841306398720000 : Int) = (-42258416272796485733729392237 : Int) * 347576198203922841306398720000 * 8689404955098071032659968 := rfl
  have hBridge57 : ((q11EdgeS003G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P02AtanValue.lo)) = N3.frac (-42258416272796485733729392237) (347576198203922841306398720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((85695539375 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-51743414097 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P02LogValue.hi) - (1 : Rat)) = N3.frac (-51743414097) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43447024775490355163299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (574672016627854981 : Int) * (-51743414097 : Int) * (43447024775490355163299840000 : Int) = (-29735492126333169826747067157 : Int) * 316118710728845000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS003G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P02LogValue.hi) - (1 : Rat))) = N3.frac (-29735492126333169826747067157) (43447024775490355163299840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (34757619820392284130639872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26467158046875 : Int) * (739125524517 : Int) * (34757619820392284130639872 : Int) = (19562552073870821647734375 : Int) * 63223742145769 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G030082Y * q11EdgeS003G030082P02AtanValue.hi) = N3.frac (19562552073870821647734375) (34757619820392284130639872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43447024775490355163299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (34757619820392284130639872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43447024775490355163299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-29735492126333169826747067157 : Int) * 34757619820392284130639872 + (19562552073870821647734375 : Int) * 43447024775490355163299840000) * (43447024775490355163299840000 : Int) = (-5282302033994642767079098407 : Int) * 43447024775490355163299840000 * 34757619820392284130639872 := rfl
  have hBridge77 : ((q11EdgeS003G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P02AtanValue.hi)) = N3.frac (-5282302033994642767079098407) (43447024775490355163299840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (347576198203922841306398720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-133678946670 : Int) * 347576198203922841306398720000 ≤ (-42258416272796485733729392237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125280391127781855037214425088 rfl
  have hInt80 : (-42258416272796485733729392237 : Int) * 1099511627776 < ((-133678946670 : Int)+1) * 347576198203922841306398720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222295807076140986269184294911 rfl
  have hBridge81 : (rdn ((q11EdgeS003G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P02AtanValue.lo))) = N3.frac (-133678946670) 1099511627776 := root129_rdn_cert (-133678946670 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43447024775490355163299840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-133678946666 : Int)-1) * 43447024775490355163299840000 < (-5282302033994642767079098407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 677480152883072662574727167 rfl
  have hInt84 : (-5282302033994642767079098407 : Int) * 1099511627776 ≤ (-133678946666 : Int) * 43447024775490355163299840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42769544622607282500725112832 rfl
  have hBridge85 : (rup ((q11EdgeS003G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P02AtanValue.hi))) = N3.frac (-133678946666) 1099511627776 := root129_rup_cert (-133678946666 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G030082P02.g.lo = N3.frac (-66839473335) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-133678946670 : Int) * 549755813888 = (-66839473335 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P02AtanValue.lo))) = q11EdgeS003G030082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G030082P02.g.hi = N3.frac (-66839473333) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-133678946666 : Int) * 549755813888 = (-66839473333 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P02AtanValue.hi))) = q11EdgeS003G030082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G030082P02.l.lo = N3.frac (685564314999) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (685564314999 : Int) * 1099511627776 = (685564314999 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P02LogValue.lo) = q11EdgeS003G030082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G030082P02.l.hi = N3.frac (85695539375) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (85695539375 : Int) * 137438953472 = (85695539375 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P02LogValue.hi) = q11EdgeS003G030082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G030082P02.a.lo = N3.frac (184781381129) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (184781381129 : Int) * 137438953472 = (184781381129 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G030082P02AtanValue.lo = q11EdgeS003G030082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G030082P02.a.hi = N3.frac (739125524517) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (739125524517 : Int) * 549755813888 = (739125524517 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G030082P02AtanValue.hi = q11EdgeS003G030082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G030082P02_exact : edge (q11EdgeS003G030082X - pinnedEdge 2) q11EdgeS003G030082Y = q11EdgeS003G030082P02 := by
  rw [q11EdgeS003G030082P02U_exact]
  exact q11EdgeS003G030082P02AtU_exact

end Li2Lean.P0.Q11Data
end
