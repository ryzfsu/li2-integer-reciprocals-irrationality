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
def q11EdgeS003G030082P07U : Rat := ((47137227802790857 : Rat) / 39514838841105625)
def q11EdgeS003G030082P07LogArgument : Rat := ((2495555141447144702112607467560074 : Rat) / 1561422488638549732986172406640625)
def q11EdgeS003G030082P07AtanArgument : Rat := ((47137227802790857 : Rat) / 16541973779296875)
theorem q11EdgeS003G030082P07U_exact : q11EdgeS003G030082X - pinnedEdge 7 = q11EdgeS003G030082P07U := by
  have hBridge1 : q11EdgeS003G030082X = N3.frac (732731371992277481) (316118710728845000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39514838841105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((732731371992277481 : Int) * 32 - (36 : Int) * 316118710728845000) * (39514838841105625 : Int) = (47137227802790857 : Int) * 316118710728845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G030082X - pinnedEdge 7) = N3.frac (47137227802790857) (39514838841105625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G030082P07U = N3.frac (47137227802790857) (39514838841105625) := rfl
  have hInt9 : (39514838841105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39514838841105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (47137227802790857 : Int) * 39514838841105625 = (47137227802790857 : Int) * 39514838841105625 := rfl
  have hBridge12 : (q11EdgeS003G030082X - pinnedEdge 7) = q11EdgeS003G030082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G030082P07LogArgument_exact : q11EdgeS003G030082P07U ^ 2 + q11EdgeS003G030082Y ^ 2 = q11EdgeS003G030082P07LogArgument := by
  have hBridge1 : q11EdgeS003G030082P07U = N3.frac (47137227802790857) (39514838841105625) := rfl
  have hInt2 : (39514838841105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39514838841105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1561422488638549732986172406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47137227802790857 : Int) * (47137227802790857 : Int) * (1561422488638549732986172406640625 : Int) = (2221918244932199364340238082794449 : Int) * 39514838841105625 * 39514838841105625 := rfl
  have hBridge6 : (q11EdgeS003G030082P07U * q11EdgeS003G030082P07U) = N3.frac (2221918244932199364340238082794449) (1561422488638549732986172406640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P07U ^ 2) = (q11EdgeS003G030082P07U * q11EdgeS003G030082P07U) := pow_two q11EdgeS003G030082P07U
  have hBridge8 : (q11EdgeS003G030082P07U ^ 2) = N3.frac (2221918244932199364340238082794449) (1561422488638549732986172406640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
  have hInt10 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3997241570914687316444601361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26467158046875 : Int) * (26467158046875 : Int) * (3997241570914687316444601361 : Int) = (700510455078260064697265625 : Int) * 63223742145769 * 63223742145769 := rfl
  have hBridge14 : (q11EdgeS003G030082Y * q11EdgeS003G030082Y) = N3.frac (700510455078260064697265625) (3997241570914687316444601361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G030082Y ^ 2) = (q11EdgeS003G030082Y * q11EdgeS003G030082Y) := pow_two q11EdgeS003G030082Y
  have hBridge16 : (q11EdgeS003G030082Y ^ 2) = N3.frac (700510455078260064697265625) (3997241570914687316444601361) := hBridge15.trans hBridge14
  have hInt17 : (1561422488638549732986172406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3997241570914687316444601361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1561422488638549732986172406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2221918244932199364340238082794449 : Int) * 3997241570914687316444601361 + (700510455078260064697265625 : Int) * 1561422488638549732986172406640625) * (1561422488638549732986172406640625 : Int) = (2495555141447144702112607467560074 : Int) * 1561422488638549732986172406640625 * 3997241570914687316444601361 := rfl
  have hBridge21 : ((q11EdgeS003G030082P07U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = N3.frac (2495555141447144702112607467560074) (1561422488638549732986172406640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G030082P07LogArgument = N3.frac (2495555141447144702112607467560074) (1561422488638549732986172406640625) := rfl
  have hInt23 : (1561422488638549732986172406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1561422488638549732986172406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2495555141447144702112607467560074 : Int) * 1561422488638549732986172406640625 = (2495555141447144702112607467560074 : Int) * 1561422488638549732986172406640625 := rfl
  have hBridge26 : ((q11EdgeS003G030082P07U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = q11EdgeS003G030082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G030082P07AtanArgument_exact : q11EdgeS003G030082P07U / q11EdgeS003G030082Y = q11EdgeS003G030082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G030082P07U = N3.frac (47137227802790857) (39514838841105625) := rfl
  have hBridge2 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
  have hInt3 : (39514838841105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16541973779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26467158046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47137227802790857 : Int) * 63223742145769 * (16541973779296875 : Int) = (47137227802790857 : Int) * 39514838841105625 * (26467158046875 : Int) := rfl
  have hBridge8 : (q11EdgeS003G030082P07U / q11EdgeS003G030082Y) = N3.frac (47137227802790857) (16541973779296875) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G030082P07AtanArgument = N3.frac (47137227802790857) (16541973779296875) := rfl
  have hInt10 : (16541973779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (16541973779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (47137227802790857 : Int) * 16541973779296875 = (47137227802790857 : Int) * 16541973779296875 := rfl
  have hBridge13 : (q11EdgeS003G030082P07U / q11EdgeS003G030082Y) = q11EdgeS003G030082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G030082P07LogK : Int := 1
def q11EdgeS003G030082P07LogDown : Rat := ((878651330995 : Rat) / 1099511627776)
def q11EdgeS003G030082P07LogUp : Rat := ((219662832749 : Rat) / 274877906944)
def q11EdgeS003G030082P07LogY : Rat := ((-220860296781 : Rat) / 1978162958771)
theorem q11EdgeS003G030082P07LogK_exact : logRed q11EdgeS003G030082P07LogArgument = q11EdgeS003G030082P07LogK := by
  have hBridge1 : q11EdgeS003G030082P07LogArgument = N3.frac (2495555141447144702112607467560074) (1561422488638549732986172406640625) := rfl
  have hInt2 : (1561422488638549732986172406640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-769812122646403350642226321518826 : Int) * 2495555141447144702112607467560074 + (1230357968197091232778870680116597 : Int) * 1561422488638549732986172406640625 = 1 := rfl
  have hBridge4 : q11EdgeS003G030082P07LogArgument.num = (2495555141447144702112607467560074 : Int) ∧ q11EdgeS003G030082P07LogArgument.den = (1561422488638549732986172406640625 : Nat) := N3.canonical hInt2 (-769812122646403350642226321518826) (1230357968197091232778870680116597) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 110 ≤ 2495555141447144702112607467560074 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2495555141447144702112607467560074 : Nat) < 2 ^ (110 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2495555141447144702112607467560074 = 110 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 110 ≤ 1561422488638549732986172406640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1561422488638549732986172406640625 : Nat) < 2 ^ (110 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1561422488638549732986172406640625 = 110 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1561422488638549732986172406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1561422488638549732986172406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2495555141447144702112607467560074 : Int) * 1 * (1561422488638549732986172406640625 : Int) = (2495555141447144702112607467560074 : Int) * 1561422488638549732986172406640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G030082P07LogArgument / pow2z (0 : Int)) = N3.frac (2495555141447144702112607467560074) (1561422488638549732986172406640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1561422488638549732986172406640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1561422488638549732986172406640624 rfl
  have hInt41 : (4 : Int) * 1561422488638549732986172406640625 < (2495555141447144702112607467560074 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1240975469787235174393132776117721 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G030082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (110 : Int) - 110 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G030082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G030082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2495555141447144702112607467560074 : Int) - (Nat.log2 1561422488638549732986172406640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G030082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G030082P07LogDown_exact : rdn (q11EdgeS003G030082P07LogArgument / pow2z q11EdgeS003G030082P07LogK) = q11EdgeS003G030082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G030082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G030082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G030082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P07LogArgument = N3.frac (2495555141447144702112607467560074) (1561422488638549732986172406640625) := rfl
  have hInt10 : (1561422488638549732986172406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1561422488638549732986172406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2495555141447144702112607467560074 : Int) * 1 * (1561422488638549732986172406640625 : Int) = (1247777570723572351056303733780037 : Int) * 1561422488638549732986172406640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P07LogArgument / pow2z q11EdgeS003G030082P07LogK) = N3.frac (1247777570723572351056303733780037) (1561422488638549732986172406640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1561422488638549732986172406640625 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (878651330995 : Int) * 1561422488638549732986172406640625 ≤ (1247777570723572351056303733780037 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 871009488821590329027506514835837 rfl
  have hInt18 : (1247777570723572351056303733780037 : Int) * 1099511627776 < ((878651330995 : Int)+1) * 1561422488638549732986172406640625 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 690412999816959403958665891804787 rfl
  have hBridge19 : (rdn (q11EdgeS003G030082P07LogArgument / pow2z q11EdgeS003G030082P07LogK)) = N3.frac (878651330995) 1099511627776 := root129_rdn_cert (878651330995 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G030082P07LogDown = N3.frac (878651330995) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (878651330995 : Int) * 1099511627776 = (878651330995 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G030082P07LogArgument / pow2z q11EdgeS003G030082P07LogK)) = q11EdgeS003G030082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G030082P07LogUp_exact : rup (q11EdgeS003G030082P07LogArgument / pow2z q11EdgeS003G030082P07LogK) = q11EdgeS003G030082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G030082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G030082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G030082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P07LogArgument = N3.frac (2495555141447144702112607467560074) (1561422488638549732986172406640625) := rfl
  have hInt10 : (1561422488638549732986172406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1561422488638549732986172406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2495555141447144702112607467560074 : Int) * 1 * (1561422488638549732986172406640625 : Int) = (1247777570723572351056303733780037 : Int) * 1561422488638549732986172406640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P07LogArgument / pow2z q11EdgeS003G030082P07LogK) = N3.frac (1247777570723572351056303733780037) (1561422488638549732986172406640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1561422488638549732986172406640625 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((878651330996 : Int)-1) * 1561422488638549732986172406640625 < (1247777570723572351056303733780037 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 871009488821590329027506514835836 rfl
  have hInt18 : (1247777570723572351056303733780037 : Int) * 1099511627776 ≤ (878651330996 : Int) * 1561422488638549732986172406640625 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 690412999816959403958665891804788 rfl
  have hBridge19 : (rup (q11EdgeS003G030082P07LogArgument / pow2z q11EdgeS003G030082P07LogK)) = N3.frac (878651330996) 1099511627776 := root129_rup_cert (878651330996 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G030082P07LogUp = N3.frac (219662832749) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (878651330996 : Int) * 274877906944 = (219662832749 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G030082P07LogArgument / pow2z q11EdgeS003G030082P07LogK)) = q11EdgeS003G030082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G030082P07LogY_exact : logCoordinate q11EdgeS003G030082P07LogDown = q11EdgeS003G030082P07LogY := by
  have hBridge1 : q11EdgeS003G030082P07LogDown = N3.frac (878651330995) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((878651330995 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-220860296781 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G030082P07LogDown - (1 : Rat)) = N3.frac (-220860296781) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((878651330995 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1978162958771 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G030082P07LogDown + (1 : Rat)) = N3.frac (1978162958771) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-220860296781 : Int) * 1099511627776 * (1978162958771 : Int) = (-220860296781 : Int) * 1099511627776 * (1978162958771 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G030082P07LogDown - (1 : Rat)) / (q11EdgeS003G030082P07LogDown + (1 : Rat))) = N3.frac (-220860296781) (1978162958771) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G030082P07LogDown = ((q11EdgeS003G030082P07LogDown - (1 : Rat)) / (q11EdgeS003G030082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G030082P07LogDown = N3.frac (-220860296781) (1978162958771) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G030082P07LogY = N3.frac (-220860296781) (1978162958771) := rfl
  have hInt23 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-220860296781 : Int) * 1978162958771 = (-220860296781 : Int) * 1978162958771 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G030082P07LogDown = q11EdgeS003G030082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G030082P07LogH0 : Rat := ((354728251844592557329125732716357355282409138792603580763540235618114773493649449502571707230560104198478807654225588781610092 : Rat) / 353249359941653465682534935141832261425036897273341435466566417997678888355227687691275836325255585480815991098163734839357385)
def q11EdgeS003G030082P07LogH1 : Rat := ((90954121406033877906776624624332172772360064517510526333591402305673743488192569436926720831125818561 : Rat) / 270818611751633558032833069806905579723312860685269056523582006779803457817437543481116304785889161955)
def q11EdgeS003G030082P07LogH2 : Rat := ((4655330105465941259720886428440534396546379930814867315934244390843032607072 : Rat) / 23069231221818969504615684251430867867560998356584509999867501371316705606585)
def q11EdgeS003G030082P07LogH3 : Rat := ((170088074347069840975715123111132002380054524426791 : Rat) / 1179068364002579339511140977975472835376275813595037)
def q11EdgeS003G030082P07LogH4 : Rat := ((43483429042237730094792500 : Rat) / 387399740453910067537213659)
def q11EdgeS003G030082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082P07LogP1 : Rat := ((48779270694191398961961 : Rat) / 3913128691453637045830441)
def q11EdgeS003G030082P07LogP2 : Rat := ((2379417249457199845188129089704507748324965521 : Rat) / 15312576155877653759884947765915231628263322254481)
def q11EdgeS003G030082P07LogP3 : Rat := ((116066238105701093807304848063178729736093028862327621411220515546681 : Rat) / 59920081095633687024975803250469786668989606120998727272383120444978456121)
def q11EdgeS003G030082P07LogP4 : Rat := ((5661626447014466396970559710603197305178324267059336672931053736294193696860316005838801441 : Rat) / 234474988529552864097690969529788380712824987606293555431672733142686976465313890459840956524579361)
def q11EdgeS003G030082P07LogP5 : Rat := ((276170009028311733936763307108134144254871427893575334723697825786546789812066551659682313607388250264903790985801 : Rat) / 917530805043255755019571260108655224480615317593094637575497189604360748974617370626690483961702819430690885969256454128201)
def q11EdgeS003G030082P07LogP6 : Rat := ((13471371628009300632570662499770142264869068637376936899085262120548288206342493384879564929758903074586244204764194758280110020290115761 : Rat) / 3590416118507317554876200401607451112398965884380705435502499359983112598947584454657350331923206541084435024204854421476356554047981451828722366641)
theorem q11EdgeS003G030082P07LogH6_exact : hsum (q11EdgeS003G030082P07LogY ^ 2) 6 0 = q11EdgeS003G030082P07LogH6 := by
  have hBridge1 : q11EdgeS003G030082P07LogY = N3.frac (-220860296781) (1978162958771) := rfl
  have hInt2 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-220860296781 : Int) * (-220860296781 : Int) * (3913128691453637045830441 : Int) = (48779270694191398961961 : Int) * 1978162958771 * 1978162958771 := rfl
  have hBridge6 : (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogY) = N3.frac (48779270694191398961961) (3913128691453637045830441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P07LogY ^ 2) = (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogY) := pow_two q11EdgeS003G030082P07LogY
  have hBridge8 : (q11EdgeS003G030082P07LogY ^ 2) = N3.frac (48779270694191398961961) (3913128691453637045830441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G030082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G030082P07LogH5_exact : hsum (q11EdgeS003G030082P07LogY ^ 2) 5 1 = q11EdgeS003G030082P07LogH5 := by
  have hBridge1 : q11EdgeS003G030082P07LogY = N3.frac (-220860296781) (1978162958771) := rfl
  have hInt2 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-220860296781 : Int) * (-220860296781 : Int) * (3913128691453637045830441 : Int) = (48779270694191398961961 : Int) * 1978162958771 * 1978162958771 := rfl
  have hBridge6 : (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogY) = N3.frac (48779270694191398961961) (3913128691453637045830441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P07LogY ^ 2) = (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogY) := pow_two q11EdgeS003G030082P07LogY
  have hBridge8 : (q11EdgeS003G030082P07LogY ^ 2) = N3.frac (48779270694191398961961) (3913128691453637045830441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (48779270694191398961961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3913128691453637045830441 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G030082P07LogY ^ 2) * q11EdgeS003G030082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082P07LogY ^ 2) * q11EdgeS003G030082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082P07LogY ^ 2) * q11EdgeS003G030082P07LogH6)) = q11EdgeS003G030082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P07LogY ^ 2) 5 0 q11EdgeS003G030082P07LogH6 q11EdgeS003G030082P07LogH5 q11EdgeS003G030082P07LogH6_exact hBridge32
theorem q11EdgeS003G030082P07LogH4_exact : hsum (q11EdgeS003G030082P07LogY ^ 2) 4 2 = q11EdgeS003G030082P07LogH4 := by
  have hBridge1 : q11EdgeS003G030082P07LogY = N3.frac (-220860296781) (1978162958771) := rfl
  have hInt2 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-220860296781 : Int) * (-220860296781 : Int) * (3913128691453637045830441 : Int) = (48779270694191398961961 : Int) * 1978162958771 * 1978162958771 := rfl
  have hBridge6 : (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogY) = N3.frac (48779270694191398961961) (3913128691453637045830441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P07LogY ^ 2) = (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogY) := pow_two q11EdgeS003G030082P07LogY
  have hBridge8 : (q11EdgeS003G030082P07LogY ^ 2) = N3.frac (48779270694191398961961) (3913128691453637045830441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P07LogH4 = N3.frac (43483429042237730094792500) (387399740453910067537213659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43044415605990007504134851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (48779270694191398961961 : Int) * (1 : Int) * (43044415605990007504134851 : Int) = (48779270694191398961961 : Int) * 3913128691453637045830441 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G030082P07LogY ^ 2) * q11EdgeS003G030082P07LogH5) = N3.frac (48779270694191398961961) (43044415605990007504134851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43044415605990007504134851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (387399740453910067537213659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43044415605990007504134851 + (48779270694191398961961 : Int) * 9) * (387399740453910067537213659 : Int) = (43483429042237730094792500 : Int) * 9 * 43044415605990007504134851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082P07LogY ^ 2) * q11EdgeS003G030082P07LogH5)) = N3.frac (43483429042237730094792500) (387399740453910067537213659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (387399740453910067537213659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (387399740453910067537213659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43483429042237730094792500 : Int) * 387399740453910067537213659 = (43483429042237730094792500 : Int) * 387399740453910067537213659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082P07LogY ^ 2) * q11EdgeS003G030082P07LogH5)) = q11EdgeS003G030082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P07LogY ^ 2) 4 1 q11EdgeS003G030082P07LogH5 q11EdgeS003G030082P07LogH4 q11EdgeS003G030082P07LogH5_exact hBridge32
theorem q11EdgeS003G030082P07LogH3_exact : hsum (q11EdgeS003G030082P07LogY ^ 2) 3 3 = q11EdgeS003G030082P07LogH3 := by
  have hBridge1 : q11EdgeS003G030082P07LogY = N3.frac (-220860296781) (1978162958771) := rfl
  have hInt2 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-220860296781 : Int) * (-220860296781 : Int) * (3913128691453637045830441 : Int) = (48779270694191398961961 : Int) * 1978162958771 * 1978162958771 := rfl
  have hBridge6 : (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogY) = N3.frac (48779270694191398961961) (3913128691453637045830441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P07LogY ^ 2) = (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogY) := pow_two q11EdgeS003G030082P07LogY
  have hBridge8 : (q11EdgeS003G030082P07LogY ^ 2) = N3.frac (48779270694191398961961) (3913128691453637045830441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P07LogH3 = N3.frac (170088074347069840975715123111132002380054524426791) (1179068364002579339511140977975472835376275813595037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P07LogH4 = N3.frac (43483429042237730094792500) (387399740453910067537213659) := rfl
  have hInt19 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (387399740453910067537213659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (168438337714654191358734425425067547910896544799291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (48779270694191398961961 : Int) * (43483429042237730094792500 : Int) * (168438337714654191358734425425067547910896544799291 : Int) = (235676661773664230997242526580636352736854232500 : Int) * 3913128691453637045830441 * 387399740453910067537213659 := rfl
  have hBridge23 : ((q11EdgeS003G030082P07LogY ^ 2) * q11EdgeS003G030082P07LogH4) = N3.frac (235676661773664230997242526580636352736854232500) (168438337714654191358734425425067547910896544799291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (168438337714654191358734425425067547910896544799291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1179068364002579339511140977975472835376275813595037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 168438337714654191358734425425067547910896544799291 + (235676661773664230997242526580636352736854232500 : Int) * 7) * (1179068364002579339511140977975472835376275813595037 : Int) = (170088074347069840975715123111132002380054524426791 : Int) * 7 * 168438337714654191358734425425067547910896544799291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082P07LogY ^ 2) * q11EdgeS003G030082P07LogH4)) = N3.frac (170088074347069840975715123111132002380054524426791) (1179068364002579339511140977975472835376275813595037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1179068364002579339511140977975472835376275813595037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1179068364002579339511140977975472835376275813595037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (170088074347069840975715123111132002380054524426791 : Int) * 1179068364002579339511140977975472835376275813595037 = (170088074347069840975715123111132002380054524426791 : Int) * 1179068364002579339511140977975472835376275813595037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082P07LogY ^ 2) * q11EdgeS003G030082P07LogH4)) = q11EdgeS003G030082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P07LogY ^ 2) 3 2 q11EdgeS003G030082P07LogH4 q11EdgeS003G030082P07LogH3 q11EdgeS003G030082P07LogH4_exact hBridge32
theorem q11EdgeS003G030082P07LogH2_exact : hsum (q11EdgeS003G030082P07LogY ^ 2) 2 4 = q11EdgeS003G030082P07LogH2 := by
  have hBridge1 : q11EdgeS003G030082P07LogY = N3.frac (-220860296781) (1978162958771) := rfl
  have hInt2 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-220860296781 : Int) * (-220860296781 : Int) * (3913128691453637045830441 : Int) = (48779270694191398961961 : Int) * 1978162958771 * 1978162958771 := rfl
  have hBridge6 : (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogY) = N3.frac (48779270694191398961961) (3913128691453637045830441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P07LogY ^ 2) = (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogY) := pow_two q11EdgeS003G030082P07LogY
  have hBridge8 : (q11EdgeS003G030082P07LogY ^ 2) = N3.frac (48779270694191398961961) (3913128691453637045830441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P07LogH2 = N3.frac (4655330105465941259720886428440534396546379930814867315934244390843032607072) (23069231221818969504615684251430867867560998356584509999867501371316705606585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P07LogH3 = N3.frac (170088074347069840975715123111132002380054524426791) (1179068364002579339511140977975472835376275813595037) := rfl
  have hInt19 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1179068364002579339511140977975472835376275813595037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4613846244363793900923136850286173573512199671316901999973500274263341121317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (48779270694191398961961 : Int) * (170088074347069840975715123111132002380054524426791 : Int) * (4613846244363793900923136850286173573512199671316901999973500274263341121317 : Int) = (8296772220429471759549915630872164606836051899593063192148823315938297151 : Int) * 3913128691453637045830441 * 1179068364002579339511140977975472835376275813595037 := rfl
  have hBridge23 : ((q11EdgeS003G030082P07LogY ^ 2) * q11EdgeS003G030082P07LogH3) = N3.frac (8296772220429471759549915630872164606836051899593063192148823315938297151) (4613846244363793900923136850286173573512199671316901999973500274263341121317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4613846244363793900923136850286173573512199671316901999973500274263341121317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23069231221818969504615684251430867867560998356584509999867501371316705606585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4613846244363793900923136850286173573512199671316901999973500274263341121317 + (8296772220429471759549915630872164606836051899593063192148823315938297151 : Int) * 5) * (23069231221818969504615684251430867867560998356584509999867501371316705606585 : Int) = (4655330105465941259720886428440534396546379930814867315934244390843032607072 : Int) * 5 * 4613846244363793900923136850286173573512199671316901999973500274263341121317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082P07LogY ^ 2) * q11EdgeS003G030082P07LogH3)) = N3.frac (4655330105465941259720886428440534396546379930814867315934244390843032607072) (23069231221818969504615684251430867867560998356584509999867501371316705606585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23069231221818969504615684251430867867560998356584509999867501371316705606585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23069231221818969504615684251430867867560998356584509999867501371316705606585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4655330105465941259720886428440534396546379930814867315934244390843032607072 : Int) * 23069231221818969504615684251430867867560998356584509999867501371316705606585 = (4655330105465941259720886428440534396546379930814867315934244390843032607072 : Int) * 23069231221818969504615684251430867867560998356584509999867501371316705606585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082P07LogY ^ 2) * q11EdgeS003G030082P07LogH3)) = q11EdgeS003G030082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P07LogY ^ 2) 2 3 q11EdgeS003G030082P07LogH3 q11EdgeS003G030082P07LogH2 q11EdgeS003G030082P07LogH3_exact hBridge32
theorem q11EdgeS003G030082P07LogH1_exact : hsum (q11EdgeS003G030082P07LogY ^ 2) 1 5 = q11EdgeS003G030082P07LogH1 := by
  have hBridge1 : q11EdgeS003G030082P07LogY = N3.frac (-220860296781) (1978162958771) := rfl
  have hInt2 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-220860296781 : Int) * (-220860296781 : Int) * (3913128691453637045830441 : Int) = (48779270694191398961961 : Int) * 1978162958771 * 1978162958771 := rfl
  have hBridge6 : (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogY) = N3.frac (48779270694191398961961) (3913128691453637045830441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P07LogY ^ 2) = (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogY) := pow_two q11EdgeS003G030082P07LogY
  have hBridge8 : (q11EdgeS003G030082P07LogY ^ 2) = N3.frac (48779270694191398961961) (3913128691453637045830441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P07LogH1 = N3.frac (90954121406033877906776624624332172772360064517510526333591402305673743488192569436926720831125818561) (270818611751633558032833069806905579723312860685269056523582006779803457817437543481116304785889161955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P07LogH2 = N3.frac (4655330105465941259720886428440534396546379930814867315934244390843032607072) (23069231221818969504615684251430867867560998356584509999867501371316705606585) := rfl
  have hInt19 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23069231221818969504615684251430867867560998356584509999867501371316705606585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90272870583877852677611023268968526574437620228423018841194002259934485939145847827038768261963053985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (48779270694191398961961 : Int) * (4655330105465941259720886428440534396546379930814867315934244390843032607072 : Int) * (90272870583877852677611023268968526574437620228423018841194002259934485939145847827038768261963053985 : Int) = (227083607385341743055200451787882065974148096362502497465800015246419183015573869962650856387588192 : Int) * 3913128691453637045830441 * 23069231221818969504615684251430867867560998356584509999867501371316705606585 := rfl
  have hBridge23 : ((q11EdgeS003G030082P07LogY ^ 2) * q11EdgeS003G030082P07LogH2) = N3.frac (227083607385341743055200451787882065974148096362502497465800015246419183015573869962650856387588192) (90272870583877852677611023268968526574437620228423018841194002259934485939145847827038768261963053985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90272870583877852677611023268968526574437620228423018841194002259934485939145847827038768261963053985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (270818611751633558032833069806905579723312860685269056523582006779803457817437543481116304785889161955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 90272870583877852677611023268968526574437620228423018841194002259934485939145847827038768261963053985 + (227083607385341743055200451787882065974148096362502497465800015246419183015573869962650856387588192 : Int) * 3) * (270818611751633558032833069806905579723312860685269056523582006779803457817437543481116304785889161955 : Int) = (90954121406033877906776624624332172772360064517510526333591402305673743488192569436926720831125818561 : Int) * 3 * 90272870583877852677611023268968526574437620228423018841194002259934485939145847827038768261963053985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082P07LogY ^ 2) * q11EdgeS003G030082P07LogH2)) = N3.frac (90954121406033877906776624624332172772360064517510526333591402305673743488192569436926720831125818561) (270818611751633558032833069806905579723312860685269056523582006779803457817437543481116304785889161955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (270818611751633558032833069806905579723312860685269056523582006779803457817437543481116304785889161955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (270818611751633558032833069806905579723312860685269056523582006779803457817437543481116304785889161955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (90954121406033877906776624624332172772360064517510526333591402305673743488192569436926720831125818561 : Int) * 270818611751633558032833069806905579723312860685269056523582006779803457817437543481116304785889161955 = (90954121406033877906776624624332172772360064517510526333591402305673743488192569436926720831125818561 : Int) * 270818611751633558032833069806905579723312860685269056523582006779803457817437543481116304785889161955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082P07LogY ^ 2) * q11EdgeS003G030082P07LogH2)) = q11EdgeS003G030082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P07LogY ^ 2) 1 4 q11EdgeS003G030082P07LogH2 q11EdgeS003G030082P07LogH1 q11EdgeS003G030082P07LogH2_exact hBridge32
theorem q11EdgeS003G030082P07LogH0_exact : hsum (q11EdgeS003G030082P07LogY ^ 2) 0 6 = q11EdgeS003G030082P07LogH0 := by
  have hBridge1 : q11EdgeS003G030082P07LogY = N3.frac (-220860296781) (1978162958771) := rfl
  have hInt2 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-220860296781 : Int) * (-220860296781 : Int) * (3913128691453637045830441 : Int) = (48779270694191398961961 : Int) * 1978162958771 * 1978162958771 := rfl
  have hBridge6 : (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogY) = N3.frac (48779270694191398961961) (3913128691453637045830441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P07LogY ^ 2) = (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogY) := pow_two q11EdgeS003G030082P07LogY
  have hBridge8 : (q11EdgeS003G030082P07LogY ^ 2) = N3.frac (48779270694191398961961) (3913128691453637045830441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P07LogH0 = N3.frac (354728251844592557329125732716357355282409138792603580763540235618114773493649449502571707230560104198478807654225588781610092) (353249359941653465682534935141832261425036897273341435466566417997678888355227687691275836325255585480815991098163734839357385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P07LogH1 = N3.frac (90954121406033877906776624624332172772360064517510526333591402305673743488192569436926720831125818561) (270818611751633558032833069806905579723312860685269056523582006779803457817437543481116304785889161955) := rfl
  have hInt19 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (270818611751633558032833069806905579723312860685269056523582006779803457817437543481116304785889161955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (353249359941653465682534935141832261425036897273341435466566417997678888355227687691275836325255585480815991098163734839357385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (48779270694191398961961 : Int) * (90954121406033877906776624624332172772360064517510526333591402305673743488192569436926720831125818561 : Int) * (353249359941653465682534935141832261425036897273341435466566417997678888355227687691275836325255585480815991098163734839357385 : Int) = (1478891902939091646590797574525093857372241519262145296973817620435885138421761811295870905304518717662816556061853942252707 : Int) * 3913128691453637045830441 * 270818611751633558032833069806905579723312860685269056523582006779803457817437543481116304785889161955 := rfl
  have hBridge23 : ((q11EdgeS003G030082P07LogY ^ 2) * q11EdgeS003G030082P07LogH1) = N3.frac (1478891902939091646590797574525093857372241519262145296973817620435885138421761811295870905304518717662816556061853942252707) (353249359941653465682534935141832261425036897273341435466566417997678888355227687691275836325255585480815991098163734839357385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (353249359941653465682534935141832261425036897273341435466566417997678888355227687691275836325255585480815991098163734839357385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (353249359941653465682534935141832261425036897273341435466566417997678888355227687691275836325255585480815991098163734839357385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 353249359941653465682534935141832261425036897273341435466566417997678888355227687691275836325255585480815991098163734839357385 + (1478891902939091646590797574525093857372241519262145296973817620435885138421761811295870905304518717662816556061853942252707 : Int) * 1) * (353249359941653465682534935141832261425036897273341435466566417997678888355227687691275836325255585480815991098163734839357385 : Int) = (354728251844592557329125732716357355282409138792603580763540235618114773493649449502571707230560104198478807654225588781610092 : Int) * 1 * 353249359941653465682534935141832261425036897273341435466566417997678888355227687691275836325255585480815991098163734839357385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082P07LogY ^ 2) * q11EdgeS003G030082P07LogH1)) = N3.frac (354728251844592557329125732716357355282409138792603580763540235618114773493649449502571707230560104198478807654225588781610092) (353249359941653465682534935141832261425036897273341435466566417997678888355227687691275836325255585480815991098163734839357385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (353249359941653465682534935141832261425036897273341435466566417997678888355227687691275836325255585480815991098163734839357385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (353249359941653465682534935141832261425036897273341435466566417997678888355227687691275836325255585480815991098163734839357385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (354728251844592557329125732716357355282409138792603580763540235618114773493649449502571707230560104198478807654225588781610092 : Int) * 353249359941653465682534935141832261425036897273341435466566417997678888355227687691275836325255585480815991098163734839357385 = (354728251844592557329125732716357355282409138792603580763540235618114773493649449502571707230560104198478807654225588781610092 : Int) * 353249359941653465682534935141832261425036897273341435466566417997678888355227687691275836325255585480815991098163734839357385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082P07LogY ^ 2) * q11EdgeS003G030082P07LogH1)) = q11EdgeS003G030082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P07LogY ^ 2) 0 5 q11EdgeS003G030082P07LogH1 q11EdgeS003G030082P07LogH0 q11EdgeS003G030082P07LogH1_exact hBridge32
theorem q11EdgeS003G030082P07LogP0_exact : (q11EdgeS003G030082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G030082P07LogP0 := by
  have hBridge1 : q11EdgeS003G030082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G030082P07LogP1_exact : (q11EdgeS003G030082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G030082P07LogP1 := by
  have hBridge1 : q11EdgeS003G030082P07LogP1 = N3.frac (48779270694191398961961) (3913128691453637045830441) := rfl
  have hBridge2 : q11EdgeS003G030082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082P07LogY = N3.frac (-220860296781) (1978162958771) := rfl
  have hInt4 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-220860296781 : Int) * (-220860296781 : Int) * (3913128691453637045830441 : Int) = (48779270694191398961961 : Int) * 1978162958771 * 1978162958771 := rfl
  have hBridge8 : (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogY) = N3.frac (48779270694191398961961) (3913128691453637045830441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P07LogY ^ 2) = (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogY) := pow_two q11EdgeS003G030082P07LogY
  have hBridge10 : (q11EdgeS003G030082P07LogY ^ 2) = N3.frac (48779270694191398961961) (3913128691453637045830441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (48779270694191398961961 : Int) * (3913128691453637045830441 : Int) = (48779270694191398961961 : Int) * 1 * 3913128691453637045830441 := rfl
  have hBridge15 : (q11EdgeS003G030082P07LogP0 * (q11EdgeS003G030082P07LogY ^ 2)) = N3.frac (48779270694191398961961) (3913128691453637045830441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48779270694191398961961 : Int) * 3913128691453637045830441 = (48779270694191398961961 : Int) * 3913128691453637045830441 := rfl
  have hBridge19 : (q11EdgeS003G030082P07LogP0 * (q11EdgeS003G030082P07LogY ^ 2)) = q11EdgeS003G030082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P07LogY ^ 2) 0 q11EdgeS003G030082P07LogP0 q11EdgeS003G030082P07LogP1 q11EdgeS003G030082P07LogP0_exact hBridge19
theorem q11EdgeS003G030082P07LogP2_exact : (q11EdgeS003G030082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G030082P07LogP2 := by
  have hBridge1 : q11EdgeS003G030082P07LogP2 = N3.frac (2379417249457199845188129089704507748324965521) (15312576155877653759884947765915231628263322254481) := rfl
  have hBridge2 : q11EdgeS003G030082P07LogP1 = N3.frac (48779270694191398961961) (3913128691453637045830441) := rfl
  have hBridge3 : q11EdgeS003G030082P07LogY = N3.frac (-220860296781) (1978162958771) := rfl
  have hInt4 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-220860296781 : Int) * (-220860296781 : Int) * (3913128691453637045830441 : Int) = (48779270694191398961961 : Int) * 1978162958771 * 1978162958771 := rfl
  have hBridge8 : (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogY) = N3.frac (48779270694191398961961) (3913128691453637045830441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P07LogY ^ 2) = (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogY) := pow_two q11EdgeS003G030082P07LogY
  have hBridge10 : (q11EdgeS003G030082P07LogY ^ 2) = N3.frac (48779270694191398961961) (3913128691453637045830441) := hBridge9.trans hBridge8
  have hInt11 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15312576155877653759884947765915231628263322254481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48779270694191398961961 : Int) * (48779270694191398961961 : Int) * (15312576155877653759884947765915231628263322254481 : Int) = (2379417249457199845188129089704507748324965521 : Int) * 3913128691453637045830441 * 3913128691453637045830441 := rfl
  have hBridge15 : (q11EdgeS003G030082P07LogP1 * (q11EdgeS003G030082P07LogY ^ 2)) = N3.frac (2379417249457199845188129089704507748324965521) (15312576155877653759884947765915231628263322254481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15312576155877653759884947765915231628263322254481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15312576155877653759884947765915231628263322254481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2379417249457199845188129089704507748324965521 : Int) * 15312576155877653759884947765915231628263322254481 = (2379417249457199845188129089704507748324965521 : Int) * 15312576155877653759884947765915231628263322254481 := rfl
  have hBridge19 : (q11EdgeS003G030082P07LogP1 * (q11EdgeS003G030082P07LogY ^ 2)) = q11EdgeS003G030082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P07LogY ^ 2) 1 q11EdgeS003G030082P07LogP1 q11EdgeS003G030082P07LogP2 q11EdgeS003G030082P07LogP1_exact hBridge19
theorem q11EdgeS003G030082P07LogP3_exact : (q11EdgeS003G030082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G030082P07LogP3 := by
  have hBridge1 : q11EdgeS003G030082P07LogP3 = N3.frac (116066238105701093807304848063178729736093028862327621411220515546681) (59920081095633687024975803250469786668989606120998727272383120444978456121) := rfl
  have hBridge2 : q11EdgeS003G030082P07LogP2 = N3.frac (2379417249457199845188129089704507748324965521) (15312576155877653759884947765915231628263322254481) := rfl
  have hBridge3 : q11EdgeS003G030082P07LogY = N3.frac (-220860296781) (1978162958771) := rfl
  have hInt4 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-220860296781 : Int) * (-220860296781 : Int) * (3913128691453637045830441 : Int) = (48779270694191398961961 : Int) * 1978162958771 * 1978162958771 := rfl
  have hBridge8 : (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogY) = N3.frac (48779270694191398961961) (3913128691453637045830441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P07LogY ^ 2) = (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogY) := pow_two q11EdgeS003G030082P07LogY
  have hBridge10 : (q11EdgeS003G030082P07LogY ^ 2) = N3.frac (48779270694191398961961) (3913128691453637045830441) := hBridge9.trans hBridge8
  have hInt11 : (15312576155877653759884947765915231628263322254481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59920081095633687024975803250469786668989606120998727272383120444978456121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2379417249457199845188129089704507748324965521 : Int) * (48779270694191398961961 : Int) * (59920081095633687024975803250469786668989606120998727272383120444978456121 : Int) = (116066238105701093807304848063178729736093028862327621411220515546681 : Int) * 15312576155877653759884947765915231628263322254481 * 3913128691453637045830441 := rfl
  have hBridge15 : (q11EdgeS003G030082P07LogP2 * (q11EdgeS003G030082P07LogY ^ 2)) = N3.frac (116066238105701093807304848063178729736093028862327621411220515546681) (59920081095633687024975803250469786668989606120998727272383120444978456121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (59920081095633687024975803250469786668989606120998727272383120444978456121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (59920081095633687024975803250469786668989606120998727272383120444978456121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116066238105701093807304848063178729736093028862327621411220515546681 : Int) * 59920081095633687024975803250469786668989606120998727272383120444978456121 = (116066238105701093807304848063178729736093028862327621411220515546681 : Int) * 59920081095633687024975803250469786668989606120998727272383120444978456121 := rfl
  have hBridge19 : (q11EdgeS003G030082P07LogP2 * (q11EdgeS003G030082P07LogY ^ 2)) = q11EdgeS003G030082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P07LogY ^ 2) 2 q11EdgeS003G030082P07LogP2 q11EdgeS003G030082P07LogP3 q11EdgeS003G030082P07LogP2_exact hBridge19
theorem q11EdgeS003G030082P07LogP4_exact : (q11EdgeS003G030082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G030082P07LogP4 := by
  have hBridge1 : q11EdgeS003G030082P07LogP4 = N3.frac (5661626447014466396970559710603197305178324267059336672931053736294193696860316005838801441) (234474988529552864097690969529788380712824987606293555431672733142686976465313890459840956524579361) := rfl
  have hBridge2 : q11EdgeS003G030082P07LogP3 = N3.frac (116066238105701093807304848063178729736093028862327621411220515546681) (59920081095633687024975803250469786668989606120998727272383120444978456121) := rfl
  have hBridge3 : q11EdgeS003G030082P07LogY = N3.frac (-220860296781) (1978162958771) := rfl
  have hInt4 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-220860296781 : Int) * (-220860296781 : Int) * (3913128691453637045830441 : Int) = (48779270694191398961961 : Int) * 1978162958771 * 1978162958771 := rfl
  have hBridge8 : (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogY) = N3.frac (48779270694191398961961) (3913128691453637045830441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P07LogY ^ 2) = (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogY) := pow_two q11EdgeS003G030082P07LogY
  have hBridge10 : (q11EdgeS003G030082P07LogY ^ 2) = N3.frac (48779270694191398961961) (3913128691453637045830441) := hBridge9.trans hBridge8
  have hInt11 : (59920081095633687024975803250469786668989606120998727272383120444978456121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (234474988529552864097690969529788380712824987606293555431672733142686976465313890459840956524579361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116066238105701093807304848063178729736093028862327621411220515546681 : Int) * (48779270694191398961961 : Int) * (234474988529552864097690969529788380712824987606293555431672733142686976465313890459840956524579361 : Int) = (5661626447014466396970559710603197305178324267059336672931053736294193696860316005838801441 : Int) * 59920081095633687024975803250469786668989606120998727272383120444978456121 * 3913128691453637045830441 := rfl
  have hBridge15 : (q11EdgeS003G030082P07LogP3 * (q11EdgeS003G030082P07LogY ^ 2)) = N3.frac (5661626447014466396970559710603197305178324267059336672931053736294193696860316005838801441) (234474988529552864097690969529788380712824987606293555431672733142686976465313890459840956524579361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (234474988529552864097690969529788380712824987606293555431672733142686976465313890459840956524579361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (234474988529552864097690969529788380712824987606293555431672733142686976465313890459840956524579361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5661626447014466396970559710603197305178324267059336672931053736294193696860316005838801441 : Int) * 234474988529552864097690969529788380712824987606293555431672733142686976465313890459840956524579361 = (5661626447014466396970559710603197305178324267059336672931053736294193696860316005838801441 : Int) * 234474988529552864097690969529788380712824987606293555431672733142686976465313890459840956524579361 := rfl
  have hBridge19 : (q11EdgeS003G030082P07LogP3 * (q11EdgeS003G030082P07LogY ^ 2)) = q11EdgeS003G030082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P07LogY ^ 2) 3 q11EdgeS003G030082P07LogP3 q11EdgeS003G030082P07LogP4 q11EdgeS003G030082P07LogP3_exact hBridge19
theorem q11EdgeS003G030082P07LogP5_exact : (q11EdgeS003G030082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G030082P07LogP5 := by
  have hBridge1 : q11EdgeS003G030082P07LogP5 = N3.frac (276170009028311733936763307108134144254871427893575334723697825786546789812066551659682313607388250264903790985801) (917530805043255755019571260108655224480615317593094637575497189604360748974617370626690483961702819430690885969256454128201) := rfl
  have hBridge2 : q11EdgeS003G030082P07LogP4 = N3.frac (5661626447014466396970559710603197305178324267059336672931053736294193696860316005838801441) (234474988529552864097690969529788380712824987606293555431672733142686976465313890459840956524579361) := rfl
  have hBridge3 : q11EdgeS003G030082P07LogY = N3.frac (-220860296781) (1978162958771) := rfl
  have hInt4 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-220860296781 : Int) * (-220860296781 : Int) * (3913128691453637045830441 : Int) = (48779270694191398961961 : Int) * 1978162958771 * 1978162958771 := rfl
  have hBridge8 : (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogY) = N3.frac (48779270694191398961961) (3913128691453637045830441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P07LogY ^ 2) = (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogY) := pow_two q11EdgeS003G030082P07LogY
  have hBridge10 : (q11EdgeS003G030082P07LogY ^ 2) = N3.frac (48779270694191398961961) (3913128691453637045830441) := hBridge9.trans hBridge8
  have hInt11 : (234474988529552864097690969529788380712824987606293555431672733142686976465313890459840956524579361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (917530805043255755019571260108655224480615317593094637575497189604360748974617370626690483961702819430690885969256454128201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5661626447014466396970559710603197305178324267059336672931053736294193696860316005838801441 : Int) * (48779270694191398961961 : Int) * (917530805043255755019571260108655224480615317593094637575497189604360748974617370626690483961702819430690885969256454128201 : Int) = (276170009028311733936763307108134144254871427893575334723697825786546789812066551659682313607388250264903790985801 : Int) * 234474988529552864097690969529788380712824987606293555431672733142686976465313890459840956524579361 * 3913128691453637045830441 := rfl
  have hBridge15 : (q11EdgeS003G030082P07LogP4 * (q11EdgeS003G030082P07LogY ^ 2)) = N3.frac (276170009028311733936763307108134144254871427893575334723697825786546789812066551659682313607388250264903790985801) (917530805043255755019571260108655224480615317593094637575497189604360748974617370626690483961702819430690885969256454128201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (917530805043255755019571260108655224480615317593094637575497189604360748974617370626690483961702819430690885969256454128201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (917530805043255755019571260108655224480615317593094637575497189604360748974617370626690483961702819430690885969256454128201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (276170009028311733936763307108134144254871427893575334723697825786546789812066551659682313607388250264903790985801 : Int) * 917530805043255755019571260108655224480615317593094637575497189604360748974617370626690483961702819430690885969256454128201 = (276170009028311733936763307108134144254871427893575334723697825786546789812066551659682313607388250264903790985801 : Int) * 917530805043255755019571260108655224480615317593094637575497189604360748974617370626690483961702819430690885969256454128201 := rfl
  have hBridge19 : (q11EdgeS003G030082P07LogP4 * (q11EdgeS003G030082P07LogY ^ 2)) = q11EdgeS003G030082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P07LogY ^ 2) 4 q11EdgeS003G030082P07LogP4 q11EdgeS003G030082P07LogP5 q11EdgeS003G030082P07LogP4_exact hBridge19
theorem q11EdgeS003G030082P07LogP6_exact : (q11EdgeS003G030082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G030082P07LogP6 := by
  have hBridge1 : q11EdgeS003G030082P07LogP6 = N3.frac (13471371628009300632570662499770142264869068637376936899085262120548288206342493384879564929758903074586244204764194758280110020290115761) (3590416118507317554876200401607451112398965884380705435502499359983112598947584454657350331923206541084435024204854421476356554047981451828722366641) := rfl
  have hBridge2 : q11EdgeS003G030082P07LogP5 = N3.frac (276170009028311733936763307108134144254871427893575334723697825786546789812066551659682313607388250264903790985801) (917530805043255755019571260108655224480615317593094637575497189604360748974617370626690483961702819430690885969256454128201) := rfl
  have hBridge3 : q11EdgeS003G030082P07LogY = N3.frac (-220860296781) (1978162958771) := rfl
  have hInt4 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-220860296781 : Int) * (-220860296781 : Int) * (3913128691453637045830441 : Int) = (48779270694191398961961 : Int) * 1978162958771 * 1978162958771 := rfl
  have hBridge8 : (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogY) = N3.frac (48779270694191398961961) (3913128691453637045830441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P07LogY ^ 2) = (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogY) := pow_two q11EdgeS003G030082P07LogY
  have hBridge10 : (q11EdgeS003G030082P07LogY ^ 2) = N3.frac (48779270694191398961961) (3913128691453637045830441) := hBridge9.trans hBridge8
  have hInt11 : (917530805043255755019571260108655224480615317593094637575497189604360748974617370626690483961702819430690885969256454128201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3590416118507317554876200401607451112398965884380705435502499359983112598947584454657350331923206541084435024204854421476356554047981451828722366641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (276170009028311733936763307108134144254871427893575334723697825786546789812066551659682313607388250264903790985801 : Int) * (48779270694191398961961 : Int) * (3590416118507317554876200401607451112398965884380705435502499359983112598947584454657350331923206541084435024204854421476356554047981451828722366641 : Int) = (13471371628009300632570662499770142264869068637376936899085262120548288206342493384879564929758903074586244204764194758280110020290115761 : Int) * 917530805043255755019571260108655224480615317593094637575497189604360748974617370626690483961702819430690885969256454128201 * 3913128691453637045830441 := rfl
  have hBridge15 : (q11EdgeS003G030082P07LogP5 * (q11EdgeS003G030082P07LogY ^ 2)) = N3.frac (13471371628009300632570662499770142264869068637376936899085262120548288206342493384879564929758903074586244204764194758280110020290115761) (3590416118507317554876200401607451112398965884380705435502499359983112598947584454657350331923206541084435024204854421476356554047981451828722366641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3590416118507317554876200401607451112398965884380705435502499359983112598947584454657350331923206541084435024204854421476356554047981451828722366641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3590416118507317554876200401607451112398965884380705435502499359983112598947584454657350331923206541084435024204854421476356554047981451828722366641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13471371628009300632570662499770142264869068637376936899085262120548288206342493384879564929758903074586244204764194758280110020290115761 : Int) * 3590416118507317554876200401607451112398965884380705435502499359983112598947584454657350331923206541084435024204854421476356554047981451828722366641 = (13471371628009300632570662499770142264869068637376936899085262120548288206342493384879564929758903074586244204764194758280110020290115761 : Int) * 3590416118507317554876200401607451112398965884380705435502499359983112598947584454657350331923206541084435024204854421476356554047981451828722366641 := rfl
  have hBridge19 : (q11EdgeS003G030082P07LogP5 * (q11EdgeS003G030082P07LogY ^ 2)) = q11EdgeS003G030082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P07LogY ^ 2) 5 q11EdgeS003G030082P07LogP5 q11EdgeS003G030082P07LogP6 q11EdgeS003G030082P07LogP5_exact hBridge19
def q11EdgeS003G030082P07LogPositive : QI := ⟨((257788169437 : Rat) / 549755813888), ((257788169439 : Rat) / 549755813888)⟩
theorem q11EdgeS003G030082P07LogPositive_exact : logPos q11EdgeS003G030082P07LogArgument q11EdgeS003G030082P07LogK = q11EdgeS003G030082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G030082P07LogArgument q11EdgeS003G030082P07LogK q11EdgeS003G030082P07LogDown q11EdgeS003G030082P07LogUp q11EdgeS003G030082P07LogY q11EdgeS003G030082P07LogH0 q11EdgeS003G030082P07LogP6 q11EdgeS003G030082P07LogPositive
    q11EdgeS003G030082P07LogDown_exact q11EdgeS003G030082P07LogUp_exact q11EdgeS003G030082P07LogY_exact q11EdgeS003G030082P07LogH0_exact q11EdgeS003G030082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P07LogDown = N3.frac (878651330995) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G030082P07LogUp = N3.frac (219662832749) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G030082P07LogY = N3.frac (-220860296781) (1978162958771) := rfl
  have hBridge7 : q11EdgeS003G030082P07LogH0 = N3.frac (354728251844592557329125732716357355282409138792603580763540235618114773493649449502571707230560104198478807654225588781610092) (353249359941653465682534935141832261425036897273341435466566417997678888355227687691275836325255585480815991098163734839357385) := rfl
  have hBridge8 : q11EdgeS003G030082P07LogP6 = N3.frac (13471371628009300632570662499770142264869068637376936899085262120548288206342493384879564929758903074586244204764194758280110020290115761) (3590416118507317554876200401607451112398965884380705435502499359983112598947584454657350331923206541084435024204854421476356554047981451828722366641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (878651330995 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 878651330994 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G030082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1978162958771 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1978162958770 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-220860296781 : Int) * 1 < (0 : Int) * 1978162958771 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 220860296780 rfl
  have hBridge16 : q11EdgeS003G030082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G030082P07LogY) = N3.frac (220860296781) (1978162958771) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-220860296781) (1978162958771))
  have hInt18 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (353249359941653465682534935141832261425036897273341435466566417997678888355227687691275836325255585480815991098163734839357385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (698784799046143183600529618279739490794732957528078676324255382274475615199139380368754946389065108887524869610154371214835099091889373835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-220860296781 : Int) * (354728251844592557329125732716357355282409138792603580763540235618114773493649449502571707230560104198478807654225588781610092 : Int) * (698784799046143183600529618279739490794732957528078676324255382274475615199139380368754946389065108887524869610154371214835099091889373835 : Int) = (-78345386979002022901734466022998766780925140462401046855118799022851495853528009635915260081675348206134313587251277967030869114144713852 : Int) * 1978162958771 * 353249359941653465682534935141832261425036897273341435466566417997678888355227687691275836325255585480815991098163734839357385 := rfl
  have hBridge22 : (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogH0) = N3.frac (-78345386979002022901734466022998766780925140462401046855118799022851495853528009635915260081675348206134313587251277967030869114144713852) (698784799046143183600529618279739490794732957528078676324255382274475615199139380368754946389065108887524869610154371214835099091889373835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (698784799046143183600529618279739490794732957528078676324255382274475615199139380368754946389065108887524869610154371214835099091889373835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (698784799046143183600529618279739490794732957528078676324255382274475615199139380368754946389065108887524869610154371214835099091889373835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-78345386979002022901734466022998766780925140462401046855118799022851495853528009635915260081675348206134313587251277967030869114144713852 : Int) * (698784799046143183600529618279739490794732957528078676324255382274475615199139380368754946389065108887524869610154371214835099091889373835 : Int) = (-156690773958004045803468932045997533561850280924802093710237598045702991707056019271830520163350696412268627174502555934061738228289427704 : Int) * 1 * 698784799046143183600529618279739490794732957528078676324255382274475615199139380368754946389065108887524869610154371214835099091889373835 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogH0)) = N3.frac (-156690773958004045803468932045997533561850280924802093710237598045702991707056019271830520163350696412268627174502555934061738228289427704) (698784799046143183600529618279739490794732957528078676324255382274475615199139380368754946389065108887524869610154371214835099091889373835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3590416118507317554876200401607451112398965884380705435502499359983112598947584454657350331923206541084435024204854421476356554047981451828722366641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7102428172205524666368373745054133956982873637647224959277826241109727855328201165568388623580309186069326758415975824008990966976512765849633645515266028758211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (220860296781 : Int) * (13471371628009300632570662499770142264869068637376936899085262120548288206342493384879564929758903074586244204764194758280110020290115761 : Int) * (7102428172205524666368373745054133956982873637647224959277826241109727855328201165568388623580309186069326758415975824008990966976512765849633645515266028758211 : Int) = (2975291135809277269937807554653020964901574009358129552896680839367472331694325255516029968328710751830131273844361388436229656210606898695305665341 : Int) * 1978162958771 * 3590416118507317554876200401607451112398965884380705435502499359983112598947584454657350331923206541084435024204854421476356554047981451828722366641 := rfl
  have hBridge32 : ((-q11EdgeS003G030082P07LogY) * q11EdgeS003G030082P07LogP6) = N3.frac (2975291135809277269937807554653020964901574009358129552896680839367472331694325255516029968328710751830131273844361388436229656210606898695305665341) (7102428172205524666368373745054133956982873637647224959277826241109727855328201165568388623580309186069326758415975824008990966976512765849633645515266028758211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1978162958771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-220860296781 : Int) * (-220860296781 : Int) * (3913128691453637045830441 : Int) = (48779270694191398961961 : Int) * 1978162958771 * 1978162958771 := rfl
  have hBridge37 : (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogY) = N3.frac (48779270694191398961961) (3913128691453637045830441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G030082P07LogY ^ 2) = (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogY) := pow_two q11EdgeS003G030082P07LogY
  have hBridge39 : (q11EdgeS003G030082P07LogY ^ 2) = N3.frac (48779270694191398961961) (3913128691453637045830441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3913128691453637045830441 - (48779270694191398961961 : Int) * 1) * (3913128691453637045830441 : Int) = (3864349420759445646868480 : Int) * 1 * 3913128691453637045830441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G030082P07LogY ^ 2)) = N3.frac (3864349420759445646868480) (3913128691453637045830441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7102428172205524666368373745054133956982873637647224959277826241109727855328201165568388623580309186069326758415975824008990966976512765849633645515266028758211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3913128691453637045830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7013892554362257242901608203235657020762856552364728945093028495735410201229721678755979145083252559507892960801811953826752633603600891972517795927223781294080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3864349420759445646868480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2975291135809277269937807554653020964901574009358129552896680839367472331694325255516029968328710751830131273844361388436229656210606898695305665341 : Int) * 3913128691453637045830441 * (7013892554362257242901608203235657020762856552364728945093028495735410201229721678755979145083252559507892960801811953826752633603600891972517795927223781294080 : Int) = (2975291135809277269937807554653020964901574009358129552896680839367472331694325255516029968328710751830131273844361388436229656210606898695305665341 : Int) * 7102428172205524666368373745054133956982873637647224959277826241109727855328201165568388623580309186069326758415975824008990966976512765849633645515266028758211 * (3864349420759445646868480 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G030082P07LogY) * q11EdgeS003G030082P07LogP6) / ((1 : Rat) - (q11EdgeS003G030082P07LogY ^ 2))) = N3.frac (2975291135809277269937807554653020964901574009358129552896680839367472331694325255516029968328710751830131273844361388436229656210606898695305665341) (7013892554362257242901608203235657020762856552364728945093028495735410201229721678755979145083252559507892960801811953826752633603600891972517795927223781294080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7013892554362257242901608203235657020762856552364728945093028495735410201229721678755979145083252559507892960801811953826752633603600891972517795927223781294080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3506946277181128621450804101617828510381428276182364472546514247867705100614860839377989572541626279753946480400905976913376316801800445986258897963611890647040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2975291135809277269937807554653020964901574009358129552896680839367472331694325255516029968328710751830131273844361388436229656210606898695305665341 : Int) * (3506946277181128621450804101617828510381428276182364472546514247867705100614860839377989572541626279753946480400905976913376316801800445986258897963611890647040 : Int) = (2975291135809277269937807554653020964901574009358129552896680839367472331694325255516029968328710751830131273844361388436229656210606898695305665341 : Int) * 1 * 7013892554362257242901608203235657020762856552364728945093028495735410201229721678755979145083252559507892960801811953826752633603600891972517795927223781294080 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G030082P07LogY) * q11EdgeS003G030082P07LogP6) / ((1 : Rat) - (q11EdgeS003G030082P07LogY ^ 2)))) = N3.frac (2975291135809277269937807554653020964901574009358129552896680839367472331694325255516029968328710751830131273844361388436229656210606898695305665341) (3506946277181128621450804101617828510381428276182364472546514247867705100614860839377989572541626279753946480400905976913376316801800445986258897963611890647040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G030082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G030082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G030082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G030082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((219662832749 : Int) * 1099511627776 - (878651330995 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G030082P07LogUp - q11EdgeS003G030082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (878651330995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (878651330995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (878651330995 : Int) = (1 : Int) * 1099511627776 * (878651330995 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G030082P07LogUp - q11EdgeS003G030082P07LogDown) / q11EdgeS003G030082P07LogDown) = N3.frac (1) (878651330995) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (698784799046143183600529618279739490794732957528078676324255382274475615199139380368754946389065108887524869610154371214835099091889373835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3506946277181128621450804101617828510381428276182364472546514247867705100614860839377989572541626279753946480400905976913376316801800445986258897963611890647040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (270034863342946903851711915824572795299369977266042064386081597085813292747344284632105197085705223541053878990869760222329976393738634340941935143198115579822080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-156690773958004045803468932045997533561850280924802093710237598045702991707056019271830520163350696412268627174502555934061738228289427704 : Int) * 3506946277181128621450804101617828510381428276182364472546514247867705100614860839377989572541626279753946480400905976913376316801800445986258897963611890647040 - (2975291135809277269937807554653020964901574009358129552896680839367472331694325255516029968328710751830131273844361388436229656210606898695305665341 : Int) * 698784799046143183600529618279739490794732957528078676324255382274475615199139380368754946389065108887524869610154371214835099091889373835) * (270034863342946903851711915824572795299369977266042064386081597085813292747344284632105197085705223541053878990869760222329976393738634340941935143198115579822080 : Int) = (-60550790158525313911972090784069849979624889005516425193116160528333198554851408688784165893011770261813072289772643460336950028428460434564659730613476431868249 : Int) * 698784799046143183600529618279739490794732957528078676324255382274475615199139380368754946389065108887524869610154371214835099091889373835 * 3506946277181128621450804101617828510381428276182364472546514247867705100614860839377989572541626279753946480400905976913376316801800445986258897963611890647040 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082P07LogY) * q11EdgeS003G030082P07LogP6) / ((1 : Rat) - (q11EdgeS003G030082P07LogY ^ 2))))) = N3.frac (-60550790158525313911972090784069849979624889005516425193116160528333198554851408688784165893011770261813072289772643460336950028428460434564659730613476431868249) (270034863342946903851711915824572795299369977266042064386081597085813292747344284632105197085705223541053878990869760222329976393738634340941935143198115579822080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G030082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (270034863342946903851711915824572795299369977266042064386081597085813292747344284632105197085705223541053878990869760222329976393738634340941935143198115579822080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (25752531370444002518817130644280700235306737639049726904495391567784623408064297164164085110254785875420940302931762716515538825391639169782823099441348608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-60550790158525313911972090784069849979624889005516425193116160528333198554851408688784165893011770261813072289772643460336950028428460434564659730613476431868249 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 270034863342946903851711915824572795299369977266042064386081597085813292747344284632105197085705223541053878990869760222329976393738634340941935143198115579822080) * (25752531370444002518817130644280700235306737639049726904495391567784623408064297164164085110254785875420940302931762716515538825391639169782823099441348608000000000000000000000 : Int) = (12075721170475812958766639414213098104323095232853991180693522378081932005682943763883608474124878534430219290176252675901211714172287078893345507154745798930006569386406225911 : Int) * 270034863342946903851711915824572795299369977266042064386081597085813292747344284632105197085705223541053878990869760222329976393738634340941935143198115579822080 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082P07LogY) * q11EdgeS003G030082P07LogP6) / ((1 : Rat) - (q11EdgeS003G030082P07LogY ^ 2))))) + ((q11EdgeS003G030082P07LogK : Rat) * L2.lo)) = N3.frac (12075721170475812958766639414213098104323095232853991180693522378081932005682943763883608474124878534430219290176252675901211714172287078893345507154745798930006569386406225911) (25752531370444002518817130644280700235306737639049726904495391567784623408064297164164085110254785875420940302931762716515538825391639169782823099441348608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (698784799046143183600529618279739490794732957528078676324255382274475615199139380368754946389065108887524869610154371214835099091889373835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3506946277181128621450804101617828510381428276182364472546514247867705100614860839377989572541626279753946480400905976913376316801800445986258897963611890647040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (54006972668589380770342383164914559059873995453208412877216319417162658549468856926421039417141044708210775798173952044465995278747726868188387028639623115964416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-156690773958004045803468932045997533561850280924802093710237598045702991707056019271830520163350696412268627174502555934061738228289427704 : Int) * 3506946277181128621450804101617828510381428276182364472546514247867705100614860839377989572541626279753946480400905976913376316801800445986258897963611890647040 + (2975291135809277269937807554653020964901574009358129552896680839367472331694325255516029968328710751830131273844361388436229656210606898695305665341 : Int) * 698784799046143183600529618279739490794732957528078676324255382274475615199139380368754946389065108887524869610154371214835099091889373835) * (54006972668589380770342383164914559059873995453208412877216319417162658549468856926421039417141044708210775798173952044465995278747726868188387028639623115964416 : Int) = (-12110158031613423815411492416899885523241664755384316559135001715437421941117763589940647960732460329338090166798160648832983674921856213501645253642879871881147 : Int) * 698784799046143183600529618279739490794732957528078676324255382274475615199139380368754946389065108887524869610154371214835099091889373835 * 3506946277181128621450804101617828510381428276182364472546514247867705100614860839377989572541626279753946480400905976913376316801800445986258897963611890647040 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082P07LogY) * q11EdgeS003G030082P07LogP6) / ((1 : Rat) - (q11EdgeS003G030082P07LogY ^ 2))))) = N3.frac (-12110158031613423815411492416899885523241664755384316559135001715437421941117763589940647960732460329338090166798160648832983674921856213501645253642879871881147) (54006972668589380770342383164914559059873995453208412877216319417162658549468856926421039417141044708210775798173952044465995278747726868188387028639623115964416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (54006972668589380770342383164914559059873995453208412877216319417162658549468856926421039417141044708210775798173952044465995278747726868188387028639623115964416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (878651330995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (270034863342946903851711915824572795299369977266042064386081597085813292747344284632105197085705223541053878990869760222329976393738634340941935143198115579822080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-12110158031613423815411492416899885523241664755384316559135001715437421941117763589940647960732460329338090166798160648832983674921856213501645253642879871881147 : Int) * 878651330995 + (1 : Int) * 54006972668589380770342383164914559059873995453208412877216319417162658549468856926421039417141044708210775798173952044465995278747726868188387028639623115964416) * (270034863342946903851711915824572795299369977266042064386081597085813292747344284632105197085705223541053878990869760222329976393738634340941935143198115579822080 : Int) = (-60550790157759790272311722106925273556556141259943604314867435593734678718486522821349469905060880138596573797478895582611021179716055028147449650284544065949351 : Int) * 54006972668589380770342383164914559059873995453208412877216319417162658549468856926421039417141044708210775798173952044465995278747726868188387028639623115964416 * 878651330995 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082P07LogY) * q11EdgeS003G030082P07LogP6) / ((1 : Rat) - (q11EdgeS003G030082P07LogY ^ 2))))) + ((q11EdgeS003G030082P07LogUp - q11EdgeS003G030082P07LogDown) / q11EdgeS003G030082P07LogDown)) = N3.frac (-60550790157759790272311722106925273556556141259943604314867435593734678718486522821349469905060880138596573797478895582611021179716055028147449650284544065949351) (270034863342946903851711915824572795299369977266042064386081597085813292747344284632105197085705223541053878990869760222329976393738634340941935143198115579822080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G030082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (270034863342946903851711915824572795299369977266042064386081597085813292747344284632105197085705223541053878990869760222329976393738634340941935143198115579822080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (25752531370444002518817130644280700235306737639049726904495391567784623408064297164164085110254785875420940302931762716515538825391639169782823099441348608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-60550790157759790272311722106925273556556141259943604314867435593734678718486522821349469905060880138596573797478895582611021179716055028147449650284544065949351 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 270034863342946903851711915824572795299369977266042064386081597085813292747344284632105197085705223541053878990869760222329976393738634340941935143198115579822080) * (25752531370444002518817130644280700235306737639049726904495391567784623408064297164164085110254785875420940302931762716515538825391639169782823099441348608000000000000000000000 : Int) = (12075721170548818982166984600493112459688892243409009956018162166887374997011275469408101622995178294089853278497504840862738845033881771756765999014436560520948946013679605769 : Int) * 270034863342946903851711915824572795299369977266042064386081597085813292747344284632105197085705223541053878990869760222329976393738634340941935143198115579822080 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082P07LogY) * q11EdgeS003G030082P07LogP6) / ((1 : Rat) - (q11EdgeS003G030082P07LogY ^ 2))))) + ((q11EdgeS003G030082P07LogUp - q11EdgeS003G030082P07LogDown) / q11EdgeS003G030082P07LogDown)) + ((q11EdgeS003G030082P07LogK : Rat) * L2.hi)) = N3.frac (12075721170548818982166984600493112459688892243409009956018162166887374997011275469408101622995178294089853278497504840862738845033881771756765999014436560520948946013679605769) (25752531370444002518817130644280700235306737639049726904495391567784623408064297164164085110254785875420940302931762716515538825391639169782823099441348608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (25752531370444002518817130644280700235306737639049726904495391567784623408064297164164085110254785875420940302931762716515538825391639169782823099441348608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (515576338874 : Int) * 25752531370444002518817130644280700235306737639049726904495391567784623408064297164164085110254785875420940302931762716515538825391639169782823099441348608000000000000000000000 ≤ (12075721170475812958766639414213098104323095232853991180693522378081932005682943763883608474124878534430219290176252675901211714172287078893345507154745798930006569386406225911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7612428247851960954686352327748197779844903373411897580500424580775121295434999044813639503316207406256155591642817693546942256513627964123057699252934804420998978184398503936 rfl
  have hInt115 : (12075721170475812958766639414213098104323095232853991180693522378081932005682943763883608474124878534430219290176252675901211714172287078893345507154745798930006569386406225911 : Int) * 1099511627776 < ((515576338874 : Int)+1) * 25752531370444002518817130644280700235306737639049726904495391567784623408064297164164085110254785875420940302931762716515538825391639169782823099441348608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18140103122592041564130778316532502455461834265637829323994966987009502112629298119350445606938578469164784711288945022968596568878011205659765400188413803579001021815601496063 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082P07LogY) * q11EdgeS003G030082P07LogP6) / ((1 : Rat) - (q11EdgeS003G030082P07LogY ^ 2))))) + ((q11EdgeS003G030082P07LogK : Rat) * L2.lo))) = N3.frac (515576338874) 1099511627776 := root129_rdn_cert (515576338874 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (25752531370444002518817130644280700235306737639049726904495391567784623408064297164164085110254785875420940302931762716515538825391639169782823099441348608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((515576338878 : Int)-1) * 25752531370444002518817130644280700235306737639049726904495391567784623408064297164164085110254785875420940302931762716515538825391639169782823099441348608000000000000000000000 < (12075721170548818982166984600493112459688892243409009956018162166887374997011275469408101622995178294089853278497504840862738845033881771756765999014436560520948946013679605769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10625805762886235685259486399800888064868037319699433897343735841605897078947861504064568416977595999468276194260297612419271893760945906577735077775080963692409702407150239743 rfl
  have hInt119 : (12075721170548818982166984600493112459688892243409009956018162166887374997011275469408101622995178294089853278497504840862738845033881771756765999014436560520948946013679605769 : Int) * 1099511627776 ≤ (515576338878 : Int) * 25752531370444002518817130644280700235306737639049726904495391567784623408064297164164085110254785875420940302931762716515538825391639169782823099441348608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15126725607557766833557644244479812170438700319350293007151655726178726329116435660099516693277189875952664108671465104096266931630693263205088021666267644307590297592849760256 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082P07LogY) * q11EdgeS003G030082P07LogP6) / ((1 : Rat) - (q11EdgeS003G030082P07LogY ^ 2))))) + ((q11EdgeS003G030082P07LogUp - q11EdgeS003G030082P07LogDown) / q11EdgeS003G030082P07LogDown)) + ((q11EdgeS003G030082P07LogK : Rat) * L2.hi))) = N3.frac (515576338878) 1099511627776 := root129_rup_cert (515576338878 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G030082P07LogPositive.lo = N3.frac (257788169437) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G030082P07LogPositive.hi = N3.frac (257788169439) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (515576338874 : Int) * 549755813888 = (257788169437 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G030082P07LogY) * q11EdgeS003G030082P07LogP6) / ((1 : Rat) - (q11EdgeS003G030082P07LogY ^ 2))))) + ((q11EdgeS003G030082P07LogK : Rat) * L2.lo))) = q11EdgeS003G030082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (515576338878 : Int) * 549755813888 = (257788169439 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G030082P07LogY * q11EdgeS003G030082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G030082P07LogY) * q11EdgeS003G030082P07LogP6) / ((1 : Rat) - (q11EdgeS003G030082P07LogY ^ 2))))) + ((q11EdgeS003G030082P07LogUp - q11EdgeS003G030082P07LogDown) / q11EdgeS003G030082P07LogDown)) + ((q11EdgeS003G030082P07LogK : Rat) * L2.hi))) = q11EdgeS003G030082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G030082P07LogValue : QI := ⟨((257788169437 : Rat) / 549755813888), ((257788169439 : Rat) / 549755813888)⟩
theorem q11EdgeS003G030082P07LogValue_exact : logI q11EdgeS003G030082P07LogArgument = q11EdgeS003G030082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G030082P07LogArgument q11EdgeS003G030082P07LogK q11EdgeS003G030082P07LogPositive q11EdgeS003G030082P07LogValue q11EdgeS003G030082P07LogK_exact q11EdgeS003G030082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P07LogArgument = N3.frac (2495555141447144702112607467560074) (1561422488638549732986172406640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1561422488638549732986172406640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1561422488638549732986172406640624 rfl
  have hInt7 : (0 : Int) * 1561422488638549732986172406640625 < (2495555141447144702112607467560074 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2495555141447144702112607467560073 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G030082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082P07LogPositive.lo = N3.frac (257788169437) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G030082P07LogPositive.hi = N3.frac (257788169439) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G030082P07LogValue.lo = N3.frac (257788169437) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G030082P07LogValue.hi = N3.frac (257788169439) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (257788169437 : Int) * 549755813888 = (257788169437 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G030082P07LogPositive.lo = q11EdgeS003G030082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (257788169439 : Int) * 549755813888 = (257788169439 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G030082P07LogPositive.hi = q11EdgeS003G030082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G030082P07AtanMagnitude : Rat := ((47137227802790857 : Rat) / 16541973779296875)
def q11EdgeS003G030082P07AtanReduced : Rat := ((16541973779296875 : Rat) / 47137227802790857)
def q11EdgeS003G030082P07AtanRatio : Rat := ((19030667314396643 : Rat) / 205090884990460303)
def q11EdgeS003G030082P07AtanDown : Rat := ((102025207007 : Rat) / 1099511627776)
def q11EdgeS003G030082P07AtanUp : Rat := ((3188287719 : Rat) / 34359738368)
def q11EdgeS003G030082P07AtanIndex : Nat := 1
theorem q11EdgeS003G030082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G030082P07AtanArgument = q11EdgeS003G030082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G030082P07AtanArgument = N3.frac (47137227802790857) (16541973779296875) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (16541973779296875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16541973779296874 rfl
  have hInt5 : (0 : Int) * 16541973779296875 ≤ (47137227802790857 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47137227802790857 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G030082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G030082P07AtanMagnitude = N3.frac (47137227802790857) (16541973779296875) := rfl
  have hInt8 : (16541973779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16541973779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (47137227802790857 : Int) * 16541973779296875 = (47137227802790857 : Int) * 16541973779296875 := rfl
  have hBridge11 : q11EdgeS003G030082P07AtanArgument = q11EdgeS003G030082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G030082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G030082P07AtanMagnitude = q11EdgeS003G030082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G030082P07AtanMagnitude = N3.frac (47137227802790857) (16541973779296875) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (16541973779296875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16541973779296874 rfl
  have hInt5 : (1 : Int) * 16541973779296875 < (47137227802790857 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30595254023493981 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G030082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (16541973779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47137227802790857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (47137227802790857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 16541973779296875 * (47137227802790857 : Int) = (16541973779296875 : Int) * 1 * (47137227802790857 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G030082P07AtanMagnitude) = N3.frac (16541973779296875) (47137227802790857) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G030082P07AtanReduced = N3.frac (16541973779296875) (47137227802790857) := rfl
  have hInt14 : (47137227802790857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (47137227802790857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (16541973779296875 : Int) * 47137227802790857 = (16541973779296875 : Int) * 47137227802790857 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G030082P07AtanMagnitude) = q11EdgeS003G030082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G030082P07AtanIndex_exact : atIdx q11EdgeS003G030082P07AtanReduced = q11EdgeS003G030082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G030082P07AtanReduced = N3.frac (16541973779296875) (47137227802790857) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (47137227802790857 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47137227802790856 rfl
  have hInt12 : (1 : Int) * 47137227802790857 ≤ (16541973779296875 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85198562431584143 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G030082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (47137227802790857 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47137227802790856 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (16541973779296875 : Int) * 8 < (3 : Int) * 47137227802790857 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9075893173997570 rfl
  have hBridge25 : q11EdgeS003G030082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G030082P07AtanIndex]
theorem q11EdgeS003G030082P07AtanRatio_exact : (q11EdgeS003G030082P07AtanReduced - (q11EdgeS003G030082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G030082P07AtanReduced * ((q11EdgeS003G030082P07AtanIndex : Rat) / 4)) = q11EdgeS003G030082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G030082P07AtanReduced = N3.frac (16541973779296875) (47137227802790857) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G030082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G030082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G030082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G030082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (47137227802790857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (188548911211163428 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((16541973779296875 : Int) * 4 - (1 : Int) * 47137227802790857) * (188548911211163428 : Int) = (19030667314396643 : Int) * 47137227802790857 * 4 := rfl
  have hBridge16 : (q11EdgeS003G030082P07AtanReduced - ((q11EdgeS003G030082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (19030667314396643) (188548911211163428) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (47137227802790857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (188548911211163428 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16541973779296875 : Int) * (1 : Int) * (188548911211163428 : Int) = (16541973779296875 : Int) * 47137227802790857 * 4 := rfl
  have hBridge22 : (q11EdgeS003G030082P07AtanReduced * ((q11EdgeS003G030082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (16541973779296875) (188548911211163428) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (188548911211163428 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (188548911211163428 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 188548911211163428 + (16541973779296875 : Int) * 1) * (188548911211163428 : Int) = (205090884990460303 : Int) * 1 * 188548911211163428 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G030082P07AtanReduced * ((q11EdgeS003G030082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (205090884990460303) (188548911211163428) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (188548911211163428 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (188548911211163428 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (205090884990460303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (205090884990460303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (19030667314396643 : Int) * 188548911211163428 * (205090884990460303 : Int) = (19030667314396643 : Int) * 188548911211163428 * (205090884990460303 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G030082P07AtanReduced - ((q11EdgeS003G030082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082P07AtanReduced * ((q11EdgeS003G030082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (19030667314396643) (205090884990460303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G030082P07AtanRatio = N3.frac (19030667314396643) (205090884990460303) := rfl
  have hInt35 : (205090884990460303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (205090884990460303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (19030667314396643 : Int) * 205090884990460303 = (19030667314396643 : Int) * 205090884990460303 := rfl
  have hBridge38 : ((q11EdgeS003G030082P07AtanReduced - ((q11EdgeS003G030082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082P07AtanReduced * ((q11EdgeS003G030082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G030082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G030082P07AtanDown_exact : rdn q11EdgeS003G030082P07AtanRatio = q11EdgeS003G030082P07AtanDown := by
  have hBridge1 : q11EdgeS003G030082P07AtanRatio = N3.frac (19030667314396643) (205090884990460303) := rfl
  have hInt2 : 0 < (205090884990460303 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (102025207007 : Int) * 205090884990460303 ≤ (19030667314396643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115229670449012847 rfl
  have hInt4 : (19030667314396643 : Int) * 1099511627776 < ((102025207007 : Int)+1) * 205090884990460303 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89861214541447455 rfl
  have hBridge5 : (rdn q11EdgeS003G030082P07AtanRatio) = N3.frac (102025207007) 1099511627776 := root129_rdn_cert (102025207007 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082P07AtanDown = N3.frac (102025207007) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102025207007 : Int) * 1099511627776 = (102025207007 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G030082P07AtanRatio) = q11EdgeS003G030082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G030082P07AtanUp_exact : rup q11EdgeS003G030082P07AtanRatio = q11EdgeS003G030082P07AtanUp := by
  have hBridge1 : q11EdgeS003G030082P07AtanRatio = N3.frac (19030667314396643) (205090884990460303) := rfl
  have hInt2 : 0 < (205090884990460303 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((102025207008 : Int)-1) * 205090884990460303 < (19030667314396643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115229670449012846 rfl
  have hInt4 : (19030667314396643 : Int) * 1099511627776 ≤ (102025207008 : Int) * 205090884990460303 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89861214541447456 rfl
  have hBridge5 : (rup q11EdgeS003G030082P07AtanRatio) = N3.frac (102025207008) 1099511627776 := root129_rup_cert (102025207008 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082P07AtanUp = N3.frac (3188287719) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102025207008 : Int) * 34359738368 = (3188287719 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G030082P07AtanRatio) = q11EdgeS003G030082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G030082P07AtanH0 : Rat := ((8921947651518716175289865459717262654685198134540669368992836071962215786074597685569837839200894407170423612147621255286533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G030082P07AtanH1 : Rat := ((2454397675601595224500262704520188422959215600195923980662688207094503865506399918694927701877494843 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G030082P07AtanH2 : Rat := ((1216944666007666334633301286242997962011879650513534757693088034801538734213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G030082P07AtanH3 : Rat := ((143726529280996585132393931123578493822801928059839 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G030082P07AtanH4 : Rat := ((13204501729977530104685495 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G030082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082P07AtanP1 : Rat := ((10409142864821201898049 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G030082P07AtanP2 : Rat := ((108350255180258138250634380302031280190006401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G030082P07AtanP3 : Rat := ((1127833285611140468657637780959151066476952678265675053862659411649 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G030082P07AtanP4 : Rat := ((11739777797627055523055974440568949940000948958961435497962643234546913040548992420972801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G030082P07AtanP5 : Rat := ((122201024296756028941234730824383352059398558647585299118774435802182486245966040778591697744319443816203965249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G030082P07AtanP6 : Rat := ((1272007920132420350098658990109616743124111426079573096504268296982880916104426919758663923901904871088716871609775045300598836899201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G030082P07AtanH6_exact : hsum (-q11EdgeS003G030082P07AtanDown ^ 2) 6 0 = q11EdgeS003G030082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G030082P07AtanDown = N3.frac (102025207007) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102025207007 : Int) * (102025207007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10409142864821201898049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanDown) = N3.frac (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P07AtanDown ^ 2) = (q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanDown) := pow_two q11EdgeS003G030082P07AtanDown
  have hBridge8 : (q11EdgeS003G030082P07AtanDown ^ 2) = N3.frac (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P07AtanDown ^ 2)) = N3.frac (-10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G030082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G030082P07AtanH5_exact : hsum (-q11EdgeS003G030082P07AtanDown ^ 2) 5 1 = q11EdgeS003G030082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G030082P07AtanDown = N3.frac (102025207007) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102025207007 : Int) * (102025207007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10409142864821201898049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanDown) = N3.frac (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P07AtanDown ^ 2) = (q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanDown) := pow_two q11EdgeS003G030082P07AtanDown
  have hBridge8 : (q11EdgeS003G030082P07AtanDown ^ 2) = N3.frac (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P07AtanDown ^ 2)) = N3.frac (-10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10409142864821201898049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P07AtanDown ^ 2)) * q11EdgeS003G030082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082P07AtanDown ^ 2)) * q11EdgeS003G030082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082P07AtanDown ^ 2)) * q11EdgeS003G030082P07AtanH6)) = q11EdgeS003G030082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P07AtanDown ^ 2) 5 0 q11EdgeS003G030082P07AtanH6 q11EdgeS003G030082P07AtanH5 q11EdgeS003G030082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4ab27572595d9348 : q11EdgeS003G030082P07AtanH4 = N3.frac (13204501729977530104685495) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G030082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P07AtanH4_exact : hsum (-q11EdgeS003G030082P07AtanDown ^ 2) 4 2 = q11EdgeS003G030082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G030082P07AtanDown = N3.frac (102025207007) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102025207007 : Int) * (102025207007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10409142864821201898049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanDown) = N3.frac (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P07AtanDown ^ 2) = (q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanDown) := pow_two q11EdgeS003G030082P07AtanDown
  have hBridge8 : (q11EdgeS003G030082P07AtanDown ^ 2) = N3.frac (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P07AtanDown ^ 2)) = N3.frac (-10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P07AtanH4 = N3.frac (13204501729977530104685495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4ab27572595d9348
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10409142864821201898049 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10409142864821201898049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P07AtanDown ^ 2)) * q11EdgeS003G030082P07AtanH5) = N3.frac (-10409142864821201898049) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10409142864821201898049 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13204501729977530104685495 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082P07AtanDown ^ 2)) * q11EdgeS003G030082P07AtanH5)) = N3.frac (13204501729977530104685495) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13204501729977530104685495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13204501729977530104685495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082P07AtanDown ^ 2)) * q11EdgeS003G030082P07AtanH5)) = q11EdgeS003G030082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P07AtanDown ^ 2) 4 1 q11EdgeS003G030082P07AtanH5 q11EdgeS003G030082P07AtanH4 q11EdgeS003G030082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_78ef1256c5d68f1a : q11EdgeS003G030082P07AtanH3 = N3.frac (143726529280996585132393931123578493822801928059839) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G030082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P07AtanH3_exact : hsum (-q11EdgeS003G030082P07AtanDown ^ 2) 3 3 = q11EdgeS003G030082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G030082P07AtanDown = N3.frac (102025207007) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102025207007 : Int) * (102025207007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10409142864821201898049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanDown) = N3.frac (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P07AtanDown ^ 2) = (q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanDown) := pow_two q11EdgeS003G030082P07AtanDown
  have hBridge8 : (q11EdgeS003G030082P07AtanDown ^ 2) = N3.frac (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P07AtanDown ^ 2)) = N3.frac (-10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P07AtanH3 = N3.frac (143726529280996585132393931123578493822801928059839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_78ef1256c5d68f1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P07AtanH4 = N3.frac (13204501729977530104685495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4ab27572595d9348
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10409142864821201898049 : Int) * (13204501729977530104685495 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-137447544966114824252981045047646446162199099255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P07AtanDown ^ 2)) * q11EdgeS003G030082P07AtanH4) = N3.frac (-137447544966114824252981045047646446162199099255) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-137447544966114824252981045047646446162199099255 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143726529280996585132393931123578493822801928059839 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082P07AtanDown ^ 2)) * q11EdgeS003G030082P07AtanH4)) = N3.frac (143726529280996585132393931123578493822801928059839) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143726529280996585132393931123578493822801928059839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143726529280996585132393931123578493822801928059839 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082P07AtanDown ^ 2)) * q11EdgeS003G030082P07AtanH4)) = q11EdgeS003G030082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P07AtanDown ^ 2) 3 2 q11EdgeS003G030082P07AtanH4 q11EdgeS003G030082P07AtanH3 q11EdgeS003G030082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2c5a10d06b237f5f : q11EdgeS003G030082P07AtanH2 = N3.frac (1216944666007666334633301286242997962011879650513534757693088034801538734213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G030082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P07AtanH2_exact : hsum (-q11EdgeS003G030082P07AtanDown ^ 2) 2 4 = q11EdgeS003G030082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G030082P07AtanDown = N3.frac (102025207007) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102025207007 : Int) * (102025207007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10409142864821201898049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanDown) = N3.frac (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P07AtanDown ^ 2) = (q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanDown) := pow_two q11EdgeS003G030082P07AtanDown
  have hBridge8 : (q11EdgeS003G030082P07AtanDown ^ 2) = N3.frac (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P07AtanDown ^ 2)) = N3.frac (-10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P07AtanH2 = N3.frac (1216944666007666334633301286242997962011879650513534757693088034801538734213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2c5a10d06b237f5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P07AtanH3 = N3.frac (143726529280996585132393931123578493822801928059839) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_78ef1256c5d68f1a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10409142864821201898049 : Int) * (143726529280996585132393931123578493822801928059839 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1496069976750801153584776354368913891313338004253836057037012538849354111 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P07AtanDown ^ 2)) * q11EdgeS003G030082P07AtanH3) = N3.frac (-1496069976750801153584776354368913891313338004253836057037012538849354111) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1496069976750801153584776354368913891313338004253836057037012538849354111 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216944666007666334633301286242997962011879650513534757693088034801538734213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082P07AtanDown ^ 2)) * q11EdgeS003G030082P07AtanH3)) = N3.frac (1216944666007666334633301286242997962011879650513534757693088034801538734213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216944666007666334633301286242997962011879650513534757693088034801538734213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216944666007666334633301286242997962011879650513534757693088034801538734213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082P07AtanDown ^ 2)) * q11EdgeS003G030082P07AtanH3)) = q11EdgeS003G030082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P07AtanDown ^ 2) 2 3 q11EdgeS003G030082P07AtanH3 q11EdgeS003G030082P07AtanH2 q11EdgeS003G030082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8d44e0d4e1165989 : q11EdgeS003G030082P07AtanH1 = N3.frac (2454397675601595224500262704520188422959215600195923980662688207094503865506399918694927701877494843) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G030082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P07AtanH1_exact : hsum (-q11EdgeS003G030082P07AtanDown ^ 2) 1 5 = q11EdgeS003G030082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G030082P07AtanDown = N3.frac (102025207007) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102025207007 : Int) * (102025207007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10409142864821201898049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanDown) = N3.frac (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P07AtanDown ^ 2) = (q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanDown) := pow_two q11EdgeS003G030082P07AtanDown
  have hBridge8 : (q11EdgeS003G030082P07AtanDown ^ 2) = N3.frac (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P07AtanDown ^ 2)) = N3.frac (-10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P07AtanH1 = N3.frac (2454397675601595224500262704520188422959215600195923980662688207094503865506399918694927701877494843) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8d44e0d4e1165989
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P07AtanH2 = N3.frac (1216944666007666334633301286242997962011879650513534757693088034801538734213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2c5a10d06b237f5f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10409142864821201898049 : Int) * (1216944666007666334633301286242997962011879650513534757693088034801538734213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-12667350887055920665987366105644269406908123126009968626144849940159917770239916581593508534250437 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P07AtanDown ^ 2)) * q11EdgeS003G030082P07AtanH2) = N3.frac (-12667350887055920665987366105644269406908123126009968626144849940159917770239916581593508534250437) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-12667350887055920665987366105644269406908123126009968626144849940159917770239916581593508534250437 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2454397675601595224500262704520188422959215600195923980662688207094503865506399918694927701877494843 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082P07AtanDown ^ 2)) * q11EdgeS003G030082P07AtanH2)) = N3.frac (2454397675601595224500262704520188422959215600195923980662688207094503865506399918694927701877494843) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2454397675601595224500262704520188422959215600195923980662688207094503865506399918694927701877494843 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2454397675601595224500262704520188422959215600195923980662688207094503865506399918694927701877494843 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082P07AtanDown ^ 2)) * q11EdgeS003G030082P07AtanH2)) = q11EdgeS003G030082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P07AtanDown ^ 2) 1 4 q11EdgeS003G030082P07AtanH2 q11EdgeS003G030082P07AtanH1 q11EdgeS003G030082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b23be3954bf0e49b : q11EdgeS003G030082P07AtanH0 = N3.frac (8921947651518716175289865459717262654685198134540669368992836071962215786074597685569837839200894407170423612147621255286533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G030082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P07AtanH0_exact : hsum (-q11EdgeS003G030082P07AtanDown ^ 2) 0 6 = q11EdgeS003G030082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G030082P07AtanDown = N3.frac (102025207007) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102025207007 : Int) * (102025207007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10409142864821201898049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanDown) = N3.frac (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P07AtanDown ^ 2) = (q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanDown) := pow_two q11EdgeS003G030082P07AtanDown
  have hBridge8 : (q11EdgeS003G030082P07AtanDown ^ 2) = N3.frac (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P07AtanDown ^ 2)) = N3.frac (-10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P07AtanH0 = N3.frac (8921947651518716175289865459717262654685198134540669368992836071962215786074597685569837839200894407170423612147621255286533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b23be3954bf0e49b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P07AtanH1 = N3.frac (2454397675601595224500262704520188422959215600195923980662688207094503865506399918694927701877494843) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8d44e0d4e1165989
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10409142864821201898049 : Int) * (2454397675601595224500262704520188422959215600195923980662688207094503865506399918694927701877494843 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-25548176052422087867894471273173489867232437612590102965398598451128224213757053821883309914783178754980878737948809261307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P07AtanDown ^ 2)) * q11EdgeS003G030082P07AtanH1) = N3.frac (-25548176052422087867894471273173489867232437612590102965398598451128224213757053821883309914783178754980878737948809261307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-25548176052422087867894471273173489867232437612590102965398598451128224213757053821883309914783178754980878737948809261307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8921947651518716175289865459717262654685198134540669368992836071962215786074597685569837839200894407170423612147621255286533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082P07AtanDown ^ 2)) * q11EdgeS003G030082P07AtanH1)) = N3.frac (8921947651518716175289865459717262654685198134540669368992836071962215786074597685569837839200894407170423612147621255286533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8921947651518716175289865459717262654685198134540669368992836071962215786074597685569837839200894407170423612147621255286533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8921947651518716175289865459717262654685198134540669368992836071962215786074597685569837839200894407170423612147621255286533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082P07AtanDown ^ 2)) * q11EdgeS003G030082P07AtanH1)) = q11EdgeS003G030082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P07AtanDown ^ 2) 0 5 q11EdgeS003G030082P07AtanH1 q11EdgeS003G030082P07AtanH0 q11EdgeS003G030082P07AtanH1_exact hBridge33
theorem q11EdgeS003G030082P07AtanP0_exact : (q11EdgeS003G030082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G030082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G030082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c174d1357b9a3046 : q11EdgeS003G030082P07AtanP1 = N3.frac (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G030082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P07AtanP1_exact : (q11EdgeS003G030082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G030082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G030082P07AtanP1 = N3.frac (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c174d1357b9a3046
  have hBridge2 : q11EdgeS003G030082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082P07AtanDown = N3.frac (102025207007) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102025207007 : Int) * (102025207007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10409142864821201898049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanDown) = N3.frac (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P07AtanDown ^ 2) = (q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanDown) := pow_two q11EdgeS003G030082P07AtanDown
  have hBridge10 : (q11EdgeS003G030082P07AtanDown ^ 2) = N3.frac (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10409142864821201898049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10409142864821201898049 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P07AtanP0 * (q11EdgeS003G030082P07AtanDown ^ 2)) = N3.frac (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10409142864821201898049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10409142864821201898049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P07AtanP0 * (q11EdgeS003G030082P07AtanDown ^ 2)) = q11EdgeS003G030082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P07AtanDown ^ 2) 0 q11EdgeS003G030082P07AtanP0 q11EdgeS003G030082P07AtanP1 q11EdgeS003G030082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a7a2ce937420000a : q11EdgeS003G030082P07AtanP2 = N3.frac (108350255180258138250634380302031280190006401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G030082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P07AtanP2_exact : (q11EdgeS003G030082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G030082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G030082P07AtanP2 = N3.frac (108350255180258138250634380302031280190006401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a7a2ce937420000a
  have hBridge2 : q11EdgeS003G030082P07AtanP1 = N3.frac (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c174d1357b9a3046
  have hBridge3 : q11EdgeS003G030082P07AtanDown = N3.frac (102025207007) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102025207007 : Int) * (102025207007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10409142864821201898049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanDown) = N3.frac (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P07AtanDown ^ 2) = (q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanDown) := pow_two q11EdgeS003G030082P07AtanDown
  have hBridge10 : (q11EdgeS003G030082P07AtanDown ^ 2) = N3.frac (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10409142864821201898049 : Int) * (10409142864821201898049 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (108350255180258138250634380302031280190006401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P07AtanP1 * (q11EdgeS003G030082P07AtanDown ^ 2)) = N3.frac (108350255180258138250634380302031280190006401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108350255180258138250634380302031280190006401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (108350255180258138250634380302031280190006401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P07AtanP1 * (q11EdgeS003G030082P07AtanDown ^ 2)) = q11EdgeS003G030082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P07AtanDown ^ 2) 1 q11EdgeS003G030082P07AtanP1 q11EdgeS003G030082P07AtanP2 q11EdgeS003G030082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b9ccbcb3036b5bd1 : q11EdgeS003G030082P07AtanP3 = N3.frac (1127833285611140468657637780959151066476952678265675053862659411649) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G030082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P07AtanP3_exact : (q11EdgeS003G030082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G030082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G030082P07AtanP3 = N3.frac (1127833285611140468657637780959151066476952678265675053862659411649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b9ccbcb3036b5bd1
  have hBridge2 : q11EdgeS003G030082P07AtanP2 = N3.frac (108350255180258138250634380302031280190006401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a7a2ce937420000a
  have hBridge3 : q11EdgeS003G030082P07AtanDown = N3.frac (102025207007) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102025207007 : Int) * (102025207007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10409142864821201898049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanDown) = N3.frac (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P07AtanDown ^ 2) = (q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanDown) := pow_two q11EdgeS003G030082P07AtanDown
  have hBridge10 : (q11EdgeS003G030082P07AtanDown ^ 2) = N3.frac (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (108350255180258138250634380302031280190006401 : Int) * (10409142864821201898049 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1127833285611140468657637780959151066476952678265675053862659411649 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P07AtanP2 * (q11EdgeS003G030082P07AtanDown ^ 2)) = N3.frac (1127833285611140468657637780959151066476952678265675053862659411649) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1127833285611140468657637780959151066476952678265675053862659411649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1127833285611140468657637780959151066476952678265675053862659411649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P07AtanP2 * (q11EdgeS003G030082P07AtanDown ^ 2)) = q11EdgeS003G030082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P07AtanDown ^ 2) 2 q11EdgeS003G030082P07AtanP2 q11EdgeS003G030082P07AtanP3 q11EdgeS003G030082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d8a4f79aaa0b0520 : q11EdgeS003G030082P07AtanP4 = N3.frac (11739777797627055523055974440568949940000948958961435497962643234546913040548992420972801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G030082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P07AtanP4_exact : (q11EdgeS003G030082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G030082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G030082P07AtanP4 = N3.frac (11739777797627055523055974440568949940000948958961435497962643234546913040548992420972801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d8a4f79aaa0b0520
  have hBridge2 : q11EdgeS003G030082P07AtanP3 = N3.frac (1127833285611140468657637780959151066476952678265675053862659411649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b9ccbcb3036b5bd1
  have hBridge3 : q11EdgeS003G030082P07AtanDown = N3.frac (102025207007) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102025207007 : Int) * (102025207007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10409142864821201898049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanDown) = N3.frac (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P07AtanDown ^ 2) = (q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanDown) := pow_two q11EdgeS003G030082P07AtanDown
  have hBridge10 : (q11EdgeS003G030082P07AtanDown ^ 2) = N3.frac (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1127833285611140468657637780959151066476952678265675053862659411649 : Int) * (10409142864821201898049 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11739777797627055523055974440568949940000948958961435497962643234546913040548992420972801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P07AtanP3 * (q11EdgeS003G030082P07AtanDown ^ 2)) = N3.frac (11739777797627055523055974440568949940000948958961435497962643234546913040548992420972801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11739777797627055523055974440568949940000948958961435497962643234546913040548992420972801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11739777797627055523055974440568949940000948958961435497962643234546913040548992420972801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P07AtanP3 * (q11EdgeS003G030082P07AtanDown ^ 2)) = q11EdgeS003G030082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P07AtanDown ^ 2) 3 q11EdgeS003G030082P07AtanP3 q11EdgeS003G030082P07AtanP4 q11EdgeS003G030082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d0f9b6c8998f7257 : q11EdgeS003G030082P07AtanP5 = N3.frac (122201024296756028941234730824383352059398558647585299118774435802182486245966040778591697744319443816203965249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G030082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P07AtanP5_exact : (q11EdgeS003G030082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G030082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G030082P07AtanP5 = N3.frac (122201024296756028941234730824383352059398558647585299118774435802182486245966040778591697744319443816203965249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d0f9b6c8998f7257
  have hBridge2 : q11EdgeS003G030082P07AtanP4 = N3.frac (11739777797627055523055974440568949940000948958961435497962643234546913040548992420972801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d8a4f79aaa0b0520
  have hBridge3 : q11EdgeS003G030082P07AtanDown = N3.frac (102025207007) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102025207007 : Int) * (102025207007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10409142864821201898049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanDown) = N3.frac (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P07AtanDown ^ 2) = (q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanDown) := pow_two q11EdgeS003G030082P07AtanDown
  have hBridge10 : (q11EdgeS003G030082P07AtanDown ^ 2) = N3.frac (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11739777797627055523055974440568949940000948958961435497962643234546913040548992420972801 : Int) * (10409142864821201898049 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (122201024296756028941234730824383352059398558647585299118774435802182486245966040778591697744319443816203965249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P07AtanP4 * (q11EdgeS003G030082P07AtanDown ^ 2)) = N3.frac (122201024296756028941234730824383352059398558647585299118774435802182486245966040778591697744319443816203965249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122201024296756028941234730824383352059398558647585299118774435802182486245966040778591697744319443816203965249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (122201024296756028941234730824383352059398558647585299118774435802182486245966040778591697744319443816203965249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P07AtanP4 * (q11EdgeS003G030082P07AtanDown ^ 2)) = q11EdgeS003G030082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P07AtanDown ^ 2) 4 q11EdgeS003G030082P07AtanP4 q11EdgeS003G030082P07AtanP5 q11EdgeS003G030082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_35d263366c75c0a6 : q11EdgeS003G030082P07AtanP6 = N3.frac (1272007920132420350098658990109616743124111426079573096504268296982880916104426919758663923901904871088716871609775045300598836899201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G030082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P07AtanP6_exact : (q11EdgeS003G030082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G030082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G030082P07AtanP6 = N3.frac (1272007920132420350098658990109616743124111426079573096504268296982880916104426919758663923901904871088716871609775045300598836899201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_35d263366c75c0a6
  have hBridge2 : q11EdgeS003G030082P07AtanP5 = N3.frac (122201024296756028941234730824383352059398558647585299118774435802182486245966040778591697744319443816203965249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d0f9b6c8998f7257
  have hBridge3 : q11EdgeS003G030082P07AtanDown = N3.frac (102025207007) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102025207007 : Int) * (102025207007 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10409142864821201898049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanDown) = N3.frac (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P07AtanDown ^ 2) = (q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanDown) := pow_two q11EdgeS003G030082P07AtanDown
  have hBridge10 : (q11EdgeS003G030082P07AtanDown ^ 2) = N3.frac (10409142864821201898049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (122201024296756028941234730824383352059398558647585299118774435802182486245966040778591697744319443816203965249 : Int) * (10409142864821201898049 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1272007920132420350098658990109616743124111426079573096504268296982880916104426919758663923901904871088716871609775045300598836899201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P07AtanP5 * (q11EdgeS003G030082P07AtanDown ^ 2)) = N3.frac (1272007920132420350098658990109616743124111426079573096504268296982880916104426919758663923901904871088716871609775045300598836899201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1272007920132420350098658990109616743124111426079573096504268296982880916104426919758663923901904871088716871609775045300598836899201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1272007920132420350098658990109616743124111426079573096504268296982880916104426919758663923901904871088716871609775045300598836899201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P07AtanP5 * (q11EdgeS003G030082P07AtanDown ^ 2)) = q11EdgeS003G030082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P07AtanDown ^ 2) 5 q11EdgeS003G030082P07AtanP5 q11EdgeS003G030082P07AtanP6 q11EdgeS003G030082P07AtanP5_exact hBridge19
def q11EdgeS003G030082P07AtanSeries : QI := ⟨((14305734502348018828085921041110769777676754617375696699514715173615661158093978666337065771162853253023295022844888688736947779209210580667663378824899893183273 : Rat) / (45045 * 2 ^ 520)), ((14305734502489537345253471663377214157710417307650044290193180006901833382550440644560677546339838585218442613431449817408147385667964004776345551211805790911703 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G030082P07AtanShifted : QI := ⟨((4976508603634105164318609848213794773593410355531805587240029386165070314957219121442347273868823790617086714917484999244328614148306325245646922294654644073767923517622034649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4976508603647601421859958823668795431117998216761603803883397777810609352339596324882310096580113458610919139996845612981449425496781083332706356454539395770256055718280191783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G030082P07AtanPositive : QI := ⟨((18184864374812895508113009804196603025811434597170322754004384548862007801845105327726295851119773892875757686001007481428779789962951012074397415524075548373228864013865820377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18184864374826391765728083719617944538603394523346920572553552260989551765948619961004203847260587843531948561734778271545331446654688741860761945344515003834760587977155698471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G030082P07AtanValue : QI := ⟨((339004511885 : Rat) / 274877906944), ((678009023771 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_536f46d622a1002f : q11EdgeS003G030082P07AtanSeries.lo = N3.frac (14305734502348018828085921041110769777676754617375696699514715173615661158093978666337065771162853253023295022844888688736947779209210580667663378824899893183273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9a15f6ec02be851e : q11EdgeS003G030082P07AtanSeries.hi = N3.frac (14305734502489537345253471663377214157710417307650044290193180006901833382550440644560677546339838585218442613431449817408147385667964004776345551211805790911703) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P07AtanSeries_exact : atser q11EdgeS003G030082P07AtanRatio = q11EdgeS003G030082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G030082P07AtanRatio q11EdgeS003G030082P07AtanDown q11EdgeS003G030082P07AtanUp q11EdgeS003G030082P07AtanH0 q11EdgeS003G030082P07AtanP6 q11EdgeS003G030082P07AtanSeries
    q11EdgeS003G030082P07AtanDown_exact q11EdgeS003G030082P07AtanUp_exact q11EdgeS003G030082P07AtanH0_exact q11EdgeS003G030082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P07AtanDown = N3.frac (102025207007) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G030082P07AtanUp = N3.frac (3188287719) (34359738368) := rfl
  have hBridge6 : q11EdgeS003G030082P07AtanH0 = N3.frac (8921947651518716175289865459717262654685198134540669368992836071962215786074597685569837839200894407170423612147621255286533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b23be3954bf0e49b
  have hBridge7 : q11EdgeS003G030082P07AtanP6 = N3.frac (1272007920132420350098658990109616743124111426079573096504268296982880916104426919758663923901904871088716871609775045300598836899201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_35d263366c75c0a6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (102025207007 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102025207007 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G030082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (102025207007 : Int) * (8921947651518716175289865459717262654685198134540669368992836071962215786074597685569837839200894407170423612147621255286533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (910263556051814515718827821756832942035647698095322029231838167341961814256664056814505802299892831351111014157241738413241722424336731 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanH0) = N3.frac (910263556051814515718827821756832942035647698095322029231838167341961814256664056814505802299892831351111014157241738413241722424336731) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (102025207007 : Int) * (1272007920132420350098658990109616743124111426079573096504268296982880916104426919758663923901904871088716871609775045300598836899201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (129776871366053709070755096339035213838670612138702423625035961058745779000783956517481065317834739634447988288000740321496398875704412017901407 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanP6) = N3.frac (129776871366053709070755096339035213838670612138702423625035961058745779000783956517481065317834739634447988288000740321496398875704412017901407) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (129776871366053709070755096339035213838670612138702423625035961058745779000783956517481065317834739634447988288000740321496398875704412017901407 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (129776871366053709070755096339035213838670612138702423625035961058745779000783956517481065317834739634447988288000740321496398875704412017901407 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanP6) / (13 : Rat)) = N3.frac (129776871366053709070755096339035213838670612138702423625035961058745779000783956517481065317834739634447988288000740321496398875704412017901407) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((910263556051814515718827821756832942035647698095322029231838167341961814256664056814505802299892831351111014157241738413241722424336731 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (129776871366053709070755096339035213838670612138702423625035961058745779000783956517481065317834739634447988288000740321496398875704412017901407 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14305734502348018828085921041110769777676754617375696699514715173615661158093978666337065771162853253023295022844888688736947779209210580667663378824899893183273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanH0) - ((q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanP6) / (13 : Rat))) = N3.frac (14305734502348018828085921041110769777676754617375696699514715173615661158093978666337065771162853253023295022844888688736947779209210580667663378824899893183273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((910263556051814515718827821756832942035647698095322029231838167341961814256664056814505802299892831351111014157241738413241722424336731 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (129776871366053709070755096339035213838670612138702423625035961058745779000783956517481065317834739634447988288000740321496398875704412017901407 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14305734502348918181804487793314630110494384131407598686856836381411382657304115774585541203981519396805947617590555413295783624339638550711872010400183949933783 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanH0) + ((q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanP6) / (13 : Rat))) = N3.frac (14305734502348918181804487793314630110494384131407598686856836381411382657304115774585541203981519396805947617590555413295783624339638550711872010400183949933783) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3188287719 : Int) * 1099511627776 - (102025207007 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G030082P07AtanUp - q11EdgeS003G030082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((14305734502348918181804487793314630110494384131407598686856836381411382657304115774585541203981519396805947617590555413295783624339638550711872010400183949933783 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14305734502489537345253471663377214157710417307650044290193180006901833382550440644560677546339838585218442613431449817408147385667964004776345551211805790911703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanH0) + ((q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G030082P07AtanUp - q11EdgeS003G030082P07AtanDown)) = N3.frac (14305734502489537345253471663377214157710417307650044290193180006901833382550440644560677546339838585218442613431449817408147385667964004776345551211805790911703) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G030082P07AtanSeries.lo = N3.frac (14305734502348018828085921041110769777676754617375696699514715173615661158093978666337065771162853253023295022844888688736947779209210580667663378824899893183273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_536f46d622a1002f
  have hBridge52 : q11EdgeS003G030082P07AtanSeries.hi = N3.frac (14305734502489537345253471663377214157710417307650044290193180006901833382550440644560677546339838585218442613431449817408147385667964004776345551211805790911703) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a15f6ec02be851e
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (14305734502348018828085921041110769777676754617375696699514715173615661158093978666337065771162853253023295022844888688736947779209210580667663378824899893183273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14305734502348018828085921041110769777676754617375696699514715173615661158093978666337065771162853253023295022844888688736947779209210580667663378824899893183273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanH0) - ((q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanP6) / (13 : Rat))) = q11EdgeS003G030082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (14305734502489537345253471663377214157710417307650044290193180006901833382550440644560677546339838585218442613431449817408147385667964004776345551211805790911703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14305734502489537345253471663377214157710417307650044290193180006901833382550440644560677546339838585218442613431449817408147385667964004776345551211805790911703 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanH0) + ((q11EdgeS003G030082P07AtanDown * q11EdgeS003G030082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G030082P07AtanUp - q11EdgeS003G030082P07AtanDown)) = q11EdgeS003G030082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_18f2815421a17672 : q11EdgeS003G030082P07AtanShifted.lo = N3.frac (4976508603634105164318609848213794773593410355531805587240029386165070314957219121442347273868823790617086714917484999244328614148306325245646922294654644073767923517622034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c63b035f92ade565 : q11EdgeS003G030082P07AtanShifted.hi = N3.frac (4976508603647601421859958823668795431117998216761603803883397777810609352339596324882310096580113458610919139996845612981449425496781083332706356454539395770256055718280191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P07AtanShifted_exact : atanS q11EdgeS003G030082P07AtanReduced = q11EdgeS003G030082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G030082P07AtanReduced q11EdgeS003G030082P07AtanRatio q11EdgeS003G030082P07AtanIndex q11EdgeS003G030082P07AtanSeries q11EdgeS003G030082P07AtanShifted
    q11EdgeS003G030082P07AtanIndex_exact q11EdgeS003G030082P07AtanRatio_exact q11EdgeS003G030082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G030082P07AtanSeries.lo = N3.frac (14305734502348018828085921041110769777676754617375696699514715173615661158093978666337065771162853253023295022844888688736947779209210580667663378824899893183273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_536f46d622a1002f
  have hBridge9 : q11EdgeS003G030082P07AtanSeries.hi = N3.frac (14305734502489537345253471663377214157710417307650044290193180006901833382550440644560677546339838585218442613431449817408147385667964004776345551211805790911703) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a15f6ec02be851e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14305734502348018828085921041110769777676754617375696699514715173615661158093978666337065771162853253023295022844888688736947779209210580667663378824899893183273 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4976508603634105164318609848213794773593410355531805587240029386165070314957219121442347273868823790617086714917484999244328614148306325245646922294654644073767923517622034649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G030082P07AtanSeries.lo) = N3.frac (4976508603634105164318609848213794773593410355531805587240029386165070314957219121442347273868823790617086714917484999244328614148306325245646922294654644073767923517622034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14305734502489537345253471663377214157710417307650044290193180006901833382550440644560677546339838585218442613431449817408147385667964004776345551211805790911703 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4976508603647601421859958823668795431117998216761603803883397777810609352339596324882310096580113458610919139996845612981449425496781083332706356454539395770256055718280191783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G030082P07AtanSeries.hi) = N3.frac (4976508603647601421859958823668795431117998216761603803883397777810609352339596324882310096580113458610919139996845612981449425496781083332706356454539395770256055718280191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G030082P07AtanShifted.lo = N3.frac (4976508603634105164318609848213794773593410355531805587240029386165070314957219121442347273868823790617086714917484999244328614148306325245646922294654644073767923517622034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18f2815421a17672
  have hBridge21 : q11EdgeS003G030082P07AtanShifted.hi = N3.frac (4976508603647601421859958823668795431117998216761603803883397777810609352339596324882310096580113458610919139996845612981449425496781083332706356454539395770256055718280191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c63b035f92ade565
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4976508603634105164318609848213794773593410355531805587240029386165070314957219121442347273868823790617086714917484999244328614148306325245646922294654644073767923517622034649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4976508603634105164318609848213794773593410355531805587240029386165070314957219121442347273868823790617086714917484999244328614148306325245646922294654644073767923517622034649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G030082P07AtanSeries.lo) = q11EdgeS003G030082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4976508603647601421859958823668795431117998216761603803883397777810609352339596324882310096580113458610919139996845612981449425496781083332706356454539395770256055718280191783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4976508603647601421859958823668795431117998216761603803883397777810609352339596324882310096580113458610919139996845612981449425496781083332706356454539395770256055718280191783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G030082P07AtanSeries.hi) = q11EdgeS003G030082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G030082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2f11154eefb15cbe : q11EdgeS003G030082P07AtanPositive.lo = N3.frac (18184864374812895508113009804196603025811434597170322754004384548862007801845105327726295851119773892875757686001007481428779789962951012074397415524075548373228864013865820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d874ad2782c10fe1 : q11EdgeS003G030082P07AtanPositive.hi = N3.frac (18184864374826391765728083719617944538603394523346920572553552260989551765948619961004203847260587843531948561734778271545331446654688741860761945344515003834760587977155698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G030082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P07AtanPositive_exact : atanP q11EdgeS003G030082P07AtanMagnitude = q11EdgeS003G030082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G030082P07AtanMagnitude q11EdgeS003G030082P07AtanReduced q11EdgeS003G030082P07AtanShifted q11EdgeS003G030082P07AtanPositive
    q11EdgeS003G030082P07AtanReduced_exact q11EdgeS003G030082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P07AtanMagnitude = N3.frac (47137227802790857) (16541973779296875) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16541973779296875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16541973779296874 rfl
  have hInt7 : (1 : Int) * 16541973779296875 < (47137227802790857 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30595254023493981 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G030082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G030082P07AtanShifted.lo = N3.frac (4976508603634105164318609848213794773593410355531805587240029386165070314957219121442347273868823790617086714917484999244328614148306325245646922294654644073767923517622034649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18f2815421a17672
  have hBridge24 : q11EdgeS003G030082P07AtanShifted.hi = N3.frac (4976508603647601421859958823668795431117998216761603803883397777810609352339596324882310096580113458610919139996845612981449425496781083332706356454539395770256055718280191783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c63b035f92ade565
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4976508603647601421859958823668795431117998216761603803883397777810609352339596324882310096580113458610919139996845612981449425496781083332706356454539395770256055718280191783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18184864374812895508113009804196603025811434597170322754004384548862007801845105327726295851119773892875757686001007481428779789962951012074397415524075548373228864013865820377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G030082P07AtanShifted.hi) = N3.frac (18184864374812895508113009804196603025811434597170322754004384548862007801845105327726295851119773892875757686001007481428779789962951012074397415524075548373228864013865820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4976508603634105164318609848213794773593410355531805587240029386165070314957219121442347273868823790617086714917484999244328614148306325245646922294654644073767923517622034649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18184864374826391765728083719617944538603394523346920572553552260989551765948619961004203847260587843531948561734778271545331446654688741860761945344515003834760587977155698471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G030082P07AtanShifted.lo) = N3.frac (18184864374826391765728083719617944538603394523346920572553552260989551765948619961004203847260587843531948561734778271545331446654688741860761945344515003834760587977155698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G030082P07AtanPositive.lo = N3.frac (18184864374812895508113009804196603025811434597170322754004384548862007801845105327726295851119773892875757686001007481428779789962951012074397415524075548373228864013865820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f11154eefb15cbe
  have hBridge46 : q11EdgeS003G030082P07AtanPositive.hi = N3.frac (18184864374826391765728083719617944538603394523346920572553552260989551765948619961004203847260587843531948561734778271545331446654688741860761945344515003834760587977155698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d874ad2782c10fe1
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18184864374812895508113009804196603025811434597170322754004384548862007801845105327726295851119773892875757686001007481428779789962951012074397415524075548373228864013865820377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18184864374812895508113009804196603025811434597170322754004384548862007801845105327726295851119773892875757686001007481428779789962951012074397415524075548373228864013865820377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G030082P07AtanShifted.hi) = q11EdgeS003G030082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18184864374826391765728083719617944538603394523346920572553552260989551765948619961004203847260587843531948561734778271545331446654688741860761945344515003834760587977155698471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18184864374826391765728083719617944538603394523346920572553552260989551765948619961004203847260587843531948561734778271545331446654688741860761945344515003834760587977155698471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G030082P07AtanShifted.lo) = q11EdgeS003G030082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G030082P07AtanValue_exact : atanI q11EdgeS003G030082P07AtanArgument = q11EdgeS003G030082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G030082P07AtanArgument q11EdgeS003G030082P07AtanMagnitude q11EdgeS003G030082P07AtanPositive q11EdgeS003G030082P07AtanValue
    q11EdgeS003G030082P07AtanMagnitude_exact q11EdgeS003G030082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P07AtanArgument = N3.frac (47137227802790857) (16541973779296875) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16541973779296875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16541973779296874 rfl
  have hInt7 : (0 : Int) * 16541973779296875 ≤ (47137227802790857 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47137227802790857 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G030082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082P07AtanPositive.lo = N3.frac (18184864374812895508113009804196603025811434597170322754004384548862007801845105327726295851119773892875757686001007481428779789962951012074397415524075548373228864013865820377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f11154eefb15cbe
  have hBridge10 : q11EdgeS003G030082P07AtanPositive.hi = N3.frac (18184864374826391765728083719617944538603394523346920572553552260989551765948619961004203847260587843531948561734778271545331446654688741860761945344515003834760587977155698471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d874ad2782c10fe1
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1356018047540 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18184864374812895508113009804196603025811434597170322754004384548862007801845105327726295851119773892875757686001007481428779789962951012074397415524075548373228864013865820377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4071340002015588795399999249365884555093927363141746187499070716282701740433634661113412428324359299679628587717398595952455450967691766665080659589809372872957197164899991552 rfl
  have hInt13 : (18184864374812895508113009804196603025811434597170322754004384548862007801845105327726295851119773892875757686001007481428779789962951012074397415524075548373228864013865820377 : Int) * 1099511627776 < ((1356018047540 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10673647991252582258074413739994035826065936733259239156728415251306332945471221871358277702557675976206540480935195743908563681143248986343637692936534819127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G030082P07AtanPositive.lo) = N3.frac (1356018047540) 1099511627776 := root129_rdn_cert (1356018047540 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1356018047542 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18184864374826391765728083719617944538603394523346920572553552260989551765948619961004203847260587843531948561734778271545331446654688741860761945344515003834760587977155698471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4165644187981574121402541879496149049725922777426838694649224845152754052557097545394395293000097133590719374596169065213510646337255925836640977227264346013317128443444330495 rfl
  have hInt17 : (18184864374826391765728083719617944538603394523346920572553552260989551765948619961004203847260587843531948561734778271545331446654688741860761945344515003834760587977155698471 : Int) * 1099511627776 ≤ (1356018047542 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10579343805286596932071871109863771331433941318974146649578261122436280633347758987077294837881938142295449694056425274647508485773684827172077375299079845986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G030082P07AtanPositive.hi) = N3.frac (1356018047542) 1099511627776 := root129_rup_cert (1356018047542 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G030082P07AtanValue.lo = N3.frac (339004511885) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G030082P07AtanValue.hi = N3.frac (678009023771) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1356018047540 : Int) * 274877906944 = (339004511885 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G030082P07AtanPositive.lo) = q11EdgeS003G030082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1356018047542 : Int) * 549755813888 = (678009023771 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G030082P07AtanPositive.hi) = q11EdgeS003G030082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G030082P07 : EV := ⟨⟨((-218212903327 : Rat) / 549755813888), ((-218212903325 : Rat) / 549755813888)⟩, ⟨((257788169437 : Rat) / 1099511627776), ((257788169439 : Rat) / 1099511627776)⟩, ⟨((339004511885 : Rat) / 274877906944), ((678009023771 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G030082P07AtU_exact : edge q11EdgeS003G030082P07U q11EdgeS003G030082Y = q11EdgeS003G030082P07 := by
  refine q11Edge082_exact q11EdgeS003G030082P07U q11EdgeS003G030082Y q11EdgeS003G030082P07LogArgument q11EdgeS003G030082P07AtanArgument q11EdgeS003G030082P07LogValue q11EdgeS003G030082P07AtanValue q11EdgeS003G030082P07
    q11EdgeS003G030082P07LogArgument_exact q11EdgeS003G030082P07AtanArgument_exact q11EdgeS003G030082P07LogValue_exact q11EdgeS003G030082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P07U = N3.frac (47137227802790857) (39514838841105625) := rfl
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
  have hInt17 : 0 < (39514838841105625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39514838841105624 rfl
  have hInt18 : (0 : Int) * 39514838841105625 ≤ (47137227802790857 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47137227802790857 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G030082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63223742145769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63223742145768 rfl
  have hInt22 : (0 : Int) * 63223742145769 ≤ (26467158046875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26467158046875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G030082P07LogValue.lo = N3.frac (257788169437) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G030082P07LogValue.hi = N3.frac (257788169439) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (257788169437 : Int) * (1099511627776 : Int) = (257788169437 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P07LogValue.lo) = N3.frac (257788169437) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (257788169439 : Int) * (1099511627776 : Int) = (257788169439 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P07LogValue.hi) = N3.frac (257788169439) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G030082P07AtanValue.lo = N3.frac (339004511885) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G030082P07AtanValue.hi = N3.frac (678009023771) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((257788169437 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-841723458339 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P07LogValue.lo) - (1 : Rat)) = N3.frac (-841723458339) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39514838841105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43447024775490355163299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (47137227802790857 : Int) * (-841723458339 : Int) * (43447024775490355163299840000 : Int) = (-39676510402678382429969606523 : Int) * 39514838841105625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P07LogValue.lo) - (1 : Rat))) = N3.frac (-39676510402678382429969606523) (43447024775490355163299840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (17378809910196142065319936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26467158046875 : Int) * (339004511885 : Int) * (17378809910196142065319936 : Int) = (8972485994664009324609375 : Int) * 63223742145769 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G030082Y * q11EdgeS003G030082P07AtanValue.lo) = N3.frac (8972485994664009324609375) (17378809910196142065319936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43447024775490355163299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (17378809910196142065319936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43447024775490355163299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-39676510402678382429969606523 : Int) * 17378809910196142065319936 + (8972485994664009324609375 : Int) * 43447024775490355163299840000) * (43447024775490355163299840000 : Int) = (-17245295416018359118446169023 : Int) * 43447024775490355163299840000 * 17378809910196142065319936 := rfl
  have hBridge57 : ((q11EdgeS003G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P07AtanValue.lo)) = N3.frac (-17245295416018359118446169023) (43447024775490355163299840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((257788169439 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-841723458337 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P07LogValue.hi) - (1 : Rat)) = N3.frac (-841723458337) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39514838841105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43447024775490355163299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (47137227802790857 : Int) * (-841723458337 : Int) * (43447024775490355163299840000 : Int) = (-39676510402584107974364024809 : Int) * 39514838841105625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P07LogValue.hi) - (1 : Rat))) = N3.frac (-39676510402584107974364024809) (43447024775490355163299840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (34757619820392284130639872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26467158046875 : Int) * (678009023771 : Int) * (34757619820392284130639872 : Int) = (17944971989354485807265625 : Int) * 63223742145769 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G030082Y * q11EdgeS003G030082P07AtanValue.hi) = N3.frac (17944971989354485807265625) (34757619820392284130639872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43447024775490355163299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (34757619820392284130639872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43447024775490355163299840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-39676510402584107974364024809 : Int) * 34757619820392284130639872 + (17944971989354485807265625 : Int) * 43447024775490355163299840000) * (43447024775490355163299840000 : Int) = (-17245295415891000715281993559 : Int) * 43447024775490355163299840000 * 34757619820392284130639872 := rfl
  have hBridge77 : ((q11EdgeS003G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P07AtanValue.hi)) = N3.frac (-17245295415891000715281993559) (43447024775490355163299840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43447024775490355163299840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-436425806654 : Int) * 43447024775490355163299840000 ≤ (-17245295416018359118446169023 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15364361516806878159177777152 rfl
  have hInt80 : (-17245295416018359118446169023 : Int) * 1099511627776 < ((-436425806654 : Int)+1) * 43447024775490355163299840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28082663258683477004122062847 rfl
  have hBridge81 : (rdn ((q11EdgeS003G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P07AtanValue.lo))) = N3.frac (-436425806654) 1099511627776 := root129_rdn_cert (-436425806654 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43447024775490355163299840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-436425806650 : Int)-1) * 43447024775490355163299840000 < (-17245295415891000715281993559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25055332364330446060798345215 rfl
  have hInt84 : (-17245295415891000715281993559 : Int) * 1099511627776 ≤ (-436425806650 : Int) * 43447024775490355163299840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18391692411159909102501494784 rfl
  have hBridge85 : (rup ((q11EdgeS003G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P07AtanValue.hi))) = N3.frac (-436425806650) 1099511627776 := root129_rup_cert (-436425806650 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G030082P07.g.lo = N3.frac (-218212903327) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-436425806654 : Int) * 549755813888 = (-218212903327 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P07AtanValue.lo))) = q11EdgeS003G030082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G030082P07.g.hi = N3.frac (-218212903325) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-436425806650 : Int) * 549755813888 = (-218212903325 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G030082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P07AtanValue.hi))) = q11EdgeS003G030082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G030082P07.l.lo = N3.frac (257788169437) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (257788169437 : Int) * 1099511627776 = (257788169437 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P07LogValue.lo) = q11EdgeS003G030082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G030082P07.l.hi = N3.frac (257788169439) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (257788169439 : Int) * 1099511627776 = (257788169439 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P07LogValue.hi) = q11EdgeS003G030082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G030082P07.a.lo = N3.frac (339004511885) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (339004511885 : Int) * 274877906944 = (339004511885 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G030082P07AtanValue.lo = q11EdgeS003G030082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G030082P07.a.hi = N3.frac (678009023771) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (678009023771 : Int) * 549755813888 = (678009023771 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G030082P07AtanValue.hi = q11EdgeS003G030082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G030082P07_exact : edge (q11EdgeS003G030082X - pinnedEdge 7) q11EdgeS003G030082Y = q11EdgeS003G030082P07 := by
  rw [q11EdgeS003G030082P07U_exact]
  exact q11EdgeS003G030082P07AtU_exact

end Li2Lean.P0.Q11Data
end
