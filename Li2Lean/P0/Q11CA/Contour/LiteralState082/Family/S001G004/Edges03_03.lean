/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G004.Coordinates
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
def q11EdgeS001G004082P03U : Rat := ((139101269093119580559 : Rat) / 78216080891228611250)
def q11EdgeS001G004082P03LogArgument : Rat := ((19386478477511149052690280650484090752481 : Rat) / 6117755309983217505926237510603626562500)
def q11EdgeS001G004082P03AtanArgument : Rat := ((46367089697706526853 : Rat) / 2036211465625000000)
theorem q11EdgeS001G004082P03U_exact : q11EdgeS001G004082X - pinnedEdge 3 = q11EdgeS001G004082P03U := by
  have hBridge1 : q11EdgeS001G004082X = N3.frac (751945278600549850361) (312864323564914445000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78216080891228611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751945278600549850361 : Int) * 32 - (20 : Int) * 312864323564914445000) * (78216080891228611250 : Int) = (139101269093119580559 : Int) * 312864323564914445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G004082X - pinnedEdge 3) = N3.frac (139101269093119580559) (78216080891228611250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G004082P03U = N3.frac (139101269093119580559) (78216080891228611250) := rfl
  have hInt9 : (78216080891228611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78216080891228611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (139101269093119580559 : Int) * 78216080891228611250 = (139101269093119580559 : Int) * 78216080891228611250 := rfl
  have hBridge12 : (q11EdgeS001G004082X - pinnedEdge 3) = q11EdgeS001G004082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G004082P03LogArgument_exact : q11EdgeS001G004082P03U ^ 2 + q11EdgeS001G004082Y ^ 2 = q11EdgeS001G004082P03LogArgument := by
  have hBridge1 : q11EdgeS001G004082P03U = N3.frac (139101269093119580559) (78216080891228611250) := rfl
  have hInt2 : (78216080891228611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78216080891228611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6117755309983217505926237510603626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139101269093119580559 : Int) * (139101269093119580559 : Int) * (6117755309983217505926237510603626562500 : Int) = (19349163063316464657680515025484090752481 : Int) * 78216080891228611250 * 78216080891228611250 := rfl
  have hBridge6 : (q11EdgeS001G004082P03U * q11EdgeS001G004082P03U) = N3.frac (19349163063316464657680515025484090752481) (6117755309983217505926237510603626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P03U ^ 2) = (q11EdgeS001G004082P03U * q11EdgeS001G004082P03U) := pow_two q11EdgeS001G004082P03U
  have hBridge8 : (q11EdgeS001G004082P03U ^ 2) = N3.frac (19349163063316464657680515025484090752481) (6117755309983217505926237510603626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
  have hInt10 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3915363398389259203792792006786321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4886907517500000 : Int) * (4886907517500000 : Int) * (3915363398389259203792792006786321 : Int) = (23881865084598012806250000000000 : Int) * 62572864712982889 * 62572864712982889 := rfl
  have hBridge14 : (q11EdgeS001G004082Y * q11EdgeS001G004082Y) = N3.frac (23881865084598012806250000000000) (3915363398389259203792792006786321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G004082Y ^ 2) = (q11EdgeS001G004082Y * q11EdgeS001G004082Y) := pow_two q11EdgeS001G004082Y
  have hBridge16 : (q11EdgeS001G004082Y ^ 2) = N3.frac (23881865084598012806250000000000) (3915363398389259203792792006786321) := hBridge15.trans hBridge14
  have hInt17 : (6117755309983217505926237510603626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3915363398389259203792792006786321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6117755309983217505926237510603626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((19349163063316464657680515025484090752481 : Int) * 3915363398389259203792792006786321 + (23881865084598012806250000000000 : Int) * 6117755309983217505926237510603626562500) * (6117755309983217505926237510603626562500 : Int) = (19386478477511149052690280650484090752481 : Int) * 6117755309983217505926237510603626562500 * 3915363398389259203792792006786321 := rfl
  have hBridge21 : ((q11EdgeS001G004082P03U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = N3.frac (19386478477511149052690280650484090752481) (6117755309983217505926237510603626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G004082P03LogArgument = N3.frac (19386478477511149052690280650484090752481) (6117755309983217505926237510603626562500) := rfl
  have hInt23 : (6117755309983217505926237510603626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6117755309983217505926237510603626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19386478477511149052690280650484090752481 : Int) * 6117755309983217505926237510603626562500 = (19386478477511149052690280650484090752481 : Int) * 6117755309983217505926237510603626562500 := rfl
  have hBridge26 : ((q11EdgeS001G004082P03U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = q11EdgeS001G004082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G004082P03AtanArgument_exact : q11EdgeS001G004082P03U / q11EdgeS001G004082Y = q11EdgeS001G004082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G004082P03U = N3.frac (139101269093119580559) (78216080891228611250) := rfl
  have hBridge2 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
  have hInt3 : (78216080891228611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2036211465625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4886907517500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (139101269093119580559 : Int) * 62572864712982889 * (2036211465625000000 : Int) = (46367089697706526853 : Int) * 78216080891228611250 * (4886907517500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G004082P03U / q11EdgeS001G004082Y) = N3.frac (46367089697706526853) (2036211465625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G004082P03AtanArgument = N3.frac (46367089697706526853) (2036211465625000000) := rfl
  have hInt10 : (2036211465625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2036211465625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (46367089697706526853 : Int) * 2036211465625000000 = (46367089697706526853 : Int) * 2036211465625000000 := rfl
  have hBridge13 : (q11EdgeS001G004082P03U / q11EdgeS001G004082Y) = q11EdgeS001G004082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G004082P03LogK : Int := 2
def q11EdgeS001G004082P03LogDown : Rat := ((435528584987 : Rat) / 549755813888)
def q11EdgeS001G004082P03LogUp : Rat := ((871057169975 : Rat) / 1099511627776)
def q11EdgeS001G004082P03LogY : Rat := ((-114227228901 : Rat) / 985284398875)
theorem q11EdgeS001G004082P03LogK_exact : logRed q11EdgeS001G004082P03LogArgument = q11EdgeS001G004082P03LogK := by
  have hBridge1 : q11EdgeS001G004082P03LogArgument = N3.frac (19386478477511149052690280650484090752481) (6117755309983217505926237510603626562500) := rfl
  have hInt2 : (6117755309983217505926237510603626562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-213852711606340415124938184968912734079 : Int) * 19386478477511149052690280650484090752481 + (677675189811586342338467423280209836264 : Int) * 6117755309983217505926237510603626562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G004082P03LogArgument.num = (19386478477511149052690280650484090752481 : Int) ∧ q11EdgeS001G004082P03LogArgument.den = (6117755309983217505926237510603626562500 : Nat) := N3.canonical hInt2 (-213852711606340415124938184968912734079) (677675189811586342338467423280209836264) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 19386478477511149052690280650484090752481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (19386478477511149052690280650484090752481 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 19386478477511149052690280650484090752481 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6117755309983217505926237510603626562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6117755309983217505926237510603626562500 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6117755309983217505926237510603626562500 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6117755309983217505926237510603626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12235510619966435011852475021207253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19386478477511149052690280650484090752481 : Int) * 1 * (12235510619966435011852475021207253125000 : Int) = (19386478477511149052690280650484090752481 : Int) * 6117755309983217505926237510603626562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G004082P03LogArgument / pow2z (1 : Int)) = N3.frac (19386478477511149052690280650484090752481) (12235510619966435011852475021207253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12235510619966435011852475021207253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12235510619966435011852475021207253124999 rfl
  have hInt41 : (4 : Int) * 12235510619966435011852475021207253125000 < (19386478477511149052690280650484090752481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9217392952667707110660941866623259757442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G004082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G004082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G004082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 19386478477511149052690280650484090752481 : Int) - (Nat.log2 6117755309983217505926237510603626562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G004082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G004082P03LogDown_exact : rdn (q11EdgeS001G004082P03LogArgument / pow2z q11EdgeS001G004082P03LogK) = q11EdgeS001G004082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G004082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G004082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G004082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P03LogArgument = N3.frac (19386478477511149052690280650484090752481) (6117755309983217505926237510603626562500) := rfl
  have hInt10 : (6117755309983217505926237510603626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24471021239932870023704950042414506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19386478477511149052690280650484090752481 : Int) * 1 * (24471021239932870023704950042414506250000 : Int) = (19386478477511149052690280650484090752481 : Int) * 6117755309983217505926237510603626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P03LogArgument / pow2z q11EdgeS001G004082P03LogK) = N3.frac (19386478477511149052690280650484090752481) (24471021239932870023704950042414506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24471021239932870023704950042414506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (871057169974 : Int) * 24471021239932870023704950042414506250000 ≤ (19386478477511149052690280650484090752481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23103503523638791667407665682157683012256 rfl
  have hInt18 : (19386478477511149052690280650484090752481 : Int) * 1099511627776 < ((871057169974 : Int)+1) * 24471021239932870023704950042414506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1367517716294078356297284360256823237743 rfl
  have hBridge19 : (rdn (q11EdgeS001G004082P03LogArgument / pow2z q11EdgeS001G004082P03LogK)) = N3.frac (871057169974) 1099511627776 := root129_rdn_cert (871057169974 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G004082P03LogDown = N3.frac (435528584987) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871057169974 : Int) * 549755813888 = (435528584987 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G004082P03LogArgument / pow2z q11EdgeS001G004082P03LogK)) = q11EdgeS001G004082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G004082P03LogUp_exact : rup (q11EdgeS001G004082P03LogArgument / pow2z q11EdgeS001G004082P03LogK) = q11EdgeS001G004082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G004082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G004082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G004082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P03LogArgument = N3.frac (19386478477511149052690280650484090752481) (6117755309983217505926237510603626562500) := rfl
  have hInt10 : (6117755309983217505926237510603626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24471021239932870023704950042414506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19386478477511149052690280650484090752481 : Int) * 1 * (24471021239932870023704950042414506250000 : Int) = (19386478477511149052690280650484090752481 : Int) * 6117755309983217505926237510603626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P03LogArgument / pow2z q11EdgeS001G004082P03LogK) = N3.frac (19386478477511149052690280650484090752481) (24471021239932870023704950042414506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24471021239932870023704950042414506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((871057169975 : Int)-1) * 24471021239932870023704950042414506250000 < (19386478477511149052690280650484090752481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23103503523638791667407665682157683012255 rfl
  have hInt18 : (19386478477511149052690280650484090752481 : Int) * 1099511627776 ≤ (871057169975 : Int) * 24471021239932870023704950042414506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1367517716294078356297284360256823237744 rfl
  have hBridge19 : (rup (q11EdgeS001G004082P03LogArgument / pow2z q11EdgeS001G004082P03LogK)) = N3.frac (871057169975) 1099511627776 := root129_rup_cert (871057169975 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G004082P03LogUp = N3.frac (871057169975) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871057169975 : Int) * 1099511627776 = (871057169975 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G004082P03LogArgument / pow2z q11EdgeS001G004082P03LogK)) = q11EdgeS001G004082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G004082P03LogY_exact : logCoordinate q11EdgeS001G004082P03LogDown = q11EdgeS001G004082P03LogY := by
  have hBridge1 : q11EdgeS001G004082P03LogDown = N3.frac (435528584987) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((435528584987 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-114227228901 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G004082P03LogDown - (1 : Rat)) = N3.frac (-114227228901) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((435528584987 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (985284398875 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G004082P03LogDown + (1 : Rat)) = N3.frac (985284398875) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-114227228901 : Int) * 549755813888 * (985284398875 : Int) = (-114227228901 : Int) * 549755813888 * (985284398875 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G004082P03LogDown - (1 : Rat)) / (q11EdgeS001G004082P03LogDown + (1 : Rat))) = N3.frac (-114227228901) (985284398875) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G004082P03LogDown = ((q11EdgeS001G004082P03LogDown - (1 : Rat)) / (q11EdgeS001G004082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G004082P03LogDown = N3.frac (-114227228901) (985284398875) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G004082P03LogY = N3.frac (-114227228901) (985284398875) := rfl
  have hInt23 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-114227228901 : Int) * 985284398875 = (-114227228901 : Int) * 985284398875 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G004082P03LogDown = q11EdgeS001G004082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G004082P03LogH0 : Rat := ((9527213286566486465466520001142956955518662679877370469875889792570661882595395481242902127943139250766231407597657035876 : Rat) / 9484375649462298519749099651932001408478767672624085053457680974999923331651713373086913889080677564255893230438232421875)
def q11EdgeS001G004082P03LogH1 : Rat := ((9849347943784938962089665026748375451846689731818608159002212392651962265876659633760874131758603 : Rat) / 29309390635211610430061081606625794401324010871767558039642401114265150141819631636142730712890625)
def q11EdgeS001G004082P03LogH2 : Rat := ((2032288984907960678691661910928808691514258290367466765754958666259007776 : Rat) / 10063807526506115309702464490097515473454020585959417864414409637451171875)
def q11EdgeS001G004082P03LogH3 : Rat := ((1496604031046648499169912248539132131015303425601 : Rat) / 10366666082325723853713712032378636864494873046875)
def q11EdgeS001G004082P03LogH4 : Rat := ((10796069551732784160932084 : Rat) / 96107749319980540025296875)
def q11EdgeS001G004082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082P03LogP1 : Rat := ((13047859822401449667801 : Rat) / 970785346666470101265625)
def q11EdgeS001G004082P03LogP2 : Rat := ((170246645945037989666272991818621533256175601 : Rat) / 942424189302338532155792002943512442226806640625)
def q11EdgeS001G004082P03LogP3 : Rat := ((2221354371524865865089084523089776778616654463036039990853171523401 : Rat) / 914891593318737755427496771827046861223092780541765260401309967041015625)
def q11EdgeS001G004082P03LogP4 : Rat := ((28983920455535120169552094934936227193726435910179830189150166509676997481258604547711201 : Rat) / 888163352582170013032153988079569527312848814295986607261890942856519701267261564731597900390625)
def q11EdgeS001G004082P03LogP5 : Rat := ((378178131207456217208685789821239406239880736687735147287208527829829394973123010560529842106317711496336739001 : Rat) / 862215968132936229068099968357454673498069788420371368496152815909083939241064852098810353552788869477808475494384765625)
def q11EdgeS001G004082P03LogP6 : Rat := ((4934415243892631808484152595843565220736001825108751396727170872756121485618279773426884077764060440116167864397215260322383090606801 : Rat) / 837026627525298634726207591893367594526644384327946505255529535029474686586332291382503211948878521571882547039559211130836047232151031494140625)
theorem q11EdgeS001G004082P03LogH6_exact : hsum (q11EdgeS001G004082P03LogY ^ 2) 6 0 = q11EdgeS001G004082P03LogH6 := by
  have hBridge1 : q11EdgeS001G004082P03LogY = N3.frac (-114227228901) (985284398875) := rfl
  have hInt2 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114227228901 : Int) * (-114227228901 : Int) * (970785346666470101265625 : Int) = (13047859822401449667801 : Int) * 985284398875 * 985284398875 := rfl
  have hBridge6 : (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogY) = N3.frac (13047859822401449667801) (970785346666470101265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P03LogY ^ 2) = (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogY) := pow_two q11EdgeS001G004082P03LogY
  have hBridge8 : (q11EdgeS001G004082P03LogY ^ 2) = N3.frac (13047859822401449667801) (970785346666470101265625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G004082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G004082P03LogH5_exact : hsum (q11EdgeS001G004082P03LogY ^ 2) 5 1 = q11EdgeS001G004082P03LogH5 := by
  have hBridge1 : q11EdgeS001G004082P03LogY = N3.frac (-114227228901) (985284398875) := rfl
  have hInt2 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114227228901 : Int) * (-114227228901 : Int) * (970785346666470101265625 : Int) = (13047859822401449667801 : Int) * 985284398875 * 985284398875 := rfl
  have hBridge6 : (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogY) = N3.frac (13047859822401449667801) (970785346666470101265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P03LogY ^ 2) = (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogY) := pow_two q11EdgeS001G004082P03LogY
  have hBridge8 : (q11EdgeS001G004082P03LogY ^ 2) = N3.frac (13047859822401449667801) (970785346666470101265625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13047859822401449667801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 970785346666470101265625 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G004082P03LogY ^ 2) * q11EdgeS001G004082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082P03LogY ^ 2) * q11EdgeS001G004082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082P03LogY ^ 2) * q11EdgeS001G004082P03LogH6)) = q11EdgeS001G004082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P03LogY ^ 2) 5 0 q11EdgeS001G004082P03LogH6 q11EdgeS001G004082P03LogH5 q11EdgeS001G004082P03LogH6_exact hBridge32
theorem q11EdgeS001G004082P03LogH4_exact : hsum (q11EdgeS001G004082P03LogY ^ 2) 4 2 = q11EdgeS001G004082P03LogH4 := by
  have hBridge1 : q11EdgeS001G004082P03LogY = N3.frac (-114227228901) (985284398875) := rfl
  have hInt2 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114227228901 : Int) * (-114227228901 : Int) * (970785346666470101265625 : Int) = (13047859822401449667801 : Int) * 985284398875 * 985284398875 := rfl
  have hBridge6 : (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogY) = N3.frac (13047859822401449667801) (970785346666470101265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P03LogY ^ 2) = (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogY) := pow_two q11EdgeS001G004082P03LogY
  have hBridge8 : (q11EdgeS001G004082P03LogY ^ 2) = N3.frac (13047859822401449667801) (970785346666470101265625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P03LogH4 = N3.frac (10796069551732784160932084) (96107749319980540025296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10678638813331171113921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13047859822401449667801 : Int) * (1 : Int) * (10678638813331171113921875 : Int) = (13047859822401449667801 : Int) * 970785346666470101265625 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G004082P03LogY ^ 2) * q11EdgeS001G004082P03LogH5) = N3.frac (13047859822401449667801) (10678638813331171113921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10678638813331171113921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96107749319980540025296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10678638813331171113921875 + (13047859822401449667801 : Int) * 9) * (96107749319980540025296875 : Int) = (10796069551732784160932084 : Int) * 9 * 10678638813331171113921875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082P03LogY ^ 2) * q11EdgeS001G004082P03LogH5)) = N3.frac (10796069551732784160932084) (96107749319980540025296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96107749319980540025296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96107749319980540025296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10796069551732784160932084 : Int) * 96107749319980540025296875 = (10796069551732784160932084 : Int) * 96107749319980540025296875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082P03LogY ^ 2) * q11EdgeS001G004082P03LogH5)) = q11EdgeS001G004082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P03LogY ^ 2) 4 1 q11EdgeS001G004082P03LogH5 q11EdgeS001G004082P03LogH4 q11EdgeS001G004082P03LogH5_exact hBridge32
theorem q11EdgeS001G004082P03LogH3_exact : hsum (q11EdgeS001G004082P03LogY ^ 2) 3 3 = q11EdgeS001G004082P03LogH3 := by
  have hBridge1 : q11EdgeS001G004082P03LogY = N3.frac (-114227228901) (985284398875) := rfl
  have hInt2 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114227228901 : Int) * (-114227228901 : Int) * (970785346666470101265625 : Int) = (13047859822401449667801 : Int) * 985284398875 * 985284398875 := rfl
  have hBridge6 : (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogY) = N3.frac (13047859822401449667801) (970785346666470101265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P03LogY ^ 2) = (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogY) := pow_two q11EdgeS001G004082P03LogY
  have hBridge8 : (q11EdgeS001G004082P03LogY ^ 2) = N3.frac (13047859822401449667801) (970785346666470101265625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P03LogH3 = N3.frac (1496604031046648499169912248539132131015303425601) (10366666082325723853713712032378636864494873046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P03LogH4 = N3.frac (10796069551732784160932084) (96107749319980540025296875) := rfl
  have hInt19 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96107749319980540025296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10366666082325723853713712032378636864494873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13047859822401449667801 : Int) * (10796069551732784160932084 : Int) * (10366666082325723853713712032378636864494873046875 : Int) = (15651733571545091496524815342184007516035847476 : Int) * 970785346666470101265625 * 96107749319980540025296875 := rfl
  have hBridge23 : ((q11EdgeS001G004082P03LogY ^ 2) * q11EdgeS001G004082P03LogH4) = N3.frac (15651733571545091496524815342184007516035847476) (10366666082325723853713712032378636864494873046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10366666082325723853713712032378636864494873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10366666082325723853713712032378636864494873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10366666082325723853713712032378636864494873046875 + (15651733571545091496524815342184007516035847476 : Int) * 7) * (10366666082325723853713712032378636864494873046875 : Int) = (1496604031046648499169912248539132131015303425601 : Int) * 7 * 10366666082325723853713712032378636864494873046875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082P03LogY ^ 2) * q11EdgeS001G004082P03LogH4)) = N3.frac (1496604031046648499169912248539132131015303425601) (10366666082325723853713712032378636864494873046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10366666082325723853713712032378636864494873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10366666082325723853713712032378636864494873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1496604031046648499169912248539132131015303425601 : Int) * 10366666082325723853713712032378636864494873046875 = (1496604031046648499169912248539132131015303425601 : Int) * 10366666082325723853713712032378636864494873046875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082P03LogY ^ 2) * q11EdgeS001G004082P03LogH4)) = q11EdgeS001G004082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P03LogY ^ 2) 3 2 q11EdgeS001G004082P03LogH4 q11EdgeS001G004082P03LogH3 q11EdgeS001G004082P03LogH4_exact hBridge32
theorem q11EdgeS001G004082P03LogH2_exact : hsum (q11EdgeS001G004082P03LogY ^ 2) 2 4 = q11EdgeS001G004082P03LogH2 := by
  have hBridge1 : q11EdgeS001G004082P03LogY = N3.frac (-114227228901) (985284398875) := rfl
  have hInt2 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114227228901 : Int) * (-114227228901 : Int) * (970785346666470101265625 : Int) = (13047859822401449667801 : Int) * 985284398875 * 985284398875 := rfl
  have hBridge6 : (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogY) = N3.frac (13047859822401449667801) (970785346666470101265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P03LogY ^ 2) = (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogY) := pow_two q11EdgeS001G004082P03LogY
  have hBridge8 : (q11EdgeS001G004082P03LogY ^ 2) = N3.frac (13047859822401449667801) (970785346666470101265625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P03LogH2 = N3.frac (2032288984907960678691661910928808691514258290367466765754958666259007776) (10063807526506115309702464490097515473454020585959417864414409637451171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P03LogH3 = N3.frac (1496604031046648499169912248539132131015303425601) (10366666082325723853713712032378636864494873046875) := rfl
  have hInt19 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10366666082325723853713712032378636864494873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10063807526506115309702464490097515473454020585959417864414409637451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13047859822401449667801 : Int) * (1496604031046648499169912248539132131015303425601 : Int) * (10063807526506115309702464490097515473454020585959417864414409637451171875 : Int) = (19527479606737616751169012909305596823454173175583192872076738768773401 : Int) * 970785346666470101265625 * 10366666082325723853713712032378636864494873046875 := rfl
  have hBridge23 : ((q11EdgeS001G004082P03LogY ^ 2) * q11EdgeS001G004082P03LogH3) = N3.frac (19527479606737616751169012909305596823454173175583192872076738768773401) (10063807526506115309702464490097515473454020585959417864414409637451171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10063807526506115309702464490097515473454020585959417864414409637451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10063807526506115309702464490097515473454020585959417864414409637451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10063807526506115309702464490097515473454020585959417864414409637451171875 + (19527479606737616751169012909305596823454173175583192872076738768773401 : Int) * 5) * (10063807526506115309702464490097515473454020585959417864414409637451171875 : Int) = (2032288984907960678691661910928808691514258290367466765754958666259007776 : Int) * 5 * 10063807526506115309702464490097515473454020585959417864414409637451171875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082P03LogY ^ 2) * q11EdgeS001G004082P03LogH3)) = N3.frac (2032288984907960678691661910928808691514258290367466765754958666259007776) (10063807526506115309702464490097515473454020585959417864414409637451171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10063807526506115309702464490097515473454020585959417864414409637451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10063807526506115309702464490097515473454020585959417864414409637451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2032288984907960678691661910928808691514258290367466765754958666259007776 : Int) * 10063807526506115309702464490097515473454020585959417864414409637451171875 = (2032288984907960678691661910928808691514258290367466765754958666259007776 : Int) * 10063807526506115309702464490097515473454020585959417864414409637451171875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082P03LogY ^ 2) * q11EdgeS001G004082P03LogH3)) = q11EdgeS001G004082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P03LogY ^ 2) 2 3 q11EdgeS001G004082P03LogH3 q11EdgeS001G004082P03LogH2 q11EdgeS001G004082P03LogH3_exact hBridge32
theorem q11EdgeS001G004082P03LogH1_exact : hsum (q11EdgeS001G004082P03LogY ^ 2) 1 5 = q11EdgeS001G004082P03LogH1 := by
  have hBridge1 : q11EdgeS001G004082P03LogY = N3.frac (-114227228901) (985284398875) := rfl
  have hInt2 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114227228901 : Int) * (-114227228901 : Int) * (970785346666470101265625 : Int) = (13047859822401449667801 : Int) * 985284398875 * 985284398875 := rfl
  have hBridge6 : (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogY) = N3.frac (13047859822401449667801) (970785346666470101265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P03LogY ^ 2) = (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogY) := pow_two q11EdgeS001G004082P03LogY
  have hBridge8 : (q11EdgeS001G004082P03LogY ^ 2) = N3.frac (13047859822401449667801) (970785346666470101265625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P03LogH1 = N3.frac (9849347943784938962089665026748375451846689731818608159002212392651962265876659633760874131758603) (29309390635211610430061081606625794401324010871767558039642401114265150141819631636142730712890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P03LogH2 = N3.frac (2032288984907960678691661910928808691514258290367466765754958666259007776) (10063807526506115309702464490097515473454020585959417864414409637451171875) := rfl
  have hInt19 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10063807526506115309702464490097515473454020585959417864414409637451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9769796878403870143353693868875264800441336957255852679880800371421716713939877212047576904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13047859822401449667801 : Int) * (2032288984907960678691661910928808691514258290367466765754958666259007776 : Int) * (9769796878403870143353693868875264800441336957255852679880800371421716713939877212047576904296875 : Int) = (26517021793689606245323719291036883801784258187585159707137340410081850645594140571099075820576 : Int) * 970785346666470101265625 * 10063807526506115309702464490097515473454020585959417864414409637451171875 := rfl
  have hBridge23 : ((q11EdgeS001G004082P03LogY ^ 2) * q11EdgeS001G004082P03LogH2) = N3.frac (26517021793689606245323719291036883801784258187585159707137340410081850645594140571099075820576) (9769796878403870143353693868875264800441336957255852679880800371421716713939877212047576904296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9769796878403870143353693868875264800441336957255852679880800371421716713939877212047576904296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29309390635211610430061081606625794401324010871767558039642401114265150141819631636142730712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9769796878403870143353693868875264800441336957255852679880800371421716713939877212047576904296875 + (26517021793689606245323719291036883801784258187585159707137340410081850645594140571099075820576 : Int) * 3) * (29309390635211610430061081606625794401324010871767558039642401114265150141819631636142730712890625 : Int) = (9849347943784938962089665026748375451846689731818608159002212392651962265876659633760874131758603 : Int) * 3 * 9769796878403870143353693868875264800441336957255852679880800371421716713939877212047576904296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082P03LogY ^ 2) * q11EdgeS001G004082P03LogH2)) = N3.frac (9849347943784938962089665026748375451846689731818608159002212392651962265876659633760874131758603) (29309390635211610430061081606625794401324010871767558039642401114265150141819631636142730712890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29309390635211610430061081606625794401324010871767558039642401114265150141819631636142730712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29309390635211610430061081606625794401324010871767558039642401114265150141819631636142730712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9849347943784938962089665026748375451846689731818608159002212392651962265876659633760874131758603 : Int) * 29309390635211610430061081606625794401324010871767558039642401114265150141819631636142730712890625 = (9849347943784938962089665026748375451846689731818608159002212392651962265876659633760874131758603 : Int) * 29309390635211610430061081606625794401324010871767558039642401114265150141819631636142730712890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082P03LogY ^ 2) * q11EdgeS001G004082P03LogH2)) = q11EdgeS001G004082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P03LogY ^ 2) 1 4 q11EdgeS001G004082P03LogH2 q11EdgeS001G004082P03LogH1 q11EdgeS001G004082P03LogH2_exact hBridge32
theorem q11EdgeS001G004082P03LogH0_exact : hsum (q11EdgeS001G004082P03LogY ^ 2) 0 6 = q11EdgeS001G004082P03LogH0 := by
  have hBridge1 : q11EdgeS001G004082P03LogY = N3.frac (-114227228901) (985284398875) := rfl
  have hInt2 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114227228901 : Int) * (-114227228901 : Int) * (970785346666470101265625 : Int) = (13047859822401449667801 : Int) * 985284398875 * 985284398875 := rfl
  have hBridge6 : (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogY) = N3.frac (13047859822401449667801) (970785346666470101265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P03LogY ^ 2) = (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogY) := pow_two q11EdgeS001G004082P03LogY
  have hBridge8 : (q11EdgeS001G004082P03LogY ^ 2) = N3.frac (13047859822401449667801) (970785346666470101265625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P03LogH0 = N3.frac (9527213286566486465466520001142956955518662679877370469875889792570661882595395481242902127943139250766231407597657035876) (9484375649462298519749099651932001408478767672624085053457680974999923331651713373086913889080677564255893230438232421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P03LogH1 = N3.frac (9849347943784938962089665026748375451846689731818608159002212392651962265876659633760874131758603) (29309390635211610430061081606625794401324010871767558039642401114265150141819631636142730712890625) := rfl
  have hInt19 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29309390635211610430061081606625794401324010871767558039642401114265150141819631636142730712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9484375649462298519749099651932001408478767672624085053457680974999923331651713373086913889080677564255893230438232421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13047859822401449667801 : Int) * (9849347943784938962089665026748375451846689731818608159002212392651962265876659633760874131758603 : Int) * (9484375649462298519749099651932001408478767672624085053457680974999923331651713373086913889080677564255893230438232421875 : Int) = (42837637104187945717420349210955547039895007253285416418208817570738550943682108155988238862461686510338177159424614001 : Int) * 970785346666470101265625 * 29309390635211610430061081606625794401324010871767558039642401114265150141819631636142730712890625 := rfl
  have hBridge23 : ((q11EdgeS001G004082P03LogY ^ 2) * q11EdgeS001G004082P03LogH1) = N3.frac (42837637104187945717420349210955547039895007253285416418208817570738550943682108155988238862461686510338177159424614001) (9484375649462298519749099651932001408478767672624085053457680974999923331651713373086913889080677564255893230438232421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9484375649462298519749099651932001408478767672624085053457680974999923331651713373086913889080677564255893230438232421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9484375649462298519749099651932001408478767672624085053457680974999923331651713373086913889080677564255893230438232421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9484375649462298519749099651932001408478767672624085053457680974999923331651713373086913889080677564255893230438232421875 + (42837637104187945717420349210955547039895007253285416418208817570738550943682108155988238862461686510338177159424614001 : Int) * 1) * (9484375649462298519749099651932001408478767672624085053457680974999923331651713373086913889080677564255893230438232421875 : Int) = (9527213286566486465466520001142956955518662679877370469875889792570661882595395481242902127943139250766231407597657035876 : Int) * 1 * 9484375649462298519749099651932001408478767672624085053457680974999923331651713373086913889080677564255893230438232421875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082P03LogY ^ 2) * q11EdgeS001G004082P03LogH1)) = N3.frac (9527213286566486465466520001142956955518662679877370469875889792570661882595395481242902127943139250766231407597657035876) (9484375649462298519749099651932001408478767672624085053457680974999923331651713373086913889080677564255893230438232421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9484375649462298519749099651932001408478767672624085053457680974999923331651713373086913889080677564255893230438232421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9484375649462298519749099651932001408478767672624085053457680974999923331651713373086913889080677564255893230438232421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9527213286566486465466520001142956955518662679877370469875889792570661882595395481242902127943139250766231407597657035876 : Int) * 9484375649462298519749099651932001408478767672624085053457680974999923331651713373086913889080677564255893230438232421875 = (9527213286566486465466520001142956955518662679877370469875889792570661882595395481242902127943139250766231407597657035876 : Int) * 9484375649462298519749099651932001408478767672624085053457680974999923331651713373086913889080677564255893230438232421875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082P03LogY ^ 2) * q11EdgeS001G004082P03LogH1)) = q11EdgeS001G004082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P03LogY ^ 2) 0 5 q11EdgeS001G004082P03LogH1 q11EdgeS001G004082P03LogH0 q11EdgeS001G004082P03LogH1_exact hBridge32
theorem q11EdgeS001G004082P03LogP0_exact : (q11EdgeS001G004082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G004082P03LogP0 := by
  have hBridge1 : q11EdgeS001G004082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G004082P03LogP1_exact : (q11EdgeS001G004082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G004082P03LogP1 := by
  have hBridge1 : q11EdgeS001G004082P03LogP1 = N3.frac (13047859822401449667801) (970785346666470101265625) := rfl
  have hBridge2 : q11EdgeS001G004082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082P03LogY = N3.frac (-114227228901) (985284398875) := rfl
  have hInt4 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114227228901 : Int) * (-114227228901 : Int) * (970785346666470101265625 : Int) = (13047859822401449667801 : Int) * 985284398875 * 985284398875 := rfl
  have hBridge8 : (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogY) = N3.frac (13047859822401449667801) (970785346666470101265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P03LogY ^ 2) = (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogY) := pow_two q11EdgeS001G004082P03LogY
  have hBridge10 : (q11EdgeS001G004082P03LogY ^ 2) = N3.frac (13047859822401449667801) (970785346666470101265625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13047859822401449667801 : Int) * (970785346666470101265625 : Int) = (13047859822401449667801 : Int) * 1 * 970785346666470101265625 := rfl
  have hBridge15 : (q11EdgeS001G004082P03LogP0 * (q11EdgeS001G004082P03LogY ^ 2)) = N3.frac (13047859822401449667801) (970785346666470101265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13047859822401449667801 : Int) * 970785346666470101265625 = (13047859822401449667801 : Int) * 970785346666470101265625 := rfl
  have hBridge19 : (q11EdgeS001G004082P03LogP0 * (q11EdgeS001G004082P03LogY ^ 2)) = q11EdgeS001G004082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P03LogY ^ 2) 0 q11EdgeS001G004082P03LogP0 q11EdgeS001G004082P03LogP1 q11EdgeS001G004082P03LogP0_exact hBridge19
theorem q11EdgeS001G004082P03LogP2_exact : (q11EdgeS001G004082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G004082P03LogP2 := by
  have hBridge1 : q11EdgeS001G004082P03LogP2 = N3.frac (170246645945037989666272991818621533256175601) (942424189302338532155792002943512442226806640625) := rfl
  have hBridge2 : q11EdgeS001G004082P03LogP1 = N3.frac (13047859822401449667801) (970785346666470101265625) := rfl
  have hBridge3 : q11EdgeS001G004082P03LogY = N3.frac (-114227228901) (985284398875) := rfl
  have hInt4 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114227228901 : Int) * (-114227228901 : Int) * (970785346666470101265625 : Int) = (13047859822401449667801 : Int) * 985284398875 * 985284398875 := rfl
  have hBridge8 : (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogY) = N3.frac (13047859822401449667801) (970785346666470101265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P03LogY ^ 2) = (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogY) := pow_two q11EdgeS001G004082P03LogY
  have hBridge10 : (q11EdgeS001G004082P03LogY ^ 2) = N3.frac (13047859822401449667801) (970785346666470101265625) := hBridge9.trans hBridge8
  have hInt11 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (942424189302338532155792002943512442226806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13047859822401449667801 : Int) * (13047859822401449667801 : Int) * (942424189302338532155792002943512442226806640625 : Int) = (170246645945037989666272991818621533256175601 : Int) * 970785346666470101265625 * 970785346666470101265625 := rfl
  have hBridge15 : (q11EdgeS001G004082P03LogP1 * (q11EdgeS001G004082P03LogY ^ 2)) = N3.frac (170246645945037989666272991818621533256175601) (942424189302338532155792002943512442226806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (942424189302338532155792002943512442226806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (942424189302338532155792002943512442226806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (170246645945037989666272991818621533256175601 : Int) * 942424189302338532155792002943512442226806640625 = (170246645945037989666272991818621533256175601 : Int) * 942424189302338532155792002943512442226806640625 := rfl
  have hBridge19 : (q11EdgeS001G004082P03LogP1 * (q11EdgeS001G004082P03LogY ^ 2)) = q11EdgeS001G004082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P03LogY ^ 2) 1 q11EdgeS001G004082P03LogP1 q11EdgeS001G004082P03LogP2 q11EdgeS001G004082P03LogP1_exact hBridge19
theorem q11EdgeS001G004082P03LogP3_exact : (q11EdgeS001G004082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G004082P03LogP3 := by
  have hBridge1 : q11EdgeS001G004082P03LogP3 = N3.frac (2221354371524865865089084523089776778616654463036039990853171523401) (914891593318737755427496771827046861223092780541765260401309967041015625) := rfl
  have hBridge2 : q11EdgeS001G004082P03LogP2 = N3.frac (170246645945037989666272991818621533256175601) (942424189302338532155792002943512442226806640625) := rfl
  have hBridge3 : q11EdgeS001G004082P03LogY = N3.frac (-114227228901) (985284398875) := rfl
  have hInt4 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114227228901 : Int) * (-114227228901 : Int) * (970785346666470101265625 : Int) = (13047859822401449667801 : Int) * 985284398875 * 985284398875 := rfl
  have hBridge8 : (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogY) = N3.frac (13047859822401449667801) (970785346666470101265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P03LogY ^ 2) = (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogY) := pow_two q11EdgeS001G004082P03LogY
  have hBridge10 : (q11EdgeS001G004082P03LogY ^ 2) = N3.frac (13047859822401449667801) (970785346666470101265625) := hBridge9.trans hBridge8
  have hInt11 : (942424189302338532155792002943512442226806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (914891593318737755427496771827046861223092780541765260401309967041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (170246645945037989666272991818621533256175601 : Int) * (13047859822401449667801 : Int) * (914891593318737755427496771827046861223092780541765260401309967041015625 : Int) = (2221354371524865865089084523089776778616654463036039990853171523401 : Int) * 942424189302338532155792002943512442226806640625 * 970785346666470101265625 := rfl
  have hBridge15 : (q11EdgeS001G004082P03LogP2 * (q11EdgeS001G004082P03LogY ^ 2)) = N3.frac (2221354371524865865089084523089776778616654463036039990853171523401) (914891593318737755427496771827046861223092780541765260401309967041015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (914891593318737755427496771827046861223092780541765260401309967041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (914891593318737755427496771827046861223092780541765260401309967041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2221354371524865865089084523089776778616654463036039990853171523401 : Int) * 914891593318737755427496771827046861223092780541765260401309967041015625 = (2221354371524865865089084523089776778616654463036039990853171523401 : Int) * 914891593318737755427496771827046861223092780541765260401309967041015625 := rfl
  have hBridge19 : (q11EdgeS001G004082P03LogP2 * (q11EdgeS001G004082P03LogY ^ 2)) = q11EdgeS001G004082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P03LogY ^ 2) 2 q11EdgeS001G004082P03LogP2 q11EdgeS001G004082P03LogP3 q11EdgeS001G004082P03LogP2_exact hBridge19
theorem q11EdgeS001G004082P03LogP4_exact : (q11EdgeS001G004082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G004082P03LogP4 := by
  have hBridge1 : q11EdgeS001G004082P03LogP4 = N3.frac (28983920455535120169552094934936227193726435910179830189150166509676997481258604547711201) (888163352582170013032153988079569527312848814295986607261890942856519701267261564731597900390625) := rfl
  have hBridge2 : q11EdgeS001G004082P03LogP3 = N3.frac (2221354371524865865089084523089776778616654463036039990853171523401) (914891593318737755427496771827046861223092780541765260401309967041015625) := rfl
  have hBridge3 : q11EdgeS001G004082P03LogY = N3.frac (-114227228901) (985284398875) := rfl
  have hInt4 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114227228901 : Int) * (-114227228901 : Int) * (970785346666470101265625 : Int) = (13047859822401449667801 : Int) * 985284398875 * 985284398875 := rfl
  have hBridge8 : (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogY) = N3.frac (13047859822401449667801) (970785346666470101265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P03LogY ^ 2) = (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogY) := pow_two q11EdgeS001G004082P03LogY
  have hBridge10 : (q11EdgeS001G004082P03LogY ^ 2) = N3.frac (13047859822401449667801) (970785346666470101265625) := hBridge9.trans hBridge8
  have hInt11 : (914891593318737755427496771827046861223092780541765260401309967041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (888163352582170013032153988079569527312848814295986607261890942856519701267261564731597900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2221354371524865865089084523089776778616654463036039990853171523401 : Int) * (13047859822401449667801 : Int) * (888163352582170013032153988079569527312848814295986607261890942856519701267261564731597900390625 : Int) = (28983920455535120169552094934936227193726435910179830189150166509676997481258604547711201 : Int) * 914891593318737755427496771827046861223092780541765260401309967041015625 * 970785346666470101265625 := rfl
  have hBridge15 : (q11EdgeS001G004082P03LogP3 * (q11EdgeS001G004082P03LogY ^ 2)) = N3.frac (28983920455535120169552094934936227193726435910179830189150166509676997481258604547711201) (888163352582170013032153988079569527312848814295986607261890942856519701267261564731597900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (888163352582170013032153988079569527312848814295986607261890942856519701267261564731597900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (888163352582170013032153988079569527312848814295986607261890942856519701267261564731597900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28983920455535120169552094934936227193726435910179830189150166509676997481258604547711201 : Int) * 888163352582170013032153988079569527312848814295986607261890942856519701267261564731597900390625 = (28983920455535120169552094934936227193726435910179830189150166509676997481258604547711201 : Int) * 888163352582170013032153988079569527312848814295986607261890942856519701267261564731597900390625 := rfl
  have hBridge19 : (q11EdgeS001G004082P03LogP3 * (q11EdgeS001G004082P03LogY ^ 2)) = q11EdgeS001G004082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P03LogY ^ 2) 3 q11EdgeS001G004082P03LogP3 q11EdgeS001G004082P03LogP4 q11EdgeS001G004082P03LogP3_exact hBridge19
theorem q11EdgeS001G004082P03LogP5_exact : (q11EdgeS001G004082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G004082P03LogP5 := by
  have hBridge1 : q11EdgeS001G004082P03LogP5 = N3.frac (378178131207456217208685789821239406239880736687735147287208527829829394973123010560529842106317711496336739001) (862215968132936229068099968357454673498069788420371368496152815909083939241064852098810353552788869477808475494384765625) := rfl
  have hBridge2 : q11EdgeS001G004082P03LogP4 = N3.frac (28983920455535120169552094934936227193726435910179830189150166509676997481258604547711201) (888163352582170013032153988079569527312848814295986607261890942856519701267261564731597900390625) := rfl
  have hBridge3 : q11EdgeS001G004082P03LogY = N3.frac (-114227228901) (985284398875) := rfl
  have hInt4 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114227228901 : Int) * (-114227228901 : Int) * (970785346666470101265625 : Int) = (13047859822401449667801 : Int) * 985284398875 * 985284398875 := rfl
  have hBridge8 : (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogY) = N3.frac (13047859822401449667801) (970785346666470101265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P03LogY ^ 2) = (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogY) := pow_two q11EdgeS001G004082P03LogY
  have hBridge10 : (q11EdgeS001G004082P03LogY ^ 2) = N3.frac (13047859822401449667801) (970785346666470101265625) := hBridge9.trans hBridge8
  have hInt11 : (888163352582170013032153988079569527312848814295986607261890942856519701267261564731597900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (862215968132936229068099968357454673498069788420371368496152815909083939241064852098810353552788869477808475494384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28983920455535120169552094934936227193726435910179830189150166509676997481258604547711201 : Int) * (13047859822401449667801 : Int) * (862215968132936229068099968357454673498069788420371368496152815909083939241064852098810353552788869477808475494384765625 : Int) = (378178131207456217208685789821239406239880736687735147287208527829829394973123010560529842106317711496336739001 : Int) * 888163352582170013032153988079569527312848814295986607261890942856519701267261564731597900390625 * 970785346666470101265625 := rfl
  have hBridge15 : (q11EdgeS001G004082P03LogP4 * (q11EdgeS001G004082P03LogY ^ 2)) = N3.frac (378178131207456217208685789821239406239880736687735147287208527829829394973123010560529842106317711496336739001) (862215968132936229068099968357454673498069788420371368496152815909083939241064852098810353552788869477808475494384765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (862215968132936229068099968357454673498069788420371368496152815909083939241064852098810353552788869477808475494384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (862215968132936229068099968357454673498069788420371368496152815909083939241064852098810353552788869477808475494384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (378178131207456217208685789821239406239880736687735147287208527829829394973123010560529842106317711496336739001 : Int) * 862215968132936229068099968357454673498069788420371368496152815909083939241064852098810353552788869477808475494384765625 = (378178131207456217208685789821239406239880736687735147287208527829829394973123010560529842106317711496336739001 : Int) * 862215968132936229068099968357454673498069788420371368496152815909083939241064852098810353552788869477808475494384765625 := rfl
  have hBridge19 : (q11EdgeS001G004082P03LogP4 * (q11EdgeS001G004082P03LogY ^ 2)) = q11EdgeS001G004082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P03LogY ^ 2) 4 q11EdgeS001G004082P03LogP4 q11EdgeS001G004082P03LogP5 q11EdgeS001G004082P03LogP4_exact hBridge19
theorem q11EdgeS001G004082P03LogP6_exact : (q11EdgeS001G004082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G004082P03LogP6 := by
  have hBridge1 : q11EdgeS001G004082P03LogP6 = N3.frac (4934415243892631808484152595843565220736001825108751396727170872756121485618279773426884077764060440116167864397215260322383090606801) (837026627525298634726207591893367594526644384327946505255529535029474686586332291382503211948878521571882547039559211130836047232151031494140625) := rfl
  have hBridge2 : q11EdgeS001G004082P03LogP5 = N3.frac (378178131207456217208685789821239406239880736687735147287208527829829394973123010560529842106317711496336739001) (862215968132936229068099968357454673498069788420371368496152815909083939241064852098810353552788869477808475494384765625) := rfl
  have hBridge3 : q11EdgeS001G004082P03LogY = N3.frac (-114227228901) (985284398875) := rfl
  have hInt4 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114227228901 : Int) * (-114227228901 : Int) * (970785346666470101265625 : Int) = (13047859822401449667801 : Int) * 985284398875 * 985284398875 := rfl
  have hBridge8 : (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogY) = N3.frac (13047859822401449667801) (970785346666470101265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P03LogY ^ 2) = (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogY) := pow_two q11EdgeS001G004082P03LogY
  have hBridge10 : (q11EdgeS001G004082P03LogY ^ 2) = N3.frac (13047859822401449667801) (970785346666470101265625) := hBridge9.trans hBridge8
  have hInt11 : (862215968132936229068099968357454673498069788420371368496152815909083939241064852098810353552788869477808475494384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (837026627525298634726207591893367594526644384327946505255529535029474686586332291382503211948878521571882547039559211130836047232151031494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (378178131207456217208685789821239406239880736687735147287208527829829394973123010560529842106317711496336739001 : Int) * (13047859822401449667801 : Int) * (837026627525298634726207591893367594526644384327946505255529535029474686586332291382503211948878521571882547039559211130836047232151031494140625 : Int) = (4934415243892631808484152595843565220736001825108751396727170872756121485618279773426884077764060440116167864397215260322383090606801 : Int) * 862215968132936229068099968357454673498069788420371368496152815909083939241064852098810353552788869477808475494384765625 * 970785346666470101265625 := rfl
  have hBridge15 : (q11EdgeS001G004082P03LogP5 * (q11EdgeS001G004082P03LogY ^ 2)) = N3.frac (4934415243892631808484152595843565220736001825108751396727170872756121485618279773426884077764060440116167864397215260322383090606801) (837026627525298634726207591893367594526644384327946505255529535029474686586332291382503211948878521571882547039559211130836047232151031494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (837026627525298634726207591893367594526644384327946505255529535029474686586332291382503211948878521571882547039559211130836047232151031494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (837026627525298634726207591893367594526644384327946505255529535029474686586332291382503211948878521571882547039559211130836047232151031494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4934415243892631808484152595843565220736001825108751396727170872756121485618279773426884077764060440116167864397215260322383090606801 : Int) * 837026627525298634726207591893367594526644384327946505255529535029474686586332291382503211948878521571882547039559211130836047232151031494140625 = (4934415243892631808484152595843565220736001825108751396727170872756121485618279773426884077764060440116167864397215260322383090606801 : Int) * 837026627525298634726207591893367594526644384327946505255529535029474686586332291382503211948878521571882547039559211130836047232151031494140625 := rfl
  have hBridge19 : (q11EdgeS001G004082P03LogP5 * (q11EdgeS001G004082P03LogY ^ 2)) = q11EdgeS001G004082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P03LogY ^ 2) 5 q11EdgeS001G004082P03LogP5 q11EdgeS001G004082P03LogP6 q11EdgeS001G004082P03LogP5_exact hBridge19
def q11EdgeS001G004082P03LogPositive : QI := ⟨((1268155367245 : Rat) / 1099511627776), ((634077683625 : Rat) / 549755813888)⟩
theorem q11EdgeS001G004082P03LogPositive_exact : logPos q11EdgeS001G004082P03LogArgument q11EdgeS001G004082P03LogK = q11EdgeS001G004082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G004082P03LogArgument q11EdgeS001G004082P03LogK q11EdgeS001G004082P03LogDown q11EdgeS001G004082P03LogUp q11EdgeS001G004082P03LogY q11EdgeS001G004082P03LogH0 q11EdgeS001G004082P03LogP6 q11EdgeS001G004082P03LogPositive
    q11EdgeS001G004082P03LogDown_exact q11EdgeS001G004082P03LogUp_exact q11EdgeS001G004082P03LogY_exact q11EdgeS001G004082P03LogH0_exact q11EdgeS001G004082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P03LogDown = N3.frac (435528584987) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G004082P03LogUp = N3.frac (871057169975) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G004082P03LogY = N3.frac (-114227228901) (985284398875) := rfl
  have hBridge7 : q11EdgeS001G004082P03LogH0 = N3.frac (9527213286566486465466520001142956955518662679877370469875889792570661882595395481242902127943139250766231407597657035876) (9484375649462298519749099651932001408478767672624085053457680974999923331651713373086913889080677564255893230438232421875) := rfl
  have hBridge8 : q11EdgeS001G004082P03LogP6 = N3.frac (4934415243892631808484152595843565220736001825108751396727170872756121485618279773426884077764060440116167864397215260322383090606801) (837026627525298634726207591893367594526644384327946505255529535029474686586332291382503211948878521571882547039559211130836047232151031494140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (435528584987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 435528584986 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G004082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (985284398875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 985284398874 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-114227228901 : Int) * 1 < (0 : Int) * 985284398875 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114227228900 rfl
  have hBridge16 : q11EdgeS001G004082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G004082P03LogY) = N3.frac (114227228901) (985284398875) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-114227228901) (985284398875))
  have hInt18 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9484375649462298519749099651932001408478767672624085053457680974999923331651713373086913889080677564255893230438232421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9344807360485148514006793966376293740128655934522204435742923439704323362997545671665738554331743820275566948228515684604644775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-114227228901 : Int) * (9527213286566486465466520001142956955518662679877370469875889792570661882595395481242902127943139250766231407597657035876 : Int) * (9344807360485148514006793966376293740128655934522204435742923439704323362997545671665738554331743820275566948228515684604644775390625 : Int) = (-1088267172873278557846162611922451325782020357111758483272491188397018404080299827604554033350100955509791954636793000748301021052276 : Int) * 985284398875 * 9484375649462298519749099651932001408478767672624085053457680974999923331651713373086913889080677564255893230438232421875 := rfl
  have hBridge22 : (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogH0) = N3.frac (-1088267172873278557846162611922451325782020357111758483272491188397018404080299827604554033350100955509791954636793000748301021052276) (9344807360485148514006793966376293740128655934522204435742923439704323362997545671665738554331743820275566948228515684604644775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9344807360485148514006793966376293740128655934522204435742923439704323362997545671665738554331743820275566948228515684604644775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9344807360485148514006793966376293740128655934522204435742923439704323362997545671665738554331743820275566948228515684604644775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1088267172873278557846162611922451325782020357111758483272491188397018404080299827604554033350100955509791954636793000748301021052276 : Int) * (9344807360485148514006793966376293740128655934522204435742923439704323362997545671665738554331743820275566948228515684604644775390625 : Int) = (-2176534345746557115692325223844902651564040714223516966544982376794036808160599655209108066700201911019583909273586001496602042104552 : Int) * 1 * 9344807360485148514006793966376293740128655934522204435742923439704323362997545671665738554331743820275566948228515684604644775390625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogH0)) = N3.frac (-2176534345746557115692325223844902651564040714223516966544982376794036808160599655209108066700201911019583909273586001496602042104552) (9344807360485148514006793966376293740128655934522204435742923439704323362997545671665738554331743820275566948228515684604644775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (837026627525298634726207591893367594526644384327946505255529535029474686586332291382503211948878521571882547039559211130836047232151031494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (824709277543632394171069647387118013472589552383455243293851446191324221980243437505811019877807491357351015461976008184015003773311036638915538787841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114227228901 : Int) * (4934415243892631808484152595843565220736001825108751396727170872756121485618279773426884077764060440116167864397215260322383090606801 : Int) * (824709277543632394171069647387118013472589552383455243293851446191324221980243437505811019877807491357351015461976008184015003773311036638915538787841796875 : Int) = (563644579556707395855032892396436265656933872168251115012258009528453433686683423189091104737947616164348309677441035927815156344554880814355701 : Int) * 985284398875 * 837026627525298634726207591893367594526644384327946505255529535029474686586332291382503211948878521571882547039559211130836047232151031494140625 := rfl
  have hBridge32 : ((-q11EdgeS001G004082P03LogY) * q11EdgeS001G004082P03LogP6) = N3.frac (563644579556707395855032892396436265656933872168251115012258009528453433686683423189091104737947616164348309677441035927815156344554880814355701) (824709277543632394171069647387118013472589552383455243293851446191324221980243437505811019877807491357351015461976008184015003773311036638915538787841796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (985284398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-114227228901 : Int) * (-114227228901 : Int) * (970785346666470101265625 : Int) = (13047859822401449667801 : Int) * 985284398875 * 985284398875 := rfl
  have hBridge37 : (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogY) = N3.frac (13047859822401449667801) (970785346666470101265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G004082P03LogY ^ 2) = (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogY) := pow_two q11EdgeS001G004082P03LogY
  have hBridge39 : (q11EdgeS001G004082P03LogY ^ 2) = N3.frac (13047859822401449667801) (970785346666470101265625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 970785346666470101265625 - (13047859822401449667801 : Int) * 1) * (970785346666470101265625 : Int) = (957737486844068651597824 : Int) * 1 * 970785346666470101265625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G004082P03LogY ^ 2)) = N3.frac (957737486844068651597824) (970785346666470101265625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (824709277543632394171069647387118013472589552383455243293851446191324221980243437505811019877807491357351015461976008184015003773311036638915538787841796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (970785346666470101265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (813624756043000075122511160682203882721830133004850663405495551859676286922674576185658634264853849501649183143952311377152000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (957737486844068651597824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (563644579556707395855032892396436265656933872168251115012258009528453433686683423189091104737947616164348309677441035927815156344554880814355701 : Int) * 970785346666470101265625 * (813624756043000075122511160682203882721830133004850663405495551859676286922674576185658634264853849501649183143952311377152000000000000000000000000000000000 : Int) = (563644579556707395855032892396436265656933872168251115012258009528453433686683423189091104737947616164348309677441035927815156344554880814355701 : Int) * 824709277543632394171069647387118013472589552383455243293851446191324221980243437505811019877807491357351015461976008184015003773311036638915538787841796875 * (957737486844068651597824 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G004082P03LogY) * q11EdgeS001G004082P03LogP6) / ((1 : Rat) - (q11EdgeS001G004082P03LogY ^ 2))) = N3.frac (563644579556707395855032892396436265656933872168251115012258009528453433686683423189091104737947616164348309677441035927815156344554880814355701) (813624756043000075122511160682203882721830133004850663405495551859676286922674576185658634264853849501649183143952311377152000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (813624756043000075122511160682203882721830133004850663405495551859676286922674576185658634264853849501649183143952311377152000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (406812378021500037561255580341101941360915066502425331702747775929838143461337288092829317132426924750824591571976155688576000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (563644579556707395855032892396436265656933872168251115012258009528453433686683423189091104737947616164348309677441035927815156344554880814355701 : Int) * (406812378021500037561255580341101941360915066502425331702747775929838143461337288092829317132426924750824591571976155688576000000000000000000000000000000000 : Int) = (563644579556707395855032892396436265656933872168251115012258009528453433686683423189091104737947616164348309677441035927815156344554880814355701 : Int) * 1 * 813624756043000075122511160682203882721830133004850663405495551859676286922674576185658634264853849501649183143952311377152000000000000000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G004082P03LogY) * q11EdgeS001G004082P03LogP6) / ((1 : Rat) - (q11EdgeS001G004082P03LogY ^ 2)))) = N3.frac (563644579556707395855032892396436265656933872168251115012258009528453433686683423189091104737947616164348309677441035927815156344554880814355701) (406812378021500037561255580341101941360915066502425331702747775929838143461337288092829317132426924750824591571976155688576000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G004082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G004082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G004082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G004082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((871057169975 : Int) * 549755813888 - (435528584987 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G004082P03LogUp - q11EdgeS001G004082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (871057169974 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (435528584987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (871057169974 : Int) = (1 : Int) * 1099511627776 * (435528584987 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G004082P03LogUp - q11EdgeS001G004082P03LogDown) / q11EdgeS001G004082P03LogDown) = N3.frac (1) (871057169974) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (9344807360485148514006793966376293740128655934522204435742923439704323362997545671665738554331743820275566948228515684604644775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (406812378021500037561255580341101941360915066502425331702747775929838143461337288092829317132426924750824591571976155688576000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (894987231647300082634762276750424270994013146305335729746045107045643915614942033804224497691339234451814101458347542514867200000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2176534345746557115692325223844902651564040714223516966544982376794036808160599655209108066700201911019583909273586001496602042104552 : Int) * 406812378021500037561255580341101941360915066502425331702747775929838143461337288092829317132426924750824591571976155688576000000000000000000000000000000000 - (563644579556707395855032892396436265656933872168251115012258009528453433686683423189091104737947616164348309677441035927815156344554880814355701 : Int) * 9344807360485148514006793966376293740128655934522204435742923439704323362997545671665738554331743820275566948228515684604644775390625) * (894987231647300082634762276750424270994013146305335729746045107045643915614942033804224497691339234451814101458347542514867200000000000000000000000000000000 : Int) = (-208454853433750699625947479333687668693208856843836609533718060636249044125592687150652640253915099530511410691825573822628543733138485959759123419637952027 : Int) * 9344807360485148514006793966376293740128655934522204435742923439704323362997545671665738554331743820275566948228515684604644775390625 * 406812378021500037561255580341101941360915066502425331702747775929838143461337288092829317132426924750824591571976155688576000000000000000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082P03LogY) * q11EdgeS001G004082P03LogP6) / ((1 : Rat) - (q11EdgeS001G004082P03LogY ^ 2))))) = N3.frac (-208454853433750699625947479333687668693208856843836609533718060636249044125592687150652640253915099530511410691825573822628543733138485959759123419637952027) (894987231647300082634762276750424270994013146305335729746045107045643915614942033804224497691339234451814101458347542514867200000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G004082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (894987231647300082634762276750424270994013146305335729746045107045643915614942033804224497691339234451814101458347542514867200000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (894987231647300082634762276750424270994013146305335729746045107045643915614942033804224497691339234451814101458347542514867200000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-208454853433750699625947479333687668693208856843836609533718060636249044125592687150652640253915099530511410691825573822628543733138485959759123419637952027 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 894987231647300082634762276750424270994013146305335729746045107045643915614942033804224497691339234451814101458347542514867200000000000000000000000000000000) * (894987231647300082634762276750424270994013146305335729746045107045643915614942033804224497691339234451814101458347542514867200000000000000000000000000000000 : Int) = (1032260899073202718856180803633327889103414569060643849244722314668152815253141324181097434963473021959772869520815306121708563037871267293569721380362047973 : Int) * 894987231647300082634762276750424270994013146305335729746045107045643915614942033804224497691339234451814101458347542514867200000000000000000000000000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082P03LogY) * q11EdgeS001G004082P03LogP6) / ((1 : Rat) - (q11EdgeS001G004082P03LogY ^ 2))))) + ((q11EdgeS001G004082P03LogK : Rat) * L2.lo)) = N3.frac (1032260899073202718856180803633327889103414569060643849244722314668152815253141324181097434963473021959772869520815306121708563037871267293569721380362047973) (894987231647300082634762276750424270994013146305335729746045107045643915614942033804224497691339234451814101458347542514867200000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (9344807360485148514006793966376293740128655934522204435742923439704323362997545671665738554331743820275566948228515684604644775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (406812378021500037561255580341101941360915066502425331702747775929838143461337288092829317132426924750824591571976155688576000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4474936158236500413173811383752121354970065731526678648730225535228219578074710169021122488456696172259070507291737712574336000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2176534345746557115692325223844902651564040714223516966544982376794036808160599655209108066700201911019583909273586001496602042104552 : Int) * 406812378021500037561255580341101941360915066502425331702747775929838143461337288092829317132426924750824591571976155688576000000000000000000000000000000000 + (563644579556707395855032892396436265656933872168251115012258009528453433686683423189091104737947616164348309677441035927815156344554880814355701 : Int) * 9344807360485148514006793966376293740128655934522204435742923439704323362997545671665738554331743820275566948228515684604644775390625) * (4474936158236500413173811383752121354970065731526678648730225535228219578074710169021122488456696172259070507291737712574336000000000000000000000000000000000 : Int) = (-1042274267156353317379489833959627619833322686374730502480888778650975544418337460212156165959415493348322205903512206300239015875280496359215409720273934713 : Int) * 9344807360485148514006793966376293740128655934522204435742923439704323362997545671665738554331743820275566948228515684604644775390625 * 406812378021500037561255580341101941360915066502425331702747775929838143461337288092829317132426924750824591571976155688576000000000000000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082P03LogY) * q11EdgeS001G004082P03LogP6) / ((1 : Rat) - (q11EdgeS001G004082P03LogY ^ 2))))) = N3.frac (-1042274267156353317379489833959627619833322686374730502480888778650975544418337460212156165959415493348322205903512206300239015875280496359215409720273934713) (4474936158236500413173811383752121354970065731526678648730225535228219578074710169021122488456696172259070507291737712574336000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4474936158236500413173811383752121354970065731526678648730225535228219578074710169021122488456696172259070507291737712574336000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (871057169974 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4474936158236500413173811383752121354970065731526678648730225535228219578074710169021122488456696172259070507291737712574336000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1042274267156353317379489833959627619833322686374730502480888778650975544418337460212156165959415493348322205903512206300239015875280496359215409720273934713 : Int) * 871057169974 + (1 : Int) * 4474936158236500413173811383752121354970065731526678648730225535228219578074710169021122488456696172259070507291737712574336000000000000000000000000000000000) * (4474936158236500413173811383752121354970065731526678648730225535228219578074710169021122488456696172259070507291737712574336000000000000000000000000000000000 : Int) = (-1042274267151215955203399748127773261048375959303557113671774002914995769744806337427659116975342443628700937571642297596175015875280496359215409720273934713 : Int) * 4474936158236500413173811383752121354970065731526678648730225535228219578074710169021122488456696172259070507291737712574336000000000000000000000000000000000 * 871057169974 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082P03LogY) * q11EdgeS001G004082P03LogP6) / ((1 : Rat) - (q11EdgeS001G004082P03LogY ^ 2))))) + ((q11EdgeS001G004082P03LogUp - q11EdgeS001G004082P03LogDown) / q11EdgeS001G004082P03LogDown)) = N3.frac (-1042274267151215955203399748127773261048375959303557113671774002914995769744806337427659116975342443628700937571642297596175015875280496359215409720273934713) (4474936158236500413173811383752121354970065731526678648730225535228219578074710169021122488456696172259070507291737712574336000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G004082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4474936158236500413173811383752121354970065731526678648730225535228219578074710169021122488456696172259070507291737712574336000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4474936158236500413173811383752121354970065731526678648730225535228219578074710169021122488456696172259070507291737712574336000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1042274267151215955203399748127773261048375959303557113671774002914995769744806337427659116975342443628700937571642297596175015875280496359215409720273934713 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 4474936158236500413173811383752121354970065731526678648730225535228219578074710169021122488456696172259070507291737712574336000000000000000000000000000000000) * (4474936158236500413173811383752121354970065731526678648730225535228219578074710169021122488456696172259070507291737712574336000000000000000000000000000000000 : Int) = (5161304495383551137216191539023777528761088792986349422930368005070066884446324170301547698267747584160762708468475494470028658994351745332577486279726065287 : Int) * 4474936158236500413173811383752121354970065731526678648730225535228219578074710169021122488456696172259070507291737712574336000000000000000000000000000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082P03LogY) * q11EdgeS001G004082P03LogP6) / ((1 : Rat) - (q11EdgeS001G004082P03LogY ^ 2))))) + ((q11EdgeS001G004082P03LogUp - q11EdgeS001G004082P03LogDown) / q11EdgeS001G004082P03LogDown)) + ((q11EdgeS001G004082P03LogK : Rat) * L2.hi)) = N3.frac (5161304495383551137216191539023777528761088792986349422930368005070066884446324170301547698267747584160762708468475494470028658994351745332577486279726065287) (4474936158236500413173811383752121354970065731526678648730225535228219578074710169021122488456696172259070507291737712574336000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (894987231647300082634762276750424270994013146305335729746045107045643915614942033804224497691339234451814101458347542514867200000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1268155367245 : Int) * 894987231647300082634762276750424270994013146305335729746045107045643915614942033804224497691339234451814101458347542514867200000000000000000000000000000000 ≤ (1032260899073202718856180803633327889103414569060643849244722314668152815253141324181097434963473021959772869520815306121708563037871267293569721380362047973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226648584782441965737545800059223278421138682551077066087286381931813959347028624560555955134193266693676499750854827642880635892834412668665007006231298048 rfl
  have hInt115 : (1032260899073202718856180803633327889103414569060643849244722314668152815253141324181097434963473021959772869520815306121708563037871267293569721380362047973 : Int) * 1099511627776 < ((1268155367245 : Int)+1) * 894987231647300082634762276750424270994013146305335729746045107045643915614942033804224497691339234451814101458347542514867200000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 668338646864858116897216476691200992572874463754258663658758725113829956267913409243668542557145967758137601707492714871986564107165587331334992993768701951 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082P03LogY) * q11EdgeS001G004082P03LogP6) / ((1 : Rat) - (q11EdgeS001G004082P03LogY ^ 2))))) + ((q11EdgeS001G004082P03LogK : Rat) * L2.lo))) = N3.frac (1268155367245) 1099511627776 := root129_rdn_cert (1268155367245 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4474936158236500413173811383752121354970065731526678648730225535228219578074710169021122488456696172259070507291737712574336000000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1268155367250 : Int)-1) * 4474936158236500413173811383752121354970065731526678648730225535228219578074710169021122488456696172259070507291737712574336000000000000000000000000000000000 < (5161304495383551137216191539023777528761088792986349422930368005070066884446324170301547698267747584160762708468475494470028658994351745332577486279726065287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2516230670935679264203928121716196220607146932400954003358674989024882233810894307462944177277635311913659632817422003928446700528882421071912511085018611711 rfl
  have hInt119 : (5161304495383551137216191539023777528761088792986349422930368005070066884446324170301547698267747584160762708468475494470028658994351745332577486279726065287 : Int) * 1099511627776 ≤ (1268155367250 : Int) * 4474936158236500413173811383752121354970065731526678648730225535228219578074710169021122488456696172259070507291737712574336000000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1958705487300821148969883262035925134362918799125724645371550546203337344263815861558178311179060860345410874474315708645889299471117578928087488914981388288 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082P03LogY) * q11EdgeS001G004082P03LogP6) / ((1 : Rat) - (q11EdgeS001G004082P03LogY ^ 2))))) + ((q11EdgeS001G004082P03LogUp - q11EdgeS001G004082P03LogDown) / q11EdgeS001G004082P03LogDown)) + ((q11EdgeS001G004082P03LogK : Rat) * L2.hi))) = N3.frac (1268155367250) 1099511627776 := root129_rup_cert (1268155367250 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G004082P03LogPositive.lo = N3.frac (1268155367245) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G004082P03LogPositive.hi = N3.frac (634077683625) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1268155367245 : Int) * 1099511627776 = (1268155367245 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082P03LogY) * q11EdgeS001G004082P03LogP6) / ((1 : Rat) - (q11EdgeS001G004082P03LogY ^ 2))))) + ((q11EdgeS001G004082P03LogK : Rat) * L2.lo))) = q11EdgeS001G004082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1268155367250 : Int) * 549755813888 = (634077683625 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G004082P03LogY * q11EdgeS001G004082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082P03LogY) * q11EdgeS001G004082P03LogP6) / ((1 : Rat) - (q11EdgeS001G004082P03LogY ^ 2))))) + ((q11EdgeS001G004082P03LogUp - q11EdgeS001G004082P03LogDown) / q11EdgeS001G004082P03LogDown)) + ((q11EdgeS001G004082P03LogK : Rat) * L2.hi))) = q11EdgeS001G004082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G004082P03LogValue : QI := ⟨((1268155367245 : Rat) / 1099511627776), ((634077683625 : Rat) / 549755813888)⟩
theorem q11EdgeS001G004082P03LogValue_exact : logI q11EdgeS001G004082P03LogArgument = q11EdgeS001G004082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G004082P03LogArgument q11EdgeS001G004082P03LogK q11EdgeS001G004082P03LogPositive q11EdgeS001G004082P03LogValue q11EdgeS001G004082P03LogK_exact q11EdgeS001G004082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P03LogArgument = N3.frac (19386478477511149052690280650484090752481) (6117755309983217505926237510603626562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6117755309983217505926237510603626562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6117755309983217505926237510603626562499 rfl
  have hInt7 : (0 : Int) * 6117755309983217505926237510603626562500 < (19386478477511149052690280650484090752481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19386478477511149052690280650484090752480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G004082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082P03LogPositive.lo = N3.frac (1268155367245) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G004082P03LogPositive.hi = N3.frac (634077683625) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G004082P03LogValue.lo = N3.frac (1268155367245) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G004082P03LogValue.hi = N3.frac (634077683625) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1268155367245 : Int) * 1099511627776 = (1268155367245 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G004082P03LogPositive.lo = q11EdgeS001G004082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (634077683625 : Int) * 549755813888 = (634077683625 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G004082P03LogPositive.hi = q11EdgeS001G004082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G004082P03AtanMagnitude : Rat := ((46367089697706526853 : Rat) / 2036211465625000000)
def q11EdgeS001G004082P03AtanReduced : Rat := ((2036211465625000000 : Rat) / 46367089697706526853)
def q11EdgeS001G004082P03AtanRatio : Rat := ((2036211465625000000 : Rat) / 46367089697706526853)
def q11EdgeS001G004082P03AtanDown : Rat := ((12071267561 : Rat) / 274877906944)
def q11EdgeS001G004082P03AtanUp : Rat := ((48285070245 : Rat) / 1099511627776)
def q11EdgeS001G004082P03AtanIndex : Nat := 0
theorem q11EdgeS001G004082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G004082P03AtanArgument = q11EdgeS001G004082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G004082P03AtanArgument = N3.frac (46367089697706526853) (2036211465625000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2036211465625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2036211465624999999 rfl
  have hInt5 : (0 : Int) * 2036211465625000000 ≤ (46367089697706526853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46367089697706526853 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G004082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G004082P03AtanMagnitude = N3.frac (46367089697706526853) (2036211465625000000) := rfl
  have hInt8 : (2036211465625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2036211465625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (46367089697706526853 : Int) * 2036211465625000000 = (46367089697706526853 : Int) * 2036211465625000000 := rfl
  have hBridge11 : q11EdgeS001G004082P03AtanArgument = q11EdgeS001G004082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G004082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G004082P03AtanMagnitude = q11EdgeS001G004082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G004082P03AtanMagnitude = N3.frac (46367089697706526853) (2036211465625000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2036211465625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2036211465624999999 rfl
  have hInt5 : (1 : Int) * 2036211465625000000 < (46367089697706526853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44330878232081526852 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G004082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2036211465625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46367089697706526853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (46367089697706526853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2036211465625000000 * (46367089697706526853 : Int) = (2036211465625000000 : Int) * 1 * (46367089697706526853 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G004082P03AtanMagnitude) = N3.frac (2036211465625000000) (46367089697706526853) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G004082P03AtanReduced = N3.frac (2036211465625000000) (46367089697706526853) := rfl
  have hInt14 : (46367089697706526853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (46367089697706526853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2036211465625000000 : Int) * 46367089697706526853 = (2036211465625000000 : Int) * 46367089697706526853 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G004082P03AtanMagnitude) = q11EdgeS001G004082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G004082P03AtanIndex_exact : atIdx q11EdgeS001G004082P03AtanReduced = q11EdgeS001G004082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G004082P03AtanReduced = N3.frac (2036211465625000000) (46367089697706526853) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (46367089697706526853 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46367089697706526852 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2036211465625000000 : Int) * 8 < (1 : Int) * 46367089697706526853 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077397972706526852 rfl
  have hBridge13 : q11EdgeS001G004082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G004082P03AtanIndex]
theorem q11EdgeS001G004082P03AtanRatio_exact : (q11EdgeS001G004082P03AtanReduced - (q11EdgeS001G004082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G004082P03AtanReduced * ((q11EdgeS001G004082P03AtanIndex : Rat) / 4)) = q11EdgeS001G004082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G004082P03AtanReduced = N3.frac (2036211465625000000) (46367089697706526853) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G004082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G004082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G004082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G004082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (46367089697706526853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46367089697706526853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2036211465625000000 : Int) * 1 - (0 : Int) * 46367089697706526853) * (46367089697706526853 : Int) = (2036211465625000000 : Int) * 46367089697706526853 * 1 := rfl
  have hBridge16 : (q11EdgeS001G004082P03AtanReduced - ((q11EdgeS001G004082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (2036211465625000000) (46367089697706526853) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (46367089697706526853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2036211465625000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 46367089697706526853 * 1 := rfl
  have hBridge22 : (q11EdgeS001G004082P03AtanReduced * ((q11EdgeS001G004082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G004082P03AtanReduced * ((q11EdgeS001G004082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (46367089697706526853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46367089697706526853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2036211465625000000 : Int) * 1 * (46367089697706526853 : Int) = (2036211465625000000 : Int) * 46367089697706526853 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082P03AtanReduced - ((q11EdgeS001G004082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082P03AtanReduced * ((q11EdgeS001G004082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2036211465625000000) (46367089697706526853) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G004082P03AtanRatio = N3.frac (2036211465625000000) (46367089697706526853) := rfl
  have hInt35 : (46367089697706526853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (46367089697706526853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2036211465625000000 : Int) * 46367089697706526853 = (2036211465625000000 : Int) * 46367089697706526853 := rfl
  have hBridge38 : ((q11EdgeS001G004082P03AtanReduced - ((q11EdgeS001G004082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082P03AtanReduced * ((q11EdgeS001G004082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G004082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G004082P03AtanDown_exact : rdn q11EdgeS001G004082P03AtanRatio = q11EdgeS001G004082P03AtanDown := by
  have hBridge1 : q11EdgeS001G004082P03AtanRatio = N3.frac (2036211465625000000) (46367089697706526853) := rfl
  have hInt2 : 0 < (46367089697706526853 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (48285070244 : Int) * 46367089697706526853 ≤ (2036211465625000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1890044405622737868 rfl
  have hInt4 : (2036211465625000000 : Int) * 1099511627776 < ((48285070244 : Int)+1) * 46367089697706526853 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44477045292083788984 rfl
  have hBridge5 : (rdn q11EdgeS001G004082P03AtanRatio) = N3.frac (48285070244) 1099511627776 := root129_rdn_cert (48285070244 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082P03AtanDown = N3.frac (12071267561) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48285070244 : Int) * 274877906944 = (12071267561 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G004082P03AtanRatio) = q11EdgeS001G004082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G004082P03AtanUp_exact : rup q11EdgeS001G004082P03AtanRatio = q11EdgeS001G004082P03AtanUp := by
  have hBridge1 : q11EdgeS001G004082P03AtanRatio = N3.frac (2036211465625000000) (46367089697706526853) := rfl
  have hInt2 : 0 < (46367089697706526853 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((48285070245 : Int)-1) * 46367089697706526853 < (2036211465625000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1890044405622737867 rfl
  have hInt4 : (2036211465625000000 : Int) * 1099511627776 ≤ (48285070245 : Int) * 46367089697706526853 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44477045292083788985 rfl
  have hBridge5 : (rup q11EdgeS001G004082P03AtanRatio) = N3.frac (48285070245) 1099511627776 := root129_rup_cert (48285070245 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082P03AtanUp = N3.frac (48285070245) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48285070245 : Int) * 1099511627776 = (48285070245 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G004082P03AtanRatio) = q11EdgeS001G004082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G004082P03AtanH0 : Rat := ((8527517929191172591909364199357625323818061459238120132377400747871785262244592874506681585463604583707121275844950613 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G004082P03AtanH1 : Rat := ((37600925746447626585886097570022932840407649069018165675219108706183820980763905042768873390587 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G004082P03AtanH2 : Rat := ((298520720552610612465223637145669782268359137675899925563138909844158133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G004082P03AtanH3 : Rat := ((564343657692262890572075620506652579355940351775 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G004082P03AtanH4 : Rat := ((829825061480294299612007 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G004082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082P03AtanP1 : Rat := ((145715500529250888721 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G004082P03AtanP2 : Rat := ((21233007094490116030956254211968325015841 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G004082P03AtanP3 : Rat := ((3093978256514762377486997992358077153003214764835625653229361 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G004082P03AtanP4 : Rat := ((450840590274667599160594752296581961466295040755042518332426849249205472900937281 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G004082P03AtanP5 : Rat := ((65694462270776109619853700976880755061936773887795424686869912241351444964360414505513637963131307601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G004082P03AtanP6 : Rat := ((9572701451786128742168251727419156372242773466418611185586947548168170672154789273363442061011692699306604279848072468321 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G004082P03AtanH6_exact : hsum (-q11EdgeS001G004082P03AtanDown ^ 2) 6 0 = q11EdgeS001G004082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G004082P03AtanDown = N3.frac (12071267561) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12071267561 : Int) * (12071267561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (145715500529250888721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanDown) = N3.frac (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P03AtanDown ^ 2) = (q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanDown) := pow_two q11EdgeS001G004082P03AtanDown
  have hBridge8 : (q11EdgeS001G004082P03AtanDown ^ 2) = N3.frac (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P03AtanDown ^ 2)) = N3.frac (-145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G004082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G004082P03AtanH5_exact : hsum (-q11EdgeS001G004082P03AtanDown ^ 2) 5 1 = q11EdgeS001G004082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G004082P03AtanDown = N3.frac (12071267561) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12071267561 : Int) * (12071267561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (145715500529250888721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanDown) = N3.frac (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P03AtanDown ^ 2) = (q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanDown) := pow_two q11EdgeS001G004082P03AtanDown
  have hBridge8 : (q11EdgeS001G004082P03AtanDown ^ 2) = N3.frac (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P03AtanDown ^ 2)) = N3.frac (-145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-145715500529250888721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P03AtanDown ^ 2)) * q11EdgeS001G004082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082P03AtanDown ^ 2)) * q11EdgeS001G004082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082P03AtanDown ^ 2)) * q11EdgeS001G004082P03AtanH6)) = q11EdgeS001G004082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P03AtanDown ^ 2) 5 0 q11EdgeS001G004082P03AtanH6 q11EdgeS001G004082P03AtanH5 q11EdgeS001G004082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_345330abe5b7d27b : q11EdgeS001G004082P03AtanH4 = N3.frac (829825061480294299612007) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G004082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P03AtanH4_exact : hsum (-q11EdgeS001G004082P03AtanDown ^ 2) 4 2 = q11EdgeS001G004082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G004082P03AtanDown = N3.frac (12071267561) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12071267561 : Int) * (12071267561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (145715500529250888721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanDown) = N3.frac (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P03AtanDown ^ 2) = (q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanDown) := pow_two q11EdgeS001G004082P03AtanDown
  have hBridge8 : (q11EdgeS001G004082P03AtanDown ^ 2) = N3.frac (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P03AtanDown ^ 2)) = N3.frac (-145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P03AtanH4 = N3.frac (829825061480294299612007) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_345330abe5b7d27b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-145715500529250888721 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-145715500529250888721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P03AtanDown ^ 2)) * q11EdgeS001G004082P03AtanH5) = N3.frac (-145715500529250888721) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-145715500529250888721 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829825061480294299612007 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082P03AtanDown ^ 2)) * q11EdgeS001G004082P03AtanH5)) = N3.frac (829825061480294299612007) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829825061480294299612007 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829825061480294299612007 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082P03AtanDown ^ 2)) * q11EdgeS001G004082P03AtanH5)) = q11EdgeS001G004082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P03AtanDown ^ 2) 4 1 q11EdgeS001G004082P03AtanH5 q11EdgeS001G004082P03AtanH4 q11EdgeS001G004082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d8e375d09c2e6f29 : q11EdgeS001G004082P03AtanH3 = N3.frac (564343657692262890572075620506652579355940351775) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G004082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P03AtanH3_exact : hsum (-q11EdgeS001G004082P03AtanDown ^ 2) 3 3 = q11EdgeS001G004082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G004082P03AtanDown = N3.frac (12071267561) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12071267561 : Int) * (12071267561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (145715500529250888721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanDown) = N3.frac (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P03AtanDown ^ 2) = (q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanDown) := pow_two q11EdgeS001G004082P03AtanDown
  have hBridge8 : (q11EdgeS001G004082P03AtanDown ^ 2) = N3.frac (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P03AtanDown ^ 2)) = N3.frac (-145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P03AtanH3 = N3.frac (564343657692262890572075620506652579355940351775) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d8e375d09c2e6f29
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P03AtanH4 = N3.frac (829825061480294299612007) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_345330abe5b7d27b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-145715500529250888721 : Int) * (829825061480294299612007 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-120918374185317475286517627906784950232473047 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P03AtanDown ^ 2)) * q11EdgeS001G004082P03AtanH4) = N3.frac (-120918374185317475286517627906784950232473047) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-120918374185317475286517627906784950232473047 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564343657692262890572075620506652579355940351775 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082P03AtanDown ^ 2)) * q11EdgeS001G004082P03AtanH4)) = N3.frac (564343657692262890572075620506652579355940351775) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564343657692262890572075620506652579355940351775 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564343657692262890572075620506652579355940351775 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082P03AtanDown ^ 2)) * q11EdgeS001G004082P03AtanH4)) = q11EdgeS001G004082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P03AtanDown ^ 2) 3 2 q11EdgeS001G004082P03AtanH4 q11EdgeS001G004082P03AtanH3 q11EdgeS001G004082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_039a366349fae3bc : q11EdgeS001G004082P03AtanH2 = N3.frac (298520720552610612465223637145669782268359137675899925563138909844158133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G004082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P03AtanH2_exact : hsum (-q11EdgeS001G004082P03AtanDown ^ 2) 2 4 = q11EdgeS001G004082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G004082P03AtanDown = N3.frac (12071267561) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12071267561 : Int) * (12071267561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (145715500529250888721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanDown) = N3.frac (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P03AtanDown ^ 2) = (q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanDown) := pow_two q11EdgeS001G004082P03AtanDown
  have hBridge8 : (q11EdgeS001G004082P03AtanDown ^ 2) = N3.frac (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P03AtanDown ^ 2)) = N3.frac (-145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P03AtanH2 = N3.frac (298520720552610612465223637145669782268359137675899925563138909844158133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_039a366349fae3bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P03AtanH3 = N3.frac (564343657692262890572075620506652579355940351775) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d8e375d09c2e6f29
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-145715500529250888721 : Int) * (564343657692262890572075620506652579355940351775 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-82233618551136315608845227840776528185903936245988421467584119829775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P03AtanDown ^ 2)) * q11EdgeS001G004082P03AtanH3) = N3.frac (-82233618551136315608845227840776528185903936245988421467584119829775) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-82233618551136315608845227840776528185903936245988421467584119829775 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298520720552610612465223637145669782268359137675899925563138909844158133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082P03AtanDown ^ 2)) * q11EdgeS001G004082P03AtanH3)) = N3.frac (298520720552610612465223637145669782268359137675899925563138909844158133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298520720552610612465223637145669782268359137675899925563138909844158133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298520720552610612465223637145669782268359137675899925563138909844158133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082P03AtanDown ^ 2)) * q11EdgeS001G004082P03AtanH3)) = q11EdgeS001G004082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P03AtanDown ^ 2) 2 3 q11EdgeS001G004082P03AtanH3 q11EdgeS001G004082P03AtanH2 q11EdgeS001G004082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_01322def6454e5ef : q11EdgeS001G004082P03AtanH1 = N3.frac (37600925746447626585886097570022932840407649069018165675219108706183820980763905042768873390587) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G004082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P03AtanH1_exact : hsum (-q11EdgeS001G004082P03AtanDown ^ 2) 1 5 = q11EdgeS001G004082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G004082P03AtanDown = N3.frac (12071267561) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12071267561 : Int) * (12071267561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (145715500529250888721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanDown) = N3.frac (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P03AtanDown ^ 2) = (q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanDown) := pow_two q11EdgeS001G004082P03AtanDown
  have hBridge8 : (q11EdgeS001G004082P03AtanDown ^ 2) = N3.frac (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P03AtanDown ^ 2)) = N3.frac (-145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P03AtanH1 = N3.frac (37600925746447626585886097570022932840407649069018165675219108706183820980763905042768873390587) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_01322def6454e5ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P03AtanH2 = N3.frac (298520720552610612465223637145669782268359137675899925563138909844158133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_039a366349fae3bc
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-145715500529250888721 : Int) * (298520720552610612465223637145669782268359137675899925563138909844158133 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-43499096213676288354778751782375575823486845928336236536766797885145438862557287500310117893 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P03AtanDown ^ 2)) * q11EdgeS001G004082P03AtanH2) = N3.frac (-43499096213676288354778751782375575823486845928336236536766797885145438862557287500310117893) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-43499096213676288354778751782375575823486845928336236536766797885145438862557287500310117893 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37600925746447626585886097570022932840407649069018165675219108706183820980763905042768873390587 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082P03AtanDown ^ 2)) * q11EdgeS001G004082P03AtanH2)) = N3.frac (37600925746447626585886097570022932840407649069018165675219108706183820980763905042768873390587) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37600925746447626585886097570022932840407649069018165675219108706183820980763905042768873390587 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37600925746447626585886097570022932840407649069018165675219108706183820980763905042768873390587 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082P03AtanDown ^ 2)) * q11EdgeS001G004082P03AtanH2)) = q11EdgeS001G004082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P03AtanDown ^ 2) 1 4 q11EdgeS001G004082P03AtanH2 q11EdgeS001G004082P03AtanH1 q11EdgeS001G004082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_75e95e98f37fd735 : q11EdgeS001G004082P03AtanH0 = N3.frac (8527517929191172591909364199357625323818061459238120132377400747871785262244592874506681585463604583707121275844950613) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G004082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P03AtanH0_exact : hsum (-q11EdgeS001G004082P03AtanDown ^ 2) 0 6 = q11EdgeS001G004082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G004082P03AtanDown = N3.frac (12071267561) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12071267561 : Int) * (12071267561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (145715500529250888721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanDown) = N3.frac (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P03AtanDown ^ 2) = (q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanDown) := pow_two q11EdgeS001G004082P03AtanDown
  have hBridge8 : (q11EdgeS001G004082P03AtanDown ^ 2) = N3.frac (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P03AtanDown ^ 2)) = N3.frac (-145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P03AtanH0 = N3.frac (8527517929191172591909364199357625323818061459238120132377400747871785262244592874506681585463604583707121275844950613) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_75e95e98f37fd735
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P03AtanH1 = N3.frac (37600925746447626585886097570022932840407649069018165675219108706183820980763905042768873390587) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_01322def6454e5ef
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-145715500529250888721 : Int) * (37600925746447626585886097570022932840407649069018165675219108706183820980763905042768873390587 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-5479037715506812499815422329726040844519576522053161650151542485178858895271798527720450359909959755064098305869227 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P03AtanDown ^ 2)) * q11EdgeS001G004082P03AtanH1) = N3.frac (-5479037715506812499815422329726040844519576522053161650151542485178858895271798527720450359909959755064098305869227) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-5479037715506812499815422329726040844519576522053161650151542485178858895271798527720450359909959755064098305869227 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8527517929191172591909364199357625323818061459238120132377400747871785262244592874506681585463604583707121275844950613 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082P03AtanDown ^ 2)) * q11EdgeS001G004082P03AtanH1)) = N3.frac (8527517929191172591909364199357625323818061459238120132377400747871785262244592874506681585463604583707121275844950613) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8527517929191172591909364199357625323818061459238120132377400747871785262244592874506681585463604583707121275844950613 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8527517929191172591909364199357625323818061459238120132377400747871785262244592874506681585463604583707121275844950613 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082P03AtanDown ^ 2)) * q11EdgeS001G004082P03AtanH1)) = q11EdgeS001G004082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P03AtanDown ^ 2) 0 5 q11EdgeS001G004082P03AtanH1 q11EdgeS001G004082P03AtanH0 q11EdgeS001G004082P03AtanH1_exact hBridge33
theorem q11EdgeS001G004082P03AtanP0_exact : (q11EdgeS001G004082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G004082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G004082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_82c0d3902e561b33 : q11EdgeS001G004082P03AtanP1 = N3.frac (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G004082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P03AtanP1_exact : (q11EdgeS001G004082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G004082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G004082P03AtanP1 = N3.frac (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_82c0d3902e561b33
  have hBridge2 : q11EdgeS001G004082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082P03AtanDown = N3.frac (12071267561) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12071267561 : Int) * (12071267561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (145715500529250888721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanDown) = N3.frac (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P03AtanDown ^ 2) = (q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanDown) := pow_two q11EdgeS001G004082P03AtanDown
  have hBridge10 : (q11EdgeS001G004082P03AtanDown ^ 2) = N3.frac (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (145715500529250888721 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (145715500529250888721 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P03AtanP0 * (q11EdgeS001G004082P03AtanDown ^ 2)) = N3.frac (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (145715500529250888721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (145715500529250888721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P03AtanP0 * (q11EdgeS001G004082P03AtanDown ^ 2)) = q11EdgeS001G004082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P03AtanDown ^ 2) 0 q11EdgeS001G004082P03AtanP0 q11EdgeS001G004082P03AtanP1 q11EdgeS001G004082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a51afb79e614373f : q11EdgeS001G004082P03AtanP2 = N3.frac (21233007094490116030956254211968325015841) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G004082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P03AtanP2_exact : (q11EdgeS001G004082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G004082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G004082P03AtanP2 = N3.frac (21233007094490116030956254211968325015841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a51afb79e614373f
  have hBridge2 : q11EdgeS001G004082P03AtanP1 = N3.frac (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_82c0d3902e561b33
  have hBridge3 : q11EdgeS001G004082P03AtanDown = N3.frac (12071267561) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12071267561 : Int) * (12071267561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (145715500529250888721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanDown) = N3.frac (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P03AtanDown ^ 2) = (q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanDown) := pow_two q11EdgeS001G004082P03AtanDown
  have hBridge10 : (q11EdgeS001G004082P03AtanDown ^ 2) = N3.frac (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (145715500529250888721 : Int) * (145715500529250888721 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (21233007094490116030956254211968325015841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P03AtanP1 * (q11EdgeS001G004082P03AtanDown ^ 2)) = N3.frac (21233007094490116030956254211968325015841) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21233007094490116030956254211968325015841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (21233007094490116030956254211968325015841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P03AtanP1 * (q11EdgeS001G004082P03AtanDown ^ 2)) = q11EdgeS001G004082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P03AtanDown ^ 2) 1 q11EdgeS001G004082P03AtanP1 q11EdgeS001G004082P03AtanP2 q11EdgeS001G004082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_144733bad9edca77 : q11EdgeS001G004082P03AtanP3 = N3.frac (3093978256514762377486997992358077153003214764835625653229361) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G004082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P03AtanP3_exact : (q11EdgeS001G004082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G004082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G004082P03AtanP3 = N3.frac (3093978256514762377486997992358077153003214764835625653229361) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_144733bad9edca77
  have hBridge2 : q11EdgeS001G004082P03AtanP2 = N3.frac (21233007094490116030956254211968325015841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a51afb79e614373f
  have hBridge3 : q11EdgeS001G004082P03AtanDown = N3.frac (12071267561) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12071267561 : Int) * (12071267561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (145715500529250888721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanDown) = N3.frac (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P03AtanDown ^ 2) = (q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanDown) := pow_two q11EdgeS001G004082P03AtanDown
  have hBridge10 : (q11EdgeS001G004082P03AtanDown ^ 2) = N3.frac (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21233007094490116030956254211968325015841 : Int) * (145715500529250888721 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (3093978256514762377486997992358077153003214764835625653229361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P03AtanP2 * (q11EdgeS001G004082P03AtanDown ^ 2)) = N3.frac (3093978256514762377486997992358077153003214764835625653229361) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3093978256514762377486997992358077153003214764835625653229361 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (3093978256514762377486997992358077153003214764835625653229361 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P03AtanP2 * (q11EdgeS001G004082P03AtanDown ^ 2)) = q11EdgeS001G004082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P03AtanDown ^ 2) 2 q11EdgeS001G004082P03AtanP2 q11EdgeS001G004082P03AtanP3 q11EdgeS001G004082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b8fcc6d02b126ee0 : q11EdgeS001G004082P03AtanP4 = N3.frac (450840590274667599160594752296581961466295040755042518332426849249205472900937281) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G004082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P03AtanP4_exact : (q11EdgeS001G004082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G004082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G004082P03AtanP4 = N3.frac (450840590274667599160594752296581961466295040755042518332426849249205472900937281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b8fcc6d02b126ee0
  have hBridge2 : q11EdgeS001G004082P03AtanP3 = N3.frac (3093978256514762377486997992358077153003214764835625653229361) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_144733bad9edca77
  have hBridge3 : q11EdgeS001G004082P03AtanDown = N3.frac (12071267561) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12071267561 : Int) * (12071267561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (145715500529250888721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanDown) = N3.frac (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P03AtanDown ^ 2) = (q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanDown) := pow_two q11EdgeS001G004082P03AtanDown
  have hBridge10 : (q11EdgeS001G004082P03AtanDown ^ 2) = N3.frac (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3093978256514762377486997992358077153003214764835625653229361 : Int) * (145715500529250888721 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (450840590274667599160594752296581961466295040755042518332426849249205472900937281 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P03AtanP3 * (q11EdgeS001G004082P03AtanDown ^ 2)) = N3.frac (450840590274667599160594752296581961466295040755042518332426849249205472900937281) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (450840590274667599160594752296581961466295040755042518332426849249205472900937281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (450840590274667599160594752296581961466295040755042518332426849249205472900937281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P03AtanP3 * (q11EdgeS001G004082P03AtanDown ^ 2)) = q11EdgeS001G004082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P03AtanDown ^ 2) 3 q11EdgeS001G004082P03AtanP3 q11EdgeS001G004082P03AtanP4 q11EdgeS001G004082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f4839e1a69fbaf66 : q11EdgeS001G004082P03AtanP5 = N3.frac (65694462270776109619853700976880755061936773887795424686869912241351444964360414505513637963131307601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G004082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P03AtanP5_exact : (q11EdgeS001G004082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G004082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G004082P03AtanP5 = N3.frac (65694462270776109619853700976880755061936773887795424686869912241351444964360414505513637963131307601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f4839e1a69fbaf66
  have hBridge2 : q11EdgeS001G004082P03AtanP4 = N3.frac (450840590274667599160594752296581961466295040755042518332426849249205472900937281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b8fcc6d02b126ee0
  have hBridge3 : q11EdgeS001G004082P03AtanDown = N3.frac (12071267561) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12071267561 : Int) * (12071267561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (145715500529250888721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanDown) = N3.frac (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P03AtanDown ^ 2) = (q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanDown) := pow_two q11EdgeS001G004082P03AtanDown
  have hBridge10 : (q11EdgeS001G004082P03AtanDown ^ 2) = N3.frac (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (450840590274667599160594752296581961466295040755042518332426849249205472900937281 : Int) * (145715500529250888721 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (65694462270776109619853700976880755061936773887795424686869912241351444964360414505513637963131307601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P03AtanP4 * (q11EdgeS001G004082P03AtanDown ^ 2)) = N3.frac (65694462270776109619853700976880755061936773887795424686869912241351444964360414505513637963131307601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65694462270776109619853700976880755061936773887795424686869912241351444964360414505513637963131307601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (65694462270776109619853700976880755061936773887795424686869912241351444964360414505513637963131307601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P03AtanP4 * (q11EdgeS001G004082P03AtanDown ^ 2)) = q11EdgeS001G004082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P03AtanDown ^ 2) 4 q11EdgeS001G004082P03AtanP4 q11EdgeS001G004082P03AtanP5 q11EdgeS001G004082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_134b5d655b895f33 : q11EdgeS001G004082P03AtanP6 = N3.frac (9572701451786128742168251727419156372242773466418611185586947548168170672154789273363442061011692699306604279848072468321) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G004082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P03AtanP6_exact : (q11EdgeS001G004082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G004082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G004082P03AtanP6 = N3.frac (9572701451786128742168251727419156372242773466418611185586947548168170672154789273363442061011692699306604279848072468321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_134b5d655b895f33
  have hBridge2 : q11EdgeS001G004082P03AtanP5 = N3.frac (65694462270776109619853700976880755061936773887795424686869912241351444964360414505513637963131307601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f4839e1a69fbaf66
  have hBridge3 : q11EdgeS001G004082P03AtanDown = N3.frac (12071267561) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12071267561 : Int) * (12071267561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (145715500529250888721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanDown) = N3.frac (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P03AtanDown ^ 2) = (q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanDown) := pow_two q11EdgeS001G004082P03AtanDown
  have hBridge10 : (q11EdgeS001G004082P03AtanDown ^ 2) = N3.frac (145715500529250888721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65694462270776109619853700976880755061936773887795424686869912241351444964360414505513637963131307601 : Int) * (145715500529250888721 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (9572701451786128742168251727419156372242773466418611185586947548168170672154789273363442061011692699306604279848072468321 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P03AtanP5 * (q11EdgeS001G004082P03AtanDown ^ 2)) = N3.frac (9572701451786128742168251727419156372242773466418611185586947548168170672154789273363442061011692699306604279848072468321) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9572701451786128742168251727419156372242773466418611185586947548168170672154789273363442061011692699306604279848072468321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (9572701451786128742168251727419156372242773466418611185586947548168170672154789273363442061011692699306604279848072468321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P03AtanP5 * (q11EdgeS001G004082P03AtanDown ^ 2)) = q11EdgeS001G004082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P03AtanDown ^ 2) 5 q11EdgeS001G004082P03AtanP5 q11EdgeS001G004082P03AtanP6 q11EdgeS001G004082P03AtanP5_exact hBridge19
def q11EdgeS001G004082P03AtanSeries : QI := ⟨((101111031322875081677962866999052766521011588867582238641843967996857582426286840519622533774258137740204580370075319775712456821099787346205495326546159 : Rat) / (45045 * 2 ^ 494)), ((101111031324970471300253844898838265808375834056829804851789804368105877966845693745190586979387906320042430112705593269284281754349871721426573871146769 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G004082P03AtanShifted : QI := ⟨((101111031322875081677962866999052766521011588867582238641843967996857582426286840519622533774258137740204580370075319775712456821099787346205495326546159 : Rat) / (45045 * 2 ^ 494)), ((101111031324970471300253844898838265808375834056829804851789804368105877966845693745190586979387906320042430112705593269284281754349871721426573871146769 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G004082P03AtanPositive : QI := ⟨((67097730570974009971771669448950390683876953947449373623240970309724627540102270879266816946958913657183662871350459150930672324394860614508312044153438873718634008563 : Rat) / (859165191650390625 * 2 ^ 494)), ((67097730571013976357304248866551523227877410382408499218481124198361437181763658830884000375789879419242519027840439153388441613757480466636102490273935289110328291341 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS001G004082P03AtanValue : QI := ⟨((1678854759779 : Rat) / 1099511627776), ((1678854759781 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f3d5a3d03a6ca8e6 : q11EdgeS001G004082P03AtanSeries.lo = N3.frac (101111031322875081677962866999052766521011588867582238641843967996857582426286840519622533774258137740204580370075319775712456821099787346205495326546159) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G004082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_230cb616cfb8940a : q11EdgeS001G004082P03AtanSeries.hi = N3.frac (101111031324970471300253844898838265808375834056829804851789804368105877966845693745190586979387906320042430112705593269284281754349871721426573871146769) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G004082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P03AtanSeries_exact : atser q11EdgeS001G004082P03AtanRatio = q11EdgeS001G004082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G004082P03AtanRatio q11EdgeS001G004082P03AtanDown q11EdgeS001G004082P03AtanUp q11EdgeS001G004082P03AtanH0 q11EdgeS001G004082P03AtanP6 q11EdgeS001G004082P03AtanSeries
    q11EdgeS001G004082P03AtanDown_exact q11EdgeS001G004082P03AtanUp_exact q11EdgeS001G004082P03AtanH0_exact q11EdgeS001G004082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P03AtanDown = N3.frac (12071267561) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G004082P03AtanUp = N3.frac (48285070245) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G004082P03AtanH0 = N3.frac (8527517929191172591909364199357625323818061459238120132377400747871785262244592874506681585463604583707121275844950613) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_75e95e98f37fd735
  have hBridge7 : q11EdgeS001G004082P03AtanP6 = N3.frac (9572701451786128742168251727419156372242773466418611185586947548168170672154789273363442061011692699306604279848072468321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_134b5d655b895f33
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (12071267561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12071267561 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G004082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (12071267561 : Int) * (8527517929191172591909364199357625323818061459238120132377400747871785262244592874506681585463604583707121275844950613 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (102937950554491296676267799111840439609397085958805443328588343457281821223291032013684249300362859157434682181800085200353964893 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanH0) = N3.frac (102937950554491296676267799111840439609397085958805443328588343457281821223291032013684249300362859157434682181800085200353964893) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12071267561 : Int) * (9572701451786128742168251727419156372242773466418611185586947548168170672154789273363442061011692699306604279848072468321 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (115554640506083501395105349881277076566240632161850504051247470683210923607493673726342879514393428922840339436393803195220487435081 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanP6) = N3.frac (115554640506083501395105349881277076566240632161850504051247470683210923607493673726342879514393428922840339436393803195220487435081) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (115554640506083501395105349881277076566240632161850504051247470683210923607493673726342879514393428922840339436393803195220487435081 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (115554640506083501395105349881277076566240632161850504051247470683210923607493673726342879514393428922840339436393803195220487435081 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanP6) / (13 : Rat)) = N3.frac (115554640506083501395105349881277076566240632161850504051247470683210923607493673726342879514393428922840339436393803195220487435081) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((102937950554491296676267799111840439609397085958805443328588343457281821223291032013684249300362859157434682181800085200353964893 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (115554640506083501395105349881277076566240632161850504051247470683210923607493673726342879514393428922840339436393803195220487435081 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (101111031322875081677962866999052766521011588867582238641843967996857582426286840519622533774258137740204580370075319775712456821099787346205495326546159 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanH0) - ((q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanP6) / (13 : Rat))) = N3.frac (101111031322875081677962866999052766521011588867582238641843967996857582426286840519622533774258137740204580370075319775712456821099787346205495326546159) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((102937950554491296676267799111840439609397085958805443328588343457281821223291032013684249300362859157434682181800085200353964893 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (115554640506083501395105349881277076566240632161850504051247470683210923607493673726342879514393428922840339436393803195220487435081 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (101111031322875082478756525706211431189091663544832379245891548878481575501431812354274234374189296663760735404821782210996009115308843489083473251657489 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanH0) + ((q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanP6) / (13 : Rat))) = N3.frac (101111031322875082478756525706211431189091663544832379245891548878481575501431812354274234374189296663760735404821782210996009115308843489083473251657489) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((48285070245 : Int) * 274877906944 - (12071267561 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G004082P03AtanUp - q11EdgeS001G004082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((101111031322875082478756525706211431189091663544832379245891548878481575501431812354274234374189296663760735404821782210996009115308843489083473251657489 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (101111031324970471300253844898838265808375834056829804851789804368105877966845693745190586979387906320042430112705593269284281754349871721426573871146769 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanH0) + ((q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G004082P03AtanUp - q11EdgeS001G004082P03AtanDown)) = N3.frac (101111031324970471300253844898838265808375834056829804851789804368105877966845693745190586979387906320042430112705593269284281754349871721426573871146769) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G004082P03AtanSeries.lo = N3.frac (101111031322875081677962866999052766521011588867582238641843967996857582426286840519622533774258137740204580370075319775712456821099787346205495326546159) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f3d5a3d03a6ca8e6
  have hBridge52 : q11EdgeS001G004082P03AtanSeries.hi = N3.frac (101111031324970471300253844898838265808375834056829804851789804368105877966845693745190586979387906320042430112705593269284281754349871721426573871146769) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_230cb616cfb8940a
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (101111031322875081677962866999052766521011588867582238641843967996857582426286840519622533774258137740204580370075319775712456821099787346205495326546159 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (101111031322875081677962866999052766521011588867582238641843967996857582426286840519622533774258137740204580370075319775712456821099787346205495326546159 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanH0) - ((q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanP6) / (13 : Rat))) = q11EdgeS001G004082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (101111031324970471300253844898838265808375834056829804851789804368105877966845693745190586979387906320042430112705593269284281754349871721426573871146769 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (101111031324970471300253844898838265808375834056829804851789804368105877966845693745190586979387906320042430112705593269284281754349871721426573871146769 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanH0) + ((q11EdgeS001G004082P03AtanDown * q11EdgeS001G004082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G004082P03AtanUp - q11EdgeS001G004082P03AtanDown)) = q11EdgeS001G004082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b2ab3a3d27965944 : q11EdgeS001G004082P03AtanShifted.lo = N3.frac (101111031322875081677962866999052766521011588867582238641843967996857582426286840519622533774258137740204580370075319775712456821099787346205495326546159) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G004082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd9cbecd78b6c3ef : q11EdgeS001G004082P03AtanShifted.hi = N3.frac (101111031324970471300253844898838265808375834056829804851789804368105877966845693745190586979387906320042430112705593269284281754349871721426573871146769) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G004082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P03AtanShifted_exact : atanS q11EdgeS001G004082P03AtanReduced = q11EdgeS001G004082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G004082P03AtanReduced q11EdgeS001G004082P03AtanRatio q11EdgeS001G004082P03AtanIndex q11EdgeS001G004082P03AtanSeries q11EdgeS001G004082P03AtanShifted
    q11EdgeS001G004082P03AtanIndex_exact q11EdgeS001G004082P03AtanRatio_exact q11EdgeS001G004082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P03AtanSeries.lo = N3.frac (101111031322875081677962866999052766521011588867582238641843967996857582426286840519622533774258137740204580370075319775712456821099787346205495326546159) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f3d5a3d03a6ca8e6
  have hBridge5 : q11EdgeS001G004082P03AtanSeries.hi = N3.frac (101111031324970471300253844898838265808375834056829804851789804368105877966845693745190586979387906320042430112705593269284281754349871721426573871146769) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_230cb616cfb8940a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (101111031322875081677962866999052766521011588867582238641843967996857582426286840519622533774258137740204580370075319775712456821099787346205495326546159 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (101111031322875081677962866999052766521011588867582238641843967996857582426286840519622533774258137740204580370075319775712456821099787346205495326546159 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G004082P03AtanSeries.lo) = N3.frac (101111031322875081677962866999052766521011588867582238641843967996857582426286840519622533774258137740204580370075319775712456821099787346205495326546159) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (101111031324970471300253844898838265808375834056829804851789804368105877966845693745190586979387906320042430112705593269284281754349871721426573871146769 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (101111031324970471300253844898838265808375834056829804851789804368105877966845693745190586979387906320042430112705593269284281754349871721426573871146769 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G004082P03AtanSeries.hi) = N3.frac (101111031324970471300253844898838265808375834056829804851789804368105877966845693745190586979387906320042430112705593269284281754349871721426573871146769) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G004082P03AtanShifted.lo = N3.frac (101111031322875081677962866999052766521011588867582238641843967996857582426286840519622533774258137740204580370075319775712456821099787346205495326546159) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b2ab3a3d27965944
  have hBridge17 : q11EdgeS001G004082P03AtanShifted.hi = N3.frac (101111031324970471300253844898838265808375834056829804851789804368105877966845693745190586979387906320042430112705593269284281754349871721426573871146769) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bd9cbecd78b6c3ef
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (101111031322875081677962866999052766521011588867582238641843967996857582426286840519622533774258137740204580370075319775712456821099787346205495326546159 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (101111031322875081677962866999052766521011588867582238641843967996857582426286840519622533774258137740204580370075319775712456821099787346205495326546159 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G004082P03AtanSeries.lo) = q11EdgeS001G004082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (101111031324970471300253844898838265808375834056829804851789804368105877966845693745190586979387906320042430112705593269284281754349871721426573871146769 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (101111031324970471300253844898838265808375834056829804851789804368105877966845693745190586979387906320042430112705593269284281754349871721426573871146769 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G004082P03AtanSeries.hi) = q11EdgeS001G004082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G004082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e5746094f31a733c : q11EdgeS001G004082P03AtanPositive.lo = N3.frac (67097730570974009971771669448950390683876953947449373623240970309724627540102270879266816946958913657183662871350459150930672324394860614508312044153438873718634008563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G004082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e3190ca23e34f460 : q11EdgeS001G004082P03AtanPositive.hi = N3.frac (67097730571013976357304248866551523227877410382408499218481124198361437181763658830884000375789879419242519027840439153388441613757480466636102490273935289110328291341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G004082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P03AtanPositive_exact : atanP q11EdgeS001G004082P03AtanMagnitude = q11EdgeS001G004082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G004082P03AtanMagnitude q11EdgeS001G004082P03AtanReduced q11EdgeS001G004082P03AtanShifted q11EdgeS001G004082P03AtanPositive
    q11EdgeS001G004082P03AtanReduced_exact q11EdgeS001G004082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P03AtanMagnitude = N3.frac (46367089697706526853) (2036211465625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2036211465625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2036211465624999999 rfl
  have hInt7 : (1 : Int) * 2036211465625000000 < (46367089697706526853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44330878232081526852 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G004082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G004082P03AtanShifted.lo = N3.frac (101111031322875081677962866999052766521011588867582238641843967996857582426286840519622533774258137740204580370075319775712456821099787346205495326546159) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b2ab3a3d27965944
  have hBridge24 : q11EdgeS001G004082P03AtanShifted.hi = N3.frac (101111031324970471300253844898838265808375834056829804851789804368105877966845693745190586979387906320042430112705593269284281754349871721426573871146769) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bd9cbecd78b6c3ef
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (101111031324970471300253844898838265808375834056829804851789804368105877966845693745190586979387906320042430112705593269284281754349871721426573871146769 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67097730570974009971771669448950390683876953947449373623240970309724627540102270879266816946958913657183662871350459150930672324394860614508312044153438873718634008563 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082P03AtanShifted.hi) = N3.frac (67097730570974009971771669448950390683876953947449373623240970309724627540102270879266816946958913657183662871350459150930672324394860614508312044153438873718634008563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (101111031322875081677962866999052766521011588867582238641843967996857582426286840519622533774258137740204580370075319775712456821099787346205495326546159 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67097730571013976357304248866551523227877410382408499218481124198361437181763658830884000375789879419242519027840439153388441613757480466636102490273935289110328291341 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082P03AtanShifted.lo) = N3.frac (67097730571013976357304248866551523227877410382408499218481124198361437181763658830884000375789879419242519027840439153388441613757480466636102490273935289110328291341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G004082P03AtanPositive.lo = N3.frac (67097730570974009971771669448950390683876953947449373623240970309724627540102270879266816946958913657183662871350459150930672324394860614508312044153438873718634008563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e5746094f31a733c
  have hBridge46 : q11EdgeS001G004082P03AtanPositive.hi = N3.frac (67097730571013976357304248866551523227877410382408499218481124198361437181763658830884000375789879419242519027840439153388441613757480466636102490273935289110328291341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e3190ca23e34f460
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (67097730570974009971771669448950390683876953947449373623240970309724627540102270879266816946958913657183662871350459150930672324394860614508312044153438873718634008563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67097730570974009971771669448950390683876953947449373623240970309724627540102270879266816946958913657183662871350459150930672324394860614508312044153438873718634008563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082P03AtanShifted.hi) = q11EdgeS001G004082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (67097730571013976357304248866551523227877410382408499218481124198361437181763658830884000375789879419242519027840439153388441613757480466636102490273935289110328291341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67097730571013976357304248866551523227877410382408499218481124198361437181763658830884000375789879419242519027840439153388441613757480466636102490273935289110328291341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082P03AtanShifted.lo) = q11EdgeS001G004082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G004082P03AtanValue_exact : atanI q11EdgeS001G004082P03AtanArgument = q11EdgeS001G004082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G004082P03AtanArgument q11EdgeS001G004082P03AtanMagnitude q11EdgeS001G004082P03AtanPositive q11EdgeS001G004082P03AtanValue
    q11EdgeS001G004082P03AtanMagnitude_exact q11EdgeS001G004082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P03AtanArgument = N3.frac (46367089697706526853) (2036211465625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2036211465625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2036211465624999999 rfl
  have hInt7 : (0 : Int) * 2036211465625000000 ≤ (46367089697706526853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46367089697706526853 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G004082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082P03AtanPositive.lo = N3.frac (67097730570974009971771669448950390683876953947449373623240970309724627540102270879266816946958913657183662871350459150930672324394860614508312044153438873718634008563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e5746094f31a733c
  have hBridge10 : q11EdgeS001G004082P03AtanPositive.hi = N3.frac (67097730571013976357304248866551523227877410382408499218481124198361437181763658830884000375789879419242519027840439153388441613757480466636102490273935289110328291341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e3190ca23e34f460
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1678854759779 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (67097730570974009971771669448950390683876953947449373623240970309724627540102270879266816946958913657183662871350459150930672324394860614508312044153438873718634008563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20939009488570872394274302436513206780181333038592774984302676214124774242783356877540744295027986795116088676428351551833727990122528056912296488091384978296052645888 rfl
  have hInt13 : (67097730570974009971771669448950390683876953947449373623240970309724627540102270879266816946958913657183662871350459150930672324394860614508312044153438873718634008563 : Int) * 1099511627776 < ((1678854759779 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23004479089236587000283212318497160795582918004014607981463175425351747624446750109434002083876699405163412608685323863267976405025453446719528817508615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS001G004082P03AtanPositive.lo) = N3.frac (1678854759779) 1099511627776 := root129_rdn_cert (1678854759779 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1678854759781 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (67097730571013976357304248866551523227877410382408499218481124198361437181763658830884000375789879419242519027840439153388441613757480466636102490273935289110328291341 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20939026524012985126332096236572636893299137244111911750331623349212184065596933336874211711580534333773486527345068181688938735893837133448709106986226466087675887615 rfl
  have hInt17 : (67097730571013976357304248866551523227877410382408499218481124198361437181763658830884000375789879419242519027840439153388441613757480466636102490273935289110328291341 : Int) * 1099511627776 ≤ (1678854759781 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23004462053794474268225418518437730682465113798495471215434228290264337801633173650100534667324151866506014757768607233412765659254144370183116198613773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS001G004082P03AtanPositive.hi) = N3.frac (1678854759781) 1099511627776 := root129_rup_cert (1678854759781 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G004082P03AtanValue.lo = N3.frac (1678854759779) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G004082P03AtanValue.hi = N3.frac (1678854759781) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1678854759779 : Int) * 1099511627776 = (1678854759779 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G004082P03AtanPositive.lo) = q11EdgeS001G004082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1678854759781 : Int) * 1099511627776 = (1678854759781 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G004082P03AtanPositive.hi) = q11EdgeS001G004082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G004082P03 : EV := ⟨⟨((-696620717339 : Rat) / 1099511627776), ((-696620717333 : Rat) / 1099511627776)⟩, ⟨((1268155367245 : Rat) / 2199023255552), ((634077683625 : Rat) / 1099511627776)⟩, ⟨((1678854759779 : Rat) / 1099511627776), ((1678854759781 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G004082P03AtU_exact : edge q11EdgeS001G004082P03U q11EdgeS001G004082Y = q11EdgeS001G004082P03 := by
  refine q11Edge082_exact q11EdgeS001G004082P03U q11EdgeS001G004082Y q11EdgeS001G004082P03LogArgument q11EdgeS001G004082P03AtanArgument q11EdgeS001G004082P03LogValue q11EdgeS001G004082P03AtanValue q11EdgeS001G004082P03
    q11EdgeS001G004082P03LogArgument_exact q11EdgeS001G004082P03AtanArgument_exact q11EdgeS001G004082P03LogValue_exact q11EdgeS001G004082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P03U = N3.frac (139101269093119580559) (78216080891228611250) := rfl
  have hBridge5 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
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
  have hInt17 : 0 < (78216080891228611250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78216080891228611249 rfl
  have hInt18 : (0 : Int) * 78216080891228611250 ≤ (139101269093119580559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139101269093119580559 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G004082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62572864712982889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62572864712982888 rfl
  have hInt22 : (0 : Int) * 62572864712982889 ≤ (4886907517500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4886907517500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G004082P03LogValue.lo = N3.frac (1268155367245) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G004082P03LogValue.hi = N3.frac (634077683625) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1268155367245 : Int) * (2199023255552 : Int) = (1268155367245 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P03LogValue.lo) = N3.frac (1268155367245) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (634077683625 : Int) * (1099511627776 : Int) = (634077683625 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P03LogValue.hi) = N3.frac (634077683625) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G004082P03AtanValue.lo = N3.frac (1678854759779) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G004082P03AtanValue.hi = N3.frac (1678854759781) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1268155367245 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-930867888307 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P03LogValue.lo) - (1 : Rat)) = N3.frac (-930867888307) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78216080891228611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171998980837948118312062812160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (139101269093119580559 : Int) * (-930867888307 : Int) * (171998980837948118312062812160000 : Int) = (-129484904621535988897989900623613 : Int) * 78216080891228611250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P03LogValue.lo) - (1 : Rat))) = N3.frac (-129484904621535988897989900623613) (171998980837948118312062812160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2149987260474351478900785152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4886907517500000 : Int) * (1678854759779 : Int) * (2149987260474351478900785152 : Int) = (256387748323582866832265625 : Int) * 62572864712982889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G004082Y * q11EdgeS001G004082P03AtanValue.lo) = N3.frac (256387748323582866832265625) (2149987260474351478900785152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171998980837948118312062812160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2149987260474351478900785152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171998980837948118312062812160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-129484904621535988897989900623613 : Int) * 2149987260474351478900785152 + (256387748323582866832265625 : Int) * 171998980837948118312062812160000) * (171998980837948118312062812160000 : Int) = (-108973884755649359551408650623613 : Int) * 171998980837948118312062812160000 * 2149987260474351478900785152 := rfl
  have hBridge57 : ((q11EdgeS001G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P03AtanValue.lo)) = N3.frac (-108973884755649359551408650623613) (171998980837948118312062812160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((634077683625 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-465433944151 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P03LogValue.hi) - (1 : Rat)) = N3.frac (-465433944151) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78216080891228611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (85999490418974059156031406080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (139101269093119580559 : Int) * (-465433944151 : Int) * (85999490418974059156031406080000 : Int) = (-64742452310420241276262151360409 : Int) * 78216080891228611250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P03LogValue.hi) - (1 : Rat))) = N3.frac (-64742452310420241276262151360409) (85999490418974059156031406080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149987260474351478900785152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4886907517500000 : Int) * (1678854759781 : Int) * (2149987260474351478900785152 : Int) = (256387748323888298552109375 : Int) * 62572864712982889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G004082Y * q11EdgeS001G004082P03AtanValue.hi) = N3.frac (256387748323888298552109375) (2149987260474351478900785152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (85999490418974059156031406080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149987260474351478900785152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (85999490418974059156031406080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-64742452310420241276262151360409 : Int) * 2149987260474351478900785152 + (256387748323888298552109375 : Int) * 85999490418974059156031406080000) * (85999490418974059156031406080000 : Int) = (-54486942377464709334177776360409 : Int) * 85999490418974059156031406080000 * 2149987260474351478900785152 := rfl
  have hBridge77 : ((q11EdgeS001G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P03AtanValue.hi)) = N3.frac (-54486942377464709334177776360409) (85999490418974059156031406080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171998980837948118312062812160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-696620717339 : Int) * 171998980837948118312062812160000 ≤ (-108973884755649359551408650623613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150074159153219462788404909965312 rfl
  have hInt80 : (-108973884755649359551408650623613 : Int) * 1099511627776 < ((-696620717339 : Int)+1) * 171998980837948118312062812160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21924821684728655523657902194687 rfl
  have hBridge81 : (rdn ((q11EdgeS001G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P03AtanValue.lo))) = N3.frac (-696620717339) 1099511627776 := root129_rdn_cert (-696620717339 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (85999490418974059156031406080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-696620717333 : Int)-1) * 85999490418974059156031406080000 < (-54486942377464709334177776360409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40831313595840699484856559599615 rfl
  have hInt84 : (-54486942377464709334177776360409 : Int) * 1099511627776 ≤ (-696620717333 : Int) * 85999490418974059156031406080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45168176823133359671174846480384 rfl
  have hBridge85 : (rup ((q11EdgeS001G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P03AtanValue.hi))) = N3.frac (-696620717333) 1099511627776 := root129_rup_cert (-696620717333 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G004082P03.g.lo = N3.frac (-696620717339) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-696620717339 : Int) * 1099511627776 = (-696620717339 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P03AtanValue.lo))) = q11EdgeS001G004082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G004082P03.g.hi = N3.frac (-696620717333) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-696620717333 : Int) * 1099511627776 = (-696620717333 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G004082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P03AtanValue.hi))) = q11EdgeS001G004082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G004082P03.l.lo = N3.frac (1268155367245) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1268155367245 : Int) * 2199023255552 = (1268155367245 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P03LogValue.lo) = q11EdgeS001G004082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G004082P03.l.hi = N3.frac (634077683625) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (634077683625 : Int) * 1099511627776 = (634077683625 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P03LogValue.hi) = q11EdgeS001G004082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G004082P03.a.lo = N3.frac (1678854759779) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1678854759779 : Int) * 1099511627776 = (1678854759779 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G004082P03AtanValue.lo = q11EdgeS001G004082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G004082P03.a.hi = N3.frac (1678854759781) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1678854759781 : Int) * 1099511627776 = (1678854759781 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G004082P03AtanValue.hi = q11EdgeS001G004082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G004082P03_exact : edge (q11EdgeS001G004082X - pinnedEdge 3) q11EdgeS001G004082Y = q11EdgeS001G004082P03 := by
  rw [q11EdgeS001G004082P03U_exact]
  exact q11EdgeS001G004082P03AtU_exact

end Li2Lean.P0.Q11Data
end
