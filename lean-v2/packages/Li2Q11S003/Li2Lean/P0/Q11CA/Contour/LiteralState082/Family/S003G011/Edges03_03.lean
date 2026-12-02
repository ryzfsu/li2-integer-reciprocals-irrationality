/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G011.Coordinates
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
def q11EdgeS003G011082P03U : Rat := ((8652985342453088559 : Rat) / 4941193363063611250)
def q11EdgeS003G011082P03LogArgument : Rat := ((76369053207762114186469195160796696481 : Rat) / 24415391851183880741628313891126562500)
def q11EdgeS003G011082P03AtanArgument : Rat := ((8652985342453088559 : Rat) / 1222660161718750000)
theorem q11EdgeS003G011082P03U_exact : q11EdgeS003G011082X - pinnedEdge 3 = q11EdgeS003G011082P03U := by
  have hBridge1 : q11EdgeS003G011082X = N3.frac (46964924777471382361) (19764773452254445000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4941193363063611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46964924777471382361 : Int) * 32 - (20 : Int) * 19764773452254445000) * (4941193363063611250 : Int) = (8652985342453088559 : Int) * 19764773452254445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G011082X - pinnedEdge 3) = N3.frac (8652985342453088559) (4941193363063611250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G011082P03U = N3.frac (8652985342453088559) (4941193363063611250) := rfl
  have hInt9 : (4941193363063611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4941193363063611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8652985342453088559 : Int) * 4941193363063611250 = (8652985342453088559 : Int) * 4941193363063611250 := rfl
  have hBridge12 : (q11EdgeS003G011082X - pinnedEdge 3) = q11EdgeS003G011082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G011082P03LogArgument_exact : q11EdgeS003G011082P03U ^ 2 + q11EdgeS003G011082Y ^ 2 = q11EdgeS003G011082P03LogArgument := by
  have hBridge1 : q11EdgeS003G011082P03U = N3.frac (8652985342453088559) (4941193363063611250) := rfl
  have hInt2 : (4941193363063611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4941193363063611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24415391851183880741628313891126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8652985342453088559 : Int) * (8652985342453088559 : Int) * (24415391851183880741628313891126562500 : Int) = (74874155336707994283515093598296696481 : Int) * 4941193363063611250 * 4941193363063611250 := rfl
  have hBridge6 : (q11EdgeS003G011082P03U * q11EdgeS003G011082P03U) = N3.frac (74874155336707994283515093598296696481) (24415391851183880741628313891126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P03U ^ 2) = (q11EdgeS003G011082P03U * q11EdgeS003G011082P03U) := pow_two q11EdgeS003G011082P03U
  have hBridge8 : (q11EdgeS003G011082P03U ^ 2) = N3.frac (74874155336707994283515093598296696481) (24415391851183880741628313891126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
  have hInt10 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15625850784757683674642120890321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (978128129375000 : Int) * (978128129375000 : Int) * (15625850784757683674642120890321 : Int) = (956734637474636737890625000000 : Int) * 3952954690450889 * 3952954690450889 := rfl
  have hBridge14 : (q11EdgeS003G011082Y * q11EdgeS003G011082Y) = N3.frac (956734637474636737890625000000) (15625850784757683674642120890321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G011082Y ^ 2) = (q11EdgeS003G011082Y * q11EdgeS003G011082Y) := pow_two q11EdgeS003G011082Y
  have hBridge16 : (q11EdgeS003G011082Y ^ 2) = N3.frac (956734637474636737890625000000) (15625850784757683674642120890321) := hBridge15.trans hBridge14
  have hInt17 : (24415391851183880741628313891126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15625850784757683674642120890321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24415391851183880741628313891126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((74874155336707994283515093598296696481 : Int) * 15625850784757683674642120890321 + (956734637474636737890625000000 : Int) * 24415391851183880741628313891126562500) * (24415391851183880741628313891126562500 : Int) = (76369053207762114186469195160796696481 : Int) * 24415391851183880741628313891126562500 * 15625850784757683674642120890321 := rfl
  have hBridge21 : ((q11EdgeS003G011082P03U ^ 2) + (q11EdgeS003G011082Y ^ 2)) = N3.frac (76369053207762114186469195160796696481) (24415391851183880741628313891126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G011082P03LogArgument = N3.frac (76369053207762114186469195160796696481) (24415391851183880741628313891126562500) := rfl
  have hInt23 : (24415391851183880741628313891126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24415391851183880741628313891126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76369053207762114186469195160796696481 : Int) * 24415391851183880741628313891126562500 = (76369053207762114186469195160796696481 : Int) * 24415391851183880741628313891126562500 := rfl
  have hBridge26 : ((q11EdgeS003G011082P03U ^ 2) + (q11EdgeS003G011082Y ^ 2)) = q11EdgeS003G011082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G011082P03AtanArgument_exact : q11EdgeS003G011082P03U / q11EdgeS003G011082Y = q11EdgeS003G011082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G011082P03U = N3.frac (8652985342453088559) (4941193363063611250) := rfl
  have hBridge2 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
  have hInt3 : (4941193363063611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1222660161718750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (978128129375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8652985342453088559 : Int) * 3952954690450889 * (1222660161718750000 : Int) = (8652985342453088559 : Int) * 4941193363063611250 * (978128129375000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G011082P03U / q11EdgeS003G011082Y) = N3.frac (8652985342453088559) (1222660161718750000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G011082P03AtanArgument = N3.frac (8652985342453088559) (1222660161718750000) := rfl
  have hInt10 : (1222660161718750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1222660161718750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8652985342453088559 : Int) * 1222660161718750000 = (8652985342453088559 : Int) * 1222660161718750000 := rfl
  have hBridge13 : (q11EdgeS003G011082P03U / q11EdgeS003G011082Y) = q11EdgeS003G011082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G011082P03LogK : Int := 2
def q11EdgeS003G011082P03LogDown : Rat := ((859792283039 : Rat) / 1099511627776)
def q11EdgeS003G011082P03LogUp : Rat := ((26868508845 : Rat) / 34359738368)
def q11EdgeS003G011082P03LogY : Rat := ((-239719344737 : Rat) / 1959303910815)
theorem q11EdgeS003G011082P03LogK_exact : logRed q11EdgeS003G011082P03LogArgument = q11EdgeS003G011082P03LogK := by
  have hBridge1 : q11EdgeS003G011082P03LogArgument = N3.frac (76369053207762114186469195160796696481) (24415391851183880741628313891126562500) := rfl
  have hInt2 : (24415391851183880741628313891126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2514133608873994625368850828412488079 : Int) * 76369053207762114186469195160796696481 + (7863973861972281742656948034235618236 : Int) * 24415391851183880741628313891126562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G011082P03LogArgument.num = (76369053207762114186469195160796696481 : Int) ∧ q11EdgeS003G011082P03LogArgument.den = (24415391851183880741628313891126562500 : Nat) := N3.canonical hInt2 (-2514133608873994625368850828412488079) (7863973861972281742656948034235618236) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 125 ≤ 76369053207762114186469195160796696481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (76369053207762114186469195160796696481 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 76369053207762114186469195160796696481 = 125 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 124 ≤ 24415391851183880741628313891126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24415391851183880741628313891126562500 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24415391851183880741628313891126562500 = 124 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (24415391851183880741628313891126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48830783702367761483256627782253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76369053207762114186469195160796696481 : Int) * 1 * (48830783702367761483256627782253125000 : Int) = (76369053207762114186469195160796696481 : Int) * 24415391851183880741628313891126562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G011082P03LogArgument / pow2z (1 : Int)) = N3.frac (76369053207762114186469195160796696481) (48830783702367761483256627782253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (48830783702367761483256627782253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48830783702367761483256627782253124999 rfl
  have hInt41 : (4 : Int) * 48830783702367761483256627782253125000 < (76369053207762114186469195160796696481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33784024813815296626381074353377589442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G011082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (125 : Int) - 124 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G011082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G011082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 76369053207762114186469195160796696481 : Int) - (Nat.log2 24415391851183880741628313891126562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G011082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G011082P03LogDown_exact : rdn (q11EdgeS003G011082P03LogArgument / pow2z q11EdgeS003G011082P03LogK) = q11EdgeS003G011082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G011082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G011082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G011082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P03LogArgument = N3.frac (76369053207762114186469195160796696481) (24415391851183880741628313891126562500) := rfl
  have hInt10 : (24415391851183880741628313891126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (97661567404735522966513255564506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76369053207762114186469195160796696481 : Int) * 1 * (97661567404735522966513255564506250000 : Int) = (76369053207762114186469195160796696481 : Int) * 24415391851183880741628313891126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P03LogArgument / pow2z q11EdgeS003G011082P03LogK) = N3.frac (76369053207762114186469195160796696481) (97661567404735522966513255564506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (97661567404735522966513255564506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (859792283039 : Int) * 97661567404735522966513255564506250000 ≤ (76369053207762114186469195160796696481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93735055985876818064898386543227306256 rfl
  have hInt18 : (76369053207762114186469195160796696481 : Int) * 1099511627776 < ((859792283039 : Int)+1) * 97661567404735522966513255564506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3926511418858704901614869021278943743 rfl
  have hBridge19 : (rdn (q11EdgeS003G011082P03LogArgument / pow2z q11EdgeS003G011082P03LogK)) = N3.frac (859792283039) 1099511627776 := root129_rdn_cert (859792283039 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G011082P03LogDown = N3.frac (859792283039) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (859792283039 : Int) * 1099511627776 = (859792283039 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G011082P03LogArgument / pow2z q11EdgeS003G011082P03LogK)) = q11EdgeS003G011082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G011082P03LogUp_exact : rup (q11EdgeS003G011082P03LogArgument / pow2z q11EdgeS003G011082P03LogK) = q11EdgeS003G011082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G011082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G011082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G011082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P03LogArgument = N3.frac (76369053207762114186469195160796696481) (24415391851183880741628313891126562500) := rfl
  have hInt10 : (24415391851183880741628313891126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (97661567404735522966513255564506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76369053207762114186469195160796696481 : Int) * 1 * (97661567404735522966513255564506250000 : Int) = (76369053207762114186469195160796696481 : Int) * 24415391851183880741628313891126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P03LogArgument / pow2z q11EdgeS003G011082P03LogK) = N3.frac (76369053207762114186469195160796696481) (97661567404735522966513255564506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (97661567404735522966513255564506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((859792283040 : Int)-1) * 97661567404735522966513255564506250000 < (76369053207762114186469195160796696481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93735055985876818064898386543227306255 rfl
  have hInt18 : (76369053207762114186469195160796696481 : Int) * 1099511627776 ≤ (859792283040 : Int) * 97661567404735522966513255564506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3926511418858704901614869021278943744 rfl
  have hBridge19 : (rup (q11EdgeS003G011082P03LogArgument / pow2z q11EdgeS003G011082P03LogK)) = N3.frac (859792283040) 1099511627776 := root129_rup_cert (859792283040 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G011082P03LogUp = N3.frac (26868508845) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (859792283040 : Int) * 34359738368 = (26868508845 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G011082P03LogArgument / pow2z q11EdgeS003G011082P03LogK)) = q11EdgeS003G011082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G011082P03LogY_exact : logCoordinate q11EdgeS003G011082P03LogDown = q11EdgeS003G011082P03LogY := by
  have hBridge1 : q11EdgeS003G011082P03LogDown = N3.frac (859792283039) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((859792283039 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-239719344737 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G011082P03LogDown - (1 : Rat)) = N3.frac (-239719344737) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((859792283039 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1959303910815 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G011082P03LogDown + (1 : Rat)) = N3.frac (1959303910815) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-239719344737 : Int) * 1099511627776 * (1959303910815 : Int) = (-239719344737 : Int) * 1099511627776 * (1959303910815 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G011082P03LogDown - (1 : Rat)) / (q11EdgeS003G011082P03LogDown + (1 : Rat))) = N3.frac (-239719344737) (1959303910815) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G011082P03LogDown = ((q11EdgeS003G011082P03LogDown - (1 : Rat)) / (q11EdgeS003G011082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G011082P03LogDown = N3.frac (-239719344737) (1959303910815) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G011082P03LogY = N3.frac (-239719344737) (1959303910815) := rfl
  have hInt23 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-239719344737 : Int) * 1959303910815 = (-239719344737 : Int) * 1959303910815 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G011082P03LogDown = q11EdgeS003G011082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G011082P03LogH0 : Rat := ((64519352356976919270351369994251148095765589914774042948688514421662007181081053928057651937932103571788475588986693027667868 : Rat) / 64196119764488948232515166266799652003011012532256024034621094046103417290017253669337676850113722406701907539181019267578125)
def q11EdgeS003G011082P03LogH1 : Rat := ((5624824566179023722266767552010313839724746934483920138031465929673199234247605577644654449009255247 : Rat) / 16722652607137573488035979425712197613244753062112322882719957116414350574620135165050449543092578125)
def q11EdgeS003G011082P03LogH2 : Rat := ((880652739868515843779428203736608835481338460329890878608654642722270501088 : Rat) / 4356137275039730672724288718914440209056013848137644684921103928136229578125)
def q11EdgeS003G011082P03LogH3 : Rat := ((164016794899606810712713891757079115485265889139127 : Rat) / 1134744134485652742904116140198327602130116648498125)
def q11EdgeS003G011082P03LogH4 : Rat := ((4749419804717190895555444 : Rat) / 42227589964284488213606475)
def q11EdgeS003G011082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G011082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G011082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G011082P03LogP1 : Rat := ((57465364241136649599169 : Rat) / 3838871814934953473964225)
def q11EdgeS003G011082P03LogP2 : Rat := ((3302268087366506744060285144944411048365490561 : Rat) / 14736936811501983674079430392186072754936579850625)
def q11EdgeS003G011082P03LogP3 : Rat := ((189766038462397974121694462535923633828176081619058348558772702943809 : Rat) / 56573211364152346399016736609278444273454725300488892011962388677093890625)
def q11EdgeS003G011082P03LogP4 : Rat := ((10904974520839246618295440069981867348429068590749147197933408122475856519629819206180094721 : Rat) / 217177306586202253091376356178080488483698091715744453022337105407978578891170586559096747312890625)
def q11EdgeS003G011082P03LogP5 : Rat := ((626658332880341912325595799058768548070404769202033267874121698886609213354072541821403991560930719472251102886849 : Rat) / 833715841097259067954742419049346129909233928990337974475598623975369055714509787913476322728749641645479318690662587890625)
def q11EdgeS003G011082P03LogP6 : Rat := ((36011149353712307270412862475810543186341018764066945576288970966515524537719040379090062359973817784070718761063206290194215094611428481 : Rat) / 3200528244053056190560259453365745589547809539879089137338909946216683818908753703947823776528285878464816158728582940612739122627761721699462890625)
theorem q11EdgeS003G011082P03LogH6_exact : hsum (q11EdgeS003G011082P03LogY ^ 2) 6 0 = q11EdgeS003G011082P03LogH6 := by
  have hBridge1 : q11EdgeS003G011082P03LogY = N3.frac (-239719344737) (1959303910815) := rfl
  have hInt2 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-239719344737 : Int) * (-239719344737 : Int) * (3838871814934953473964225 : Int) = (57465364241136649599169 : Int) * 1959303910815 * 1959303910815 := rfl
  have hBridge6 : (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogY) = N3.frac (57465364241136649599169) (3838871814934953473964225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P03LogY ^ 2) = (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogY) := pow_two q11EdgeS003G011082P03LogY
  have hBridge8 : (q11EdgeS003G011082P03LogY ^ 2) = N3.frac (57465364241136649599169) (3838871814934953473964225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G011082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G011082P03LogH5_exact : hsum (q11EdgeS003G011082P03LogY ^ 2) 5 1 = q11EdgeS003G011082P03LogH5 := by
  have hBridge1 : q11EdgeS003G011082P03LogY = N3.frac (-239719344737) (1959303910815) := rfl
  have hInt2 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-239719344737 : Int) * (-239719344737 : Int) * (3838871814934953473964225 : Int) = (57465364241136649599169 : Int) * 1959303910815 * 1959303910815 := rfl
  have hBridge6 : (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogY) = N3.frac (57465364241136649599169) (3838871814934953473964225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P03LogY ^ 2) = (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogY) := pow_two q11EdgeS003G011082P03LogY
  have hBridge8 : (q11EdgeS003G011082P03LogY ^ 2) = N3.frac (57465364241136649599169) (3838871814934953473964225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57465364241136649599169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3838871814934953473964225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G011082P03LogY ^ 2) * q11EdgeS003G011082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G011082P03LogY ^ 2) * q11EdgeS003G011082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G011082P03LogY ^ 2) * q11EdgeS003G011082P03LogH6)) = q11EdgeS003G011082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P03LogY ^ 2) 5 0 q11EdgeS003G011082P03LogH6 q11EdgeS003G011082P03LogH5 q11EdgeS003G011082P03LogH6_exact hBridge32
theorem q11EdgeS003G011082P03LogH4_exact : hsum (q11EdgeS003G011082P03LogY ^ 2) 4 2 = q11EdgeS003G011082P03LogH4 := by
  have hBridge1 : q11EdgeS003G011082P03LogY = N3.frac (-239719344737) (1959303910815) := rfl
  have hInt2 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-239719344737 : Int) * (-239719344737 : Int) * (3838871814934953473964225 : Int) = (57465364241136649599169 : Int) * 1959303910815 * 1959303910815 := rfl
  have hBridge6 : (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogY) = N3.frac (57465364241136649599169) (3838871814934953473964225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P03LogY ^ 2) = (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogY) := pow_two q11EdgeS003G011082P03LogY
  have hBridge8 : (q11EdgeS003G011082P03LogY ^ 2) = N3.frac (57465364241136649599169) (3838871814934953473964225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P03LogH4 = N3.frac (4749419804717190895555444) (42227589964284488213606475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42227589964284488213606475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57465364241136649599169 : Int) * (1 : Int) * (42227589964284488213606475 : Int) = (57465364241136649599169 : Int) * 3838871814934953473964225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G011082P03LogY ^ 2) * q11EdgeS003G011082P03LogH5) = N3.frac (57465364241136649599169) (42227589964284488213606475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42227589964284488213606475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42227589964284488213606475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42227589964284488213606475 + (57465364241136649599169 : Int) * 9) * (42227589964284488213606475 : Int) = (4749419804717190895555444 : Int) * 9 * 42227589964284488213606475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G011082P03LogY ^ 2) * q11EdgeS003G011082P03LogH5)) = N3.frac (4749419804717190895555444) (42227589964284488213606475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42227589964284488213606475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42227589964284488213606475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4749419804717190895555444 : Int) * 42227589964284488213606475 = (4749419804717190895555444 : Int) * 42227589964284488213606475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G011082P03LogY ^ 2) * q11EdgeS003G011082P03LogH5)) = q11EdgeS003G011082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P03LogY ^ 2) 4 1 q11EdgeS003G011082P03LogH5 q11EdgeS003G011082P03LogH4 q11EdgeS003G011082P03LogH5_exact hBridge32
theorem q11EdgeS003G011082P03LogH3_exact : hsum (q11EdgeS003G011082P03LogY ^ 2) 3 3 = q11EdgeS003G011082P03LogH3 := by
  have hBridge1 : q11EdgeS003G011082P03LogY = N3.frac (-239719344737) (1959303910815) := rfl
  have hInt2 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-239719344737 : Int) * (-239719344737 : Int) * (3838871814934953473964225 : Int) = (57465364241136649599169 : Int) * 1959303910815 * 1959303910815 := rfl
  have hBridge6 : (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogY) = N3.frac (57465364241136649599169) (3838871814934953473964225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P03LogY ^ 2) = (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogY) := pow_two q11EdgeS003G011082P03LogY
  have hBridge8 : (q11EdgeS003G011082P03LogY ^ 2) = N3.frac (57465364241136649599169) (3838871814934953473964225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P03LogH3 = N3.frac (164016794899606810712713891757079115485265889139127) (1134744134485652742904116140198327602130116648498125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P03LogH4 = N3.frac (4749419804717190895555444) (42227589964284488213606475) := rfl
  have hInt19 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42227589964284488213606475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (162106304926521820414873734314046800304302378356875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57465364241136649599169 : Int) * (4749419804717190895555444 : Int) * (162106304926521820414873734314046800304302378356875 : Int) = (272927139012141471120022491861759311566215826036 : Int) * 3838871814934953473964225 * 42227589964284488213606475 := rfl
  have hBridge23 : ((q11EdgeS003G011082P03LogY ^ 2) * q11EdgeS003G011082P03LogH4) = N3.frac (272927139012141471120022491861759311566215826036) (162106304926521820414873734314046800304302378356875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (162106304926521820414873734314046800304302378356875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1134744134485652742904116140198327602130116648498125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 162106304926521820414873734314046800304302378356875 + (272927139012141471120022491861759311566215826036 : Int) * 7) * (1134744134485652742904116140198327602130116648498125 : Int) = (164016794899606810712713891757079115485265889139127 : Int) * 7 * 162106304926521820414873734314046800304302378356875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G011082P03LogY ^ 2) * q11EdgeS003G011082P03LogH4)) = N3.frac (164016794899606810712713891757079115485265889139127) (1134744134485652742904116140198327602130116648498125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1134744134485652742904116140198327602130116648498125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1134744134485652742904116140198327602130116648498125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (164016794899606810712713891757079115485265889139127 : Int) * 1134744134485652742904116140198327602130116648498125 = (164016794899606810712713891757079115485265889139127 : Int) * 1134744134485652742904116140198327602130116648498125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G011082P03LogY ^ 2) * q11EdgeS003G011082P03LogH4)) = q11EdgeS003G011082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P03LogY ^ 2) 3 2 q11EdgeS003G011082P03LogH4 q11EdgeS003G011082P03LogH3 q11EdgeS003G011082P03LogH4_exact hBridge32
theorem q11EdgeS003G011082P03LogH2_exact : hsum (q11EdgeS003G011082P03LogY ^ 2) 2 4 = q11EdgeS003G011082P03LogH2 := by
  have hBridge1 : q11EdgeS003G011082P03LogY = N3.frac (-239719344737) (1959303910815) := rfl
  have hInt2 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-239719344737 : Int) * (-239719344737 : Int) * (3838871814934953473964225 : Int) = (57465364241136649599169 : Int) * 1959303910815 * 1959303910815 := rfl
  have hBridge6 : (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogY) = N3.frac (57465364241136649599169) (3838871814934953473964225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P03LogY ^ 2) = (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogY) := pow_two q11EdgeS003G011082P03LogY
  have hBridge8 : (q11EdgeS003G011082P03LogY ^ 2) = N3.frac (57465364241136649599169) (3838871814934953473964225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P03LogH2 = N3.frac (880652739868515843779428203736608835481338460329890878608654642722270501088) (4356137275039730672724288718914440209056013848137644684921103928136229578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P03LogH3 = N3.frac (164016794899606810712713891757079115485265889139127) (1134744134485652742904116140198327602130116648498125) := rfl
  have hInt19 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1134744134485652742904116140198327602130116648498125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4356137275039730672724288718914440209056013848137644684921103928136229578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57465364241136649599169 : Int) * (164016794899606810712713891757079115485265889139127 : Int) * (4356137275039730672724288718914440209056013848137644684921103928136229578125 : Int) = (9425284860569709234570459953720793670135690702361941624433857095024585463 : Int) * 3838871814934953473964225 * 1134744134485652742904116140198327602130116648498125 := rfl
  have hBridge23 : ((q11EdgeS003G011082P03LogY ^ 2) * q11EdgeS003G011082P03LogH3) = N3.frac (9425284860569709234570459953720793670135690702361941624433857095024585463) (4356137275039730672724288718914440209056013848137644684921103928136229578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4356137275039730672724288718914440209056013848137644684921103928136229578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4356137275039730672724288718914440209056013848137644684921103928136229578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4356137275039730672724288718914440209056013848137644684921103928136229578125 + (9425284860569709234570459953720793670135690702361941624433857095024585463 : Int) * 5) * (4356137275039730672724288718914440209056013848137644684921103928136229578125 : Int) = (880652739868515843779428203736608835481338460329890878608654642722270501088 : Int) * 5 * 4356137275039730672724288718914440209056013848137644684921103928136229578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G011082P03LogY ^ 2) * q11EdgeS003G011082P03LogH3)) = N3.frac (880652739868515843779428203736608835481338460329890878608654642722270501088) (4356137275039730672724288718914440209056013848137644684921103928136229578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4356137275039730672724288718914440209056013848137644684921103928136229578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4356137275039730672724288718914440209056013848137644684921103928136229578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (880652739868515843779428203736608835481338460329890878608654642722270501088 : Int) * 4356137275039730672724288718914440209056013848137644684921103928136229578125 = (880652739868515843779428203736608835481338460329890878608654642722270501088 : Int) * 4356137275039730672724288718914440209056013848137644684921103928136229578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G011082P03LogY ^ 2) * q11EdgeS003G011082P03LogH3)) = q11EdgeS003G011082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P03LogY ^ 2) 2 3 q11EdgeS003G011082P03LogH3 q11EdgeS003G011082P03LogH2 q11EdgeS003G011082P03LogH3_exact hBridge32
theorem q11EdgeS003G011082P03LogH1_exact : hsum (q11EdgeS003G011082P03LogY ^ 2) 1 5 = q11EdgeS003G011082P03LogH1 := by
  have hBridge1 : q11EdgeS003G011082P03LogY = N3.frac (-239719344737) (1959303910815) := rfl
  have hInt2 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-239719344737 : Int) * (-239719344737 : Int) * (3838871814934953473964225 : Int) = (57465364241136649599169 : Int) * 1959303910815 * 1959303910815 := rfl
  have hBridge6 : (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogY) = N3.frac (57465364241136649599169) (3838871814934953473964225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P03LogY ^ 2) = (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogY) := pow_two q11EdgeS003G011082P03LogY
  have hBridge8 : (q11EdgeS003G011082P03LogY ^ 2) = N3.frac (57465364241136649599169) (3838871814934953473964225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P03LogH1 = N3.frac (5624824566179023722266767552010313839724746934483920138031465929673199234247605577644654449009255247) (16722652607137573488035979425712197613244753062112322882719957116414350574620135165050449543092578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P03LogH2 = N3.frac (880652739868515843779428203736608835481338460329890878608654642722270501088) (4356137275039730672724288718914440209056013848137644684921103928136229578125) := rfl
  have hInt19 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4356137275039730672724288718914440209056013848137644684921103928136229578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16722652607137573488035979425712197613244753062112322882719957116414350574620135165050449543092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57465364241136649599169 : Int) * (880652739868515843779428203736608835481338460329890878608654642722270501088 : Int) * (16722652607137573488035979425712197613244753062112322882719957116414350574620135165050449543092578125 : Int) = (50607030466499226254774410106247968643162580446479177124813557535082376040893855961171267978395872 : Int) * 3838871814934953473964225 * 4356137275039730672724288718914440209056013848137644684921103928136229578125 := rfl
  have hBridge23 : ((q11EdgeS003G011082P03LogY ^ 2) * q11EdgeS003G011082P03LogH2) = N3.frac (50607030466499226254774410106247968643162580446479177124813557535082376040893855961171267978395872) (16722652607137573488035979425712197613244753062112322882719957116414350574620135165050449543092578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16722652607137573488035979425712197613244753062112322882719957116414350574620135165050449543092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16722652607137573488035979425712197613244753062112322882719957116414350574620135165050449543092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16722652607137573488035979425712197613244753062112322882719957116414350574620135165050449543092578125 + (50607030466499226254774410106247968643162580446479177124813557535082376040893855961171267978395872 : Int) * 3) * (16722652607137573488035979425712197613244753062112322882719957116414350574620135165050449543092578125 : Int) = (5624824566179023722266767552010313839724746934483920138031465929673199234247605577644654449009255247 : Int) * 3 * 16722652607137573488035979425712197613244753062112322882719957116414350574620135165050449543092578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G011082P03LogY ^ 2) * q11EdgeS003G011082P03LogH2)) = N3.frac (5624824566179023722266767552010313839724746934483920138031465929673199234247605577644654449009255247) (16722652607137573488035979425712197613244753062112322882719957116414350574620135165050449543092578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16722652607137573488035979425712197613244753062112322882719957116414350574620135165050449543092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16722652607137573488035979425712197613244753062112322882719957116414350574620135165050449543092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5624824566179023722266767552010313839724746934483920138031465929673199234247605577644654449009255247 : Int) * 16722652607137573488035979425712197613244753062112322882719957116414350574620135165050449543092578125 = (5624824566179023722266767552010313839724746934483920138031465929673199234247605577644654449009255247 : Int) * 16722652607137573488035979425712197613244753062112322882719957116414350574620135165050449543092578125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G011082P03LogY ^ 2) * q11EdgeS003G011082P03LogH2)) = q11EdgeS003G011082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P03LogY ^ 2) 1 4 q11EdgeS003G011082P03LogH2 q11EdgeS003G011082P03LogH1 q11EdgeS003G011082P03LogH2_exact hBridge32
theorem q11EdgeS003G011082P03LogH0_exact : hsum (q11EdgeS003G011082P03LogY ^ 2) 0 6 = q11EdgeS003G011082P03LogH0 := by
  have hBridge1 : q11EdgeS003G011082P03LogY = N3.frac (-239719344737) (1959303910815) := rfl
  have hInt2 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-239719344737 : Int) * (-239719344737 : Int) * (3838871814934953473964225 : Int) = (57465364241136649599169 : Int) * 1959303910815 * 1959303910815 := rfl
  have hBridge6 : (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogY) = N3.frac (57465364241136649599169) (3838871814934953473964225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P03LogY ^ 2) = (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogY) := pow_two q11EdgeS003G011082P03LogY
  have hBridge8 : (q11EdgeS003G011082P03LogY ^ 2) = N3.frac (57465364241136649599169) (3838871814934953473964225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082P03LogH0 = N3.frac (64519352356976919270351369994251148095765589914774042948688514421662007181081053928057651937932103571788475588986693027667868) (64196119764488948232515166266799652003011012532256024034621094046103417290017253669337676850113722406701907539181019267578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082P03LogH1 = N3.frac (5624824566179023722266767552010313839724746934483920138031465929673199234247605577644654449009255247) (16722652607137573488035979425712197613244753062112322882719957116414350574620135165050449543092578125) := rfl
  have hInt19 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16722652607137573488035979425712197613244753062112322882719957116414350574620135165050449543092578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64196119764488948232515166266799652003011012532256024034621094046103417290017253669337676850113722406701907539181019267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (57465364241136649599169 : Int) * (5624824566179023722266767552010313839724746934483920138031465929673199234247605577644654449009255247 : Int) * (64196119764488948232515166266799652003011012532256024034621094046103417290017253669337676850113722406701907539181019267578125 : Int) = (323232592487971037836203727451496092754577382518018914067420375558589891063800258719975087818381165086568049805673760089743 : Int) * 3838871814934953473964225 * 16722652607137573488035979425712197613244753062112322882719957116414350574620135165050449543092578125 := rfl
  have hBridge23 : ((q11EdgeS003G011082P03LogY ^ 2) * q11EdgeS003G011082P03LogH1) = N3.frac (323232592487971037836203727451496092754577382518018914067420375558589891063800258719975087818381165086568049805673760089743) (64196119764488948232515166266799652003011012532256024034621094046103417290017253669337676850113722406701907539181019267578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64196119764488948232515166266799652003011012532256024034621094046103417290017253669337676850113722406701907539181019267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64196119764488948232515166266799652003011012532256024034621094046103417290017253669337676850113722406701907539181019267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 64196119764488948232515166266799652003011012532256024034621094046103417290017253669337676850113722406701907539181019267578125 + (323232592487971037836203727451496092754577382518018914067420375558589891063800258719975087818381165086568049805673760089743 : Int) * 1) * (64196119764488948232515166266799652003011012532256024034621094046103417290017253669337676850113722406701907539181019267578125 : Int) = (64519352356976919270351369994251148095765589914774042948688514421662007181081053928057651937932103571788475588986693027667868 : Int) * 1 * 64196119764488948232515166266799652003011012532256024034621094046103417290017253669337676850113722406701907539181019267578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G011082P03LogY ^ 2) * q11EdgeS003G011082P03LogH1)) = N3.frac (64519352356976919270351369994251148095765589914774042948688514421662007181081053928057651937932103571788475588986693027667868) (64196119764488948232515166266799652003011012532256024034621094046103417290017253669337676850113722406701907539181019267578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64196119764488948232515166266799652003011012532256024034621094046103417290017253669337676850113722406701907539181019267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64196119764488948232515166266799652003011012532256024034621094046103417290017253669337676850113722406701907539181019267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64519352356976919270351369994251148095765589914774042948688514421662007181081053928057651937932103571788475588986693027667868 : Int) * 64196119764488948232515166266799652003011012532256024034621094046103417290017253669337676850113722406701907539181019267578125 = (64519352356976919270351369994251148095765589914774042948688514421662007181081053928057651937932103571788475588986693027667868 : Int) * 64196119764488948232515166266799652003011012532256024034621094046103417290017253669337676850113722406701907539181019267578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G011082P03LogY ^ 2) * q11EdgeS003G011082P03LogH1)) = q11EdgeS003G011082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082P03LogY ^ 2) 0 5 q11EdgeS003G011082P03LogH1 q11EdgeS003G011082P03LogH0 q11EdgeS003G011082P03LogH1_exact hBridge32
theorem q11EdgeS003G011082P03LogP0_exact : (q11EdgeS003G011082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G011082P03LogP0 := by
  have hBridge1 : q11EdgeS003G011082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G011082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G011082P03LogP1_exact : (q11EdgeS003G011082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G011082P03LogP1 := by
  have hBridge1 : q11EdgeS003G011082P03LogP1 = N3.frac (57465364241136649599169) (3838871814934953473964225) := rfl
  have hBridge2 : q11EdgeS003G011082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G011082P03LogY = N3.frac (-239719344737) (1959303910815) := rfl
  have hInt4 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-239719344737 : Int) * (-239719344737 : Int) * (3838871814934953473964225 : Int) = (57465364241136649599169 : Int) * 1959303910815 * 1959303910815 := rfl
  have hBridge8 : (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogY) = N3.frac (57465364241136649599169) (3838871814934953473964225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P03LogY ^ 2) = (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogY) := pow_two q11EdgeS003G011082P03LogY
  have hBridge10 : (q11EdgeS003G011082P03LogY ^ 2) = N3.frac (57465364241136649599169) (3838871814934953473964225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (57465364241136649599169 : Int) * (3838871814934953473964225 : Int) = (57465364241136649599169 : Int) * 1 * 3838871814934953473964225 := rfl
  have hBridge15 : (q11EdgeS003G011082P03LogP0 * (q11EdgeS003G011082P03LogY ^ 2)) = N3.frac (57465364241136649599169) (3838871814934953473964225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57465364241136649599169 : Int) * 3838871814934953473964225 = (57465364241136649599169 : Int) * 3838871814934953473964225 := rfl
  have hBridge19 : (q11EdgeS003G011082P03LogP0 * (q11EdgeS003G011082P03LogY ^ 2)) = q11EdgeS003G011082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P03LogY ^ 2) 0 q11EdgeS003G011082P03LogP0 q11EdgeS003G011082P03LogP1 q11EdgeS003G011082P03LogP0_exact hBridge19
theorem q11EdgeS003G011082P03LogP2_exact : (q11EdgeS003G011082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G011082P03LogP2 := by
  have hBridge1 : q11EdgeS003G011082P03LogP2 = N3.frac (3302268087366506744060285144944411048365490561) (14736936811501983674079430392186072754936579850625) := rfl
  have hBridge2 : q11EdgeS003G011082P03LogP1 = N3.frac (57465364241136649599169) (3838871814934953473964225) := rfl
  have hBridge3 : q11EdgeS003G011082P03LogY = N3.frac (-239719344737) (1959303910815) := rfl
  have hInt4 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-239719344737 : Int) * (-239719344737 : Int) * (3838871814934953473964225 : Int) = (57465364241136649599169 : Int) * 1959303910815 * 1959303910815 := rfl
  have hBridge8 : (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogY) = N3.frac (57465364241136649599169) (3838871814934953473964225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P03LogY ^ 2) = (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogY) := pow_two q11EdgeS003G011082P03LogY
  have hBridge10 : (q11EdgeS003G011082P03LogY ^ 2) = N3.frac (57465364241136649599169) (3838871814934953473964225) := hBridge9.trans hBridge8
  have hInt11 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14736936811501983674079430392186072754936579850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57465364241136649599169 : Int) * (57465364241136649599169 : Int) * (14736936811501983674079430392186072754936579850625 : Int) = (3302268087366506744060285144944411048365490561 : Int) * 3838871814934953473964225 * 3838871814934953473964225 := rfl
  have hBridge15 : (q11EdgeS003G011082P03LogP1 * (q11EdgeS003G011082P03LogY ^ 2)) = N3.frac (3302268087366506744060285144944411048365490561) (14736936811501983674079430392186072754936579850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14736936811501983674079430392186072754936579850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14736936811501983674079430392186072754936579850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3302268087366506744060285144944411048365490561 : Int) * 14736936811501983674079430392186072754936579850625 = (3302268087366506744060285144944411048365490561 : Int) * 14736936811501983674079430392186072754936579850625 := rfl
  have hBridge19 : (q11EdgeS003G011082P03LogP1 * (q11EdgeS003G011082P03LogY ^ 2)) = q11EdgeS003G011082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P03LogY ^ 2) 1 q11EdgeS003G011082P03LogP1 q11EdgeS003G011082P03LogP2 q11EdgeS003G011082P03LogP1_exact hBridge19
theorem q11EdgeS003G011082P03LogP3_exact : (q11EdgeS003G011082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G011082P03LogP3 := by
  have hBridge1 : q11EdgeS003G011082P03LogP3 = N3.frac (189766038462397974121694462535923633828176081619058348558772702943809) (56573211364152346399016736609278444273454725300488892011962388677093890625) := rfl
  have hBridge2 : q11EdgeS003G011082P03LogP2 = N3.frac (3302268087366506744060285144944411048365490561) (14736936811501983674079430392186072754936579850625) := rfl
  have hBridge3 : q11EdgeS003G011082P03LogY = N3.frac (-239719344737) (1959303910815) := rfl
  have hInt4 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-239719344737 : Int) * (-239719344737 : Int) * (3838871814934953473964225 : Int) = (57465364241136649599169 : Int) * 1959303910815 * 1959303910815 := rfl
  have hBridge8 : (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogY) = N3.frac (57465364241136649599169) (3838871814934953473964225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P03LogY ^ 2) = (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogY) := pow_two q11EdgeS003G011082P03LogY
  have hBridge10 : (q11EdgeS003G011082P03LogY ^ 2) = N3.frac (57465364241136649599169) (3838871814934953473964225) := hBridge9.trans hBridge8
  have hInt11 : (14736936811501983674079430392186072754936579850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56573211364152346399016736609278444273454725300488892011962388677093890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3302268087366506744060285144944411048365490561 : Int) * (57465364241136649599169 : Int) * (56573211364152346399016736609278444273454725300488892011962388677093890625 : Int) = (189766038462397974121694462535923633828176081619058348558772702943809 : Int) * 14736936811501983674079430392186072754936579850625 * 3838871814934953473964225 := rfl
  have hBridge15 : (q11EdgeS003G011082P03LogP2 * (q11EdgeS003G011082P03LogY ^ 2)) = N3.frac (189766038462397974121694462535923633828176081619058348558772702943809) (56573211364152346399016736609278444273454725300488892011962388677093890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56573211364152346399016736609278444273454725300488892011962388677093890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (56573211364152346399016736609278444273454725300488892011962388677093890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189766038462397974121694462535923633828176081619058348558772702943809 : Int) * 56573211364152346399016736609278444273454725300488892011962388677093890625 = (189766038462397974121694462535923633828176081619058348558772702943809 : Int) * 56573211364152346399016736609278444273454725300488892011962388677093890625 := rfl
  have hBridge19 : (q11EdgeS003G011082P03LogP2 * (q11EdgeS003G011082P03LogY ^ 2)) = q11EdgeS003G011082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P03LogY ^ 2) 2 q11EdgeS003G011082P03LogP2 q11EdgeS003G011082P03LogP3 q11EdgeS003G011082P03LogP2_exact hBridge19
theorem q11EdgeS003G011082P03LogP4_exact : (q11EdgeS003G011082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G011082P03LogP4 := by
  have hBridge1 : q11EdgeS003G011082P03LogP4 = N3.frac (10904974520839246618295440069981867348429068590749147197933408122475856519629819206180094721) (217177306586202253091376356178080488483698091715744453022337105407978578891170586559096747312890625) := rfl
  have hBridge2 : q11EdgeS003G011082P03LogP3 = N3.frac (189766038462397974121694462535923633828176081619058348558772702943809) (56573211364152346399016736609278444273454725300488892011962388677093890625) := rfl
  have hBridge3 : q11EdgeS003G011082P03LogY = N3.frac (-239719344737) (1959303910815) := rfl
  have hInt4 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-239719344737 : Int) * (-239719344737 : Int) * (3838871814934953473964225 : Int) = (57465364241136649599169 : Int) * 1959303910815 * 1959303910815 := rfl
  have hBridge8 : (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogY) = N3.frac (57465364241136649599169) (3838871814934953473964225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P03LogY ^ 2) = (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogY) := pow_two q11EdgeS003G011082P03LogY
  have hBridge10 : (q11EdgeS003G011082P03LogY ^ 2) = N3.frac (57465364241136649599169) (3838871814934953473964225) := hBridge9.trans hBridge8
  have hInt11 : (56573211364152346399016736609278444273454725300488892011962388677093890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (217177306586202253091376356178080488483698091715744453022337105407978578891170586559096747312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (189766038462397974121694462535923633828176081619058348558772702943809 : Int) * (57465364241136649599169 : Int) * (217177306586202253091376356178080488483698091715744453022337105407978578891170586559096747312890625 : Int) = (10904974520839246618295440069981867348429068590749147197933408122475856519629819206180094721 : Int) * 56573211364152346399016736609278444273454725300488892011962388677093890625 * 3838871814934953473964225 := rfl
  have hBridge15 : (q11EdgeS003G011082P03LogP3 * (q11EdgeS003G011082P03LogY ^ 2)) = N3.frac (10904974520839246618295440069981867348429068590749147197933408122475856519629819206180094721) (217177306586202253091376356178080488483698091715744453022337105407978578891170586559096747312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (217177306586202253091376356178080488483698091715744453022337105407978578891170586559096747312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (217177306586202253091376356178080488483698091715744453022337105407978578891170586559096747312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10904974520839246618295440069981867348429068590749147197933408122475856519629819206180094721 : Int) * 217177306586202253091376356178080488483698091715744453022337105407978578891170586559096747312890625 = (10904974520839246618295440069981867348429068590749147197933408122475856519629819206180094721 : Int) * 217177306586202253091376356178080488483698091715744453022337105407978578891170586559096747312890625 := rfl
  have hBridge19 : (q11EdgeS003G011082P03LogP3 * (q11EdgeS003G011082P03LogY ^ 2)) = q11EdgeS003G011082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P03LogY ^ 2) 3 q11EdgeS003G011082P03LogP3 q11EdgeS003G011082P03LogP4 q11EdgeS003G011082P03LogP3_exact hBridge19
theorem q11EdgeS003G011082P03LogP5_exact : (q11EdgeS003G011082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G011082P03LogP5 := by
  have hBridge1 : q11EdgeS003G011082P03LogP5 = N3.frac (626658332880341912325595799058768548070404769202033267874121698886609213354072541821403991560930719472251102886849) (833715841097259067954742419049346129909233928990337974475598623975369055714509787913476322728749641645479318690662587890625) := rfl
  have hBridge2 : q11EdgeS003G011082P03LogP4 = N3.frac (10904974520839246618295440069981867348429068590749147197933408122475856519629819206180094721) (217177306586202253091376356178080488483698091715744453022337105407978578891170586559096747312890625) := rfl
  have hBridge3 : q11EdgeS003G011082P03LogY = N3.frac (-239719344737) (1959303910815) := rfl
  have hInt4 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-239719344737 : Int) * (-239719344737 : Int) * (3838871814934953473964225 : Int) = (57465364241136649599169 : Int) * 1959303910815 * 1959303910815 := rfl
  have hBridge8 : (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogY) = N3.frac (57465364241136649599169) (3838871814934953473964225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P03LogY ^ 2) = (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogY) := pow_two q11EdgeS003G011082P03LogY
  have hBridge10 : (q11EdgeS003G011082P03LogY ^ 2) = N3.frac (57465364241136649599169) (3838871814934953473964225) := hBridge9.trans hBridge8
  have hInt11 : (217177306586202253091376356178080488483698091715744453022337105407978578891170586559096747312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (833715841097259067954742419049346129909233928990337974475598623975369055714509787913476322728749641645479318690662587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10904974520839246618295440069981867348429068590749147197933408122475856519629819206180094721 : Int) * (57465364241136649599169 : Int) * (833715841097259067954742419049346129909233928990337974475598623975369055714509787913476322728749641645479318690662587890625 : Int) = (626658332880341912325595799058768548070404769202033267874121698886609213354072541821403991560930719472251102886849 : Int) * 217177306586202253091376356178080488483698091715744453022337105407978578891170586559096747312890625 * 3838871814934953473964225 := rfl
  have hBridge15 : (q11EdgeS003G011082P03LogP4 * (q11EdgeS003G011082P03LogY ^ 2)) = N3.frac (626658332880341912325595799058768548070404769202033267874121698886609213354072541821403991560930719472251102886849) (833715841097259067954742419049346129909233928990337974475598623975369055714509787913476322728749641645479318690662587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (833715841097259067954742419049346129909233928990337974475598623975369055714509787913476322728749641645479318690662587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (833715841097259067954742419049346129909233928990337974475598623975369055714509787913476322728749641645479318690662587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (626658332880341912325595799058768548070404769202033267874121698886609213354072541821403991560930719472251102886849 : Int) * 833715841097259067954742419049346129909233928990337974475598623975369055714509787913476322728749641645479318690662587890625 = (626658332880341912325595799058768548070404769202033267874121698886609213354072541821403991560930719472251102886849 : Int) * 833715841097259067954742419049346129909233928990337974475598623975369055714509787913476322728749641645479318690662587890625 := rfl
  have hBridge19 : (q11EdgeS003G011082P03LogP4 * (q11EdgeS003G011082P03LogY ^ 2)) = q11EdgeS003G011082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P03LogY ^ 2) 4 q11EdgeS003G011082P03LogP4 q11EdgeS003G011082P03LogP5 q11EdgeS003G011082P03LogP4_exact hBridge19
theorem q11EdgeS003G011082P03LogP6_exact : (q11EdgeS003G011082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G011082P03LogP6 := by
  have hBridge1 : q11EdgeS003G011082P03LogP6 = N3.frac (36011149353712307270412862475810543186341018764066945576288970966515524537719040379090062359973817784070718761063206290194215094611428481) (3200528244053056190560259453365745589547809539879089137338909946216683818908753703947823776528285878464816158728582940612739122627761721699462890625) := rfl
  have hBridge2 : q11EdgeS003G011082P03LogP5 = N3.frac (626658332880341912325595799058768548070404769202033267874121698886609213354072541821403991560930719472251102886849) (833715841097259067954742419049346129909233928990337974475598623975369055714509787913476322728749641645479318690662587890625) := rfl
  have hBridge3 : q11EdgeS003G011082P03LogY = N3.frac (-239719344737) (1959303910815) := rfl
  have hInt4 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-239719344737 : Int) * (-239719344737 : Int) * (3838871814934953473964225 : Int) = (57465364241136649599169 : Int) * 1959303910815 * 1959303910815 := rfl
  have hBridge8 : (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogY) = N3.frac (57465364241136649599169) (3838871814934953473964225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P03LogY ^ 2) = (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogY) := pow_two q11EdgeS003G011082P03LogY
  have hBridge10 : (q11EdgeS003G011082P03LogY ^ 2) = N3.frac (57465364241136649599169) (3838871814934953473964225) := hBridge9.trans hBridge8
  have hInt11 : (833715841097259067954742419049346129909233928990337974475598623975369055714509787913476322728749641645479318690662587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3200528244053056190560259453365745589547809539879089137338909946216683818908753703947823776528285878464816158728582940612739122627761721699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (626658332880341912325595799058768548070404769202033267874121698886609213354072541821403991560930719472251102886849 : Int) * (57465364241136649599169 : Int) * (3200528244053056190560259453365745589547809539879089137338909946216683818908753703947823776528285878464816158728582940612739122627761721699462890625 : Int) = (36011149353712307270412862475810543186341018764066945576288970966515524537719040379090062359973817784070718761063206290194215094611428481 : Int) * 833715841097259067954742419049346129909233928990337974475598623975369055714509787913476322728749641645479318690662587890625 * 3838871814934953473964225 := rfl
  have hBridge15 : (q11EdgeS003G011082P03LogP5 * (q11EdgeS003G011082P03LogY ^ 2)) = N3.frac (36011149353712307270412862475810543186341018764066945576288970966515524537719040379090062359973817784070718761063206290194215094611428481) (3200528244053056190560259453365745589547809539879089137338909946216683818908753703947823776528285878464816158728582940612739122627761721699462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3200528244053056190560259453365745589547809539879089137338909946216683818908753703947823776528285878464816158728582940612739122627761721699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3200528244053056190560259453365745589547809539879089137338909946216683818908753703947823776528285878464816158728582940612739122627761721699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36011149353712307270412862475810543186341018764066945576288970966515524537719040379090062359973817784070718761063206290194215094611428481 : Int) * 3200528244053056190560259453365745589547809539879089137338909946216683818908753703947823776528285878464816158728582940612739122627761721699462890625 = (36011149353712307270412862475810543186341018764066945576288970966515524537719040379090062359973817784070718761063206290194215094611428481 : Int) * 3200528244053056190560259453365745589547809539879089137338909946216683818908753703947823776528285878464816158728582940612739122627761721699462890625 := rfl
  have hBridge19 : (q11EdgeS003G011082P03LogP5 * (q11EdgeS003G011082P03LogY ^ 2)) = q11EdgeS003G011082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P03LogY ^ 2) 5 q11EdgeS003G011082P03LogP5 q11EdgeS003G011082P03LogP6 q11EdgeS003G011082P03LogP5_exact hBridge19
def q11EdgeS003G011082P03LogPositive : QI := ⟨((1253843262821 : Rat) / 1099511627776), ((626921631415 : Rat) / 549755813888)⟩
theorem q11EdgeS003G011082P03LogPositive_exact : logPos q11EdgeS003G011082P03LogArgument q11EdgeS003G011082P03LogK = q11EdgeS003G011082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G011082P03LogArgument q11EdgeS003G011082P03LogK q11EdgeS003G011082P03LogDown q11EdgeS003G011082P03LogUp q11EdgeS003G011082P03LogY q11EdgeS003G011082P03LogH0 q11EdgeS003G011082P03LogP6 q11EdgeS003G011082P03LogPositive
    q11EdgeS003G011082P03LogDown_exact q11EdgeS003G011082P03LogUp_exact q11EdgeS003G011082P03LogY_exact q11EdgeS003G011082P03LogH0_exact q11EdgeS003G011082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P03LogDown = N3.frac (859792283039) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G011082P03LogUp = N3.frac (26868508845) (34359738368) := rfl
  have hBridge6 : q11EdgeS003G011082P03LogY = N3.frac (-239719344737) (1959303910815) := rfl
  have hBridge7 : q11EdgeS003G011082P03LogH0 = N3.frac (64519352356976919270351369994251148095765589914774042948688514421662007181081053928057651937932103571788475588986693027667868) (64196119764488948232515166266799652003011012532256024034621094046103417290017253669337676850113722406701907539181019267578125) := rfl
  have hBridge8 : q11EdgeS003G011082P03LogP6 = N3.frac (36011149353712307270412862475810543186341018764066945576288970966515524537719040379090062359973817784070718761063206290194215094611428481) (3200528244053056190560259453365745589547809539879089137338909946216683818908753703947823776528285878464816158728582940612739122627761721699462890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (859792283039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 859792283038 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G011082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1959303910815 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1959303910814 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-239719344737 : Int) * 1 < (0 : Int) * 1959303910815 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239719344736 rfl
  have hBridge16 : q11EdgeS003G011082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G011082P03LogY) = N3.frac (239719344737) (1959303910815) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-239719344737) (1959303910815))
  have hInt18 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64196119764488948232515166266799652003011012532256024034621094046103417290017253669337676850113722406701907539181019267578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125779708513711313031813047210340521863580525009962204225875744521224337408266694173159219103254506888948341407437903893183687246044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-239719344737 : Int) * (64519352356976919270351369994251148095765589914774042948688514421662007181081053928057651937932103571788475588986693027667868 : Int) * (125779708513711313031813047210340521863580525009962204225875744521224337408266694173159219103254506888948341407437903893183687246044921875 : Int) = (-15466536869870123597721578566772128678526872538721889251075905990678790879936938750919340261719902063025150607360010186405107928229810716 : Int) * 1959303910815 * 64196119764488948232515166266799652003011012532256024034621094046103417290017253669337676850113722406701907539181019267578125 := rfl
  have hBridge22 : (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogH0) = N3.frac (-15466536869870123597721578566772128678526872538721889251075905990678790879936938750919340261719902063025150607360010186405107928229810716) (125779708513711313031813047210340521863580525009962204225875744521224337408266694173159219103254506888948341407437903893183687246044921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125779708513711313031813047210340521863580525009962204225875744521224337408266694173159219103254506888948341407437903893183687246044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125779708513711313031813047210340521863580525009962204225875744521224337408266694173159219103254506888948341407437903893183687246044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15466536869870123597721578566772128678526872538721889251075905990678790879936938750919340261719902063025150607360010186405107928229810716 : Int) * (125779708513711313031813047210340521863580525009962204225875744521224337408266694173159219103254506888948341407437903893183687246044921875 : Int) = (-30933073739740247195443157133544257357053745077443778502151811981357581759873877501838680523439804126050301214720020372810215856459621432 : Int) * 1 * 125779708513711313031813047210340521863580525009962204225875744521224337408266694173159219103254506888948341407437903893183687246044921875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogH0)) = N3.frac (-30933073739740247195443157133544257357053745077443778502151811981357581759873877501838680523439804126050301214720020372810215856459621432) (125779708513711313031813047210340521863580525009962204225875744521224337408266694173159219103254506888948341407437903893183687246044921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3200528244053056190560259453365745589547809539879089137338909946216683818908753703947823776528285878464816158728582940612739122627761721699462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6270807505247017760517662232900579448159361018901865049028110899691449919788250377782587830060313125144452088176918353665632655373925400815715289686527099609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (239719344737 : Int) * (36011149353712307270412862475810543186341018764066945576288970966515524537719040379090062359973817784070718761063206290194215094611428481 : Int) * (6270807505247017760517662232900579448159361018901865049028110899691449919788250377782587830060313125144452088176918353665632655373925400815715289686527099609375 : Int) = (8632569126298155337275772460157798925585709106747149794749032964253119110319853200283913825241391415673670057870684281325613910948286095096859254497 : Int) * 1959303910815 * 3200528244053056190560259453365745589547809539879089137338909946216683818908753703947823776528285878464816158728582940612739122627761721699462890625 := rfl
  have hBridge32 : ((-q11EdgeS003G011082P03LogY) * q11EdgeS003G011082P03LogP6) = N3.frac (8632569126298155337275772460157798925585709106747149794749032964253119110319853200283913825241391415673670057870684281325613910948286095096859254497) (6270807505247017760517662232900579448159361018901865049028110899691449919788250377782587830060313125144452088176918353665632655373925400815715289686527099609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1959303910815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-239719344737 : Int) * (-239719344737 : Int) * (3838871814934953473964225 : Int) = (57465364241136649599169 : Int) * 1959303910815 * 1959303910815 := rfl
  have hBridge37 : (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogY) = N3.frac (57465364241136649599169) (3838871814934953473964225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G011082P03LogY ^ 2) = (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogY) := pow_two q11EdgeS003G011082P03LogY
  have hBridge39 : (q11EdgeS003G011082P03LogY ^ 2) = N3.frac (57465364241136649599169) (3838871814934953473964225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3838871814934953473964225 - (57465364241136649599169 : Int) * 1) * (3838871814934953473964225 : Int) = (3781406450693816824365056 : Int) * 1 * 3838871814934953473964225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G011082P03LogY ^ 2)) = N3.frac (3781406450693816824365056) (3838871814934953473964225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6270807505247017760517662232900579448159361018901865049028110899691449919788250377782587830060313125144452088176918353665632655373925400815715289686527099609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3838871814934953473964225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6176937677144622733337824582430128474528460804771006025922592133314066512738032815981944789702891559663060699184697454005105041093462300586511066726400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3781406450693816824365056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8632569126298155337275772460157798925585709106747149794749032964253119110319853200283913825241391415673670057870684281325613910948286095096859254497 : Int) * 3838871814934953473964225 * (6176937677144622733337824582430128474528460804771006025922592133314066512738032815981944789702891559663060699184697454005105041093462300586511066726400000000000 : Int) = (8632569126298155337275772460157798925585709106747149794749032964253119110319853200283913825241391415673670057870684281325613910948286095096859254497 : Int) * 6270807505247017760517662232900579448159361018901865049028110899691449919788250377782587830060313125144452088176918353665632655373925400815715289686527099609375 * (3781406450693816824365056 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G011082P03LogY) * q11EdgeS003G011082P03LogP6) / ((1 : Rat) - (q11EdgeS003G011082P03LogY ^ 2))) = N3.frac (8632569126298155337275772460157798925585709106747149794749032964253119110319853200283913825241391415673670057870684281325613910948286095096859254497) (6176937677144622733337824582430128474528460804771006025922592133314066512738032815981944789702891559663060699184697454005105041093462300586511066726400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6176937677144622733337824582430128474528460804771006025922592133314066512738032815981944789702891559663060699184697454005105041093462300586511066726400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3088468838572311366668912291215064237264230402385503012961296066657033256369016407990972394851445779831530349592348727002552520546731150293255533363200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8632569126298155337275772460157798925585709106747149794749032964253119110319853200283913825241391415673670057870684281325613910948286095096859254497 : Int) * (3088468838572311366668912291215064237264230402385503012961296066657033256369016407990972394851445779831530349592348727002552520546731150293255533363200000000000 : Int) = (8632569126298155337275772460157798925585709106747149794749032964253119110319853200283913825241391415673670057870684281325613910948286095096859254497 : Int) * 1 * 6176937677144622733337824582430128474528460804771006025922592133314066512738032815981944789702891559663060699184697454005105041093462300586511066726400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G011082P03LogY) * q11EdgeS003G011082P03LogP6) / ((1 : Rat) - (q11EdgeS003G011082P03LogY ^ 2)))) = N3.frac (8632569126298155337275772460157798925585709106747149794749032964253119110319853200283913825241391415673670057870684281325613910948286095096859254497) (3088468838572311366668912291215064237264230402385503012961296066657033256369016407990972394851445779831530349592348727002552520546731150293255533363200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G011082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G011082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G011082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G011082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((26868508845 : Int) * 1099511627776 - (859792283039 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G011082P03LogUp - q11EdgeS003G011082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (859792283039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (859792283039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (859792283039 : Int) = (1 : Int) * 1099511627776 * (859792283039 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G011082P03LogUp - q11EdgeS003G011082P03LogDown) / q11EdgeS003G011082P03LogDown) = N3.frac (1) (859792283039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (125779708513711313031813047210340521863580525009962204225875744521224337408266694173159219103254506888948341407437903893183687246044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3088468838572311366668912291215064237264230402385503012961296066657033256369016407990972394851445779831530349592348727002552520546731150293255533363200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (47562420114013595046701249284711989253869148196736746399603959426518312148082852683060974880712265009405567383722170395839308816419659714516135213793280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-30933073739740247195443157133544257357053745077443778502151811981357581759873877501838680523439804126050301214720020372810215856459621432 : Int) * 3088468838572311366668912291215064237264230402385503012961296066657033256369016407990972394851445779831530349592348727002552520546731150293255533363200000000000 - (8632569126298155337275772460157798925585709106747149794749032964253119110319853200283913825241391415673670057870684281325613910948286095096859254497 : Int) * 125779708513711313031813047210340521863580525009962204225875744521224337408266694173159219103254506888948341407437903893183687246044921875) * (47562420114013595046701249284711989253869148196736746399603959426518312148082852683060974880712265009405567383722170395839308816419659714516135213793280000000000 : Int) = (-11697052458057069470484976597634012932439560334049464856352155017579795385931660837457442847949165994450528012688202195886784558935214286730893304453321185467273 : Int) * 125779708513711313031813047210340521863580525009962204225875744521224337408266694173159219103254506888948341407437903893183687246044921875 * 3088468838572311366668912291215064237264230402385503012961296066657033256369016407990972394851445779831530349592348727002552520546731150293255533363200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082P03LogY) * q11EdgeS003G011082P03LogP6) / ((1 : Rat) - (q11EdgeS003G011082P03LogY ^ 2))))) = N3.frac (-11697052458057069470484976597634012932439560334049464856352155017579795385931660837457442847949165994450528012688202195886784558935214286730893304453321185467273) (47562420114013595046701249284711989253869148196736746399603959426518312148082852683060974880712265009405567383722170395839308816419659714516135213793280000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G011082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (47562420114013595046701249284711989253869148196736746399603959426518312148082852683060974880712265009405567383722170395839308816419659714516135213793280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2322383794629570070639709437730077600286579501793786445293162081372964460355608041165086664097278564912381219908309101359341250801741196997858164736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-11697052458057069470484976597634012932439560334049464856352155017579795385931660837457442847949165994450528012688202195886784558935214286730893304453321185467273 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 47562420114013595046701249284711989253869148196736746399603959426518312148082852683060974880712265009405567383722170395839308816419659714516135213793280000000000) * (2322383794629570070639709437730077600286579501793786445293162081372964460355608041165086664097278564912381219908309101359341250801741196997858164736000000000000000000000 : Int) = (2648362419297619257851868929836698788396330932132106219974271986030838611150161278873561518711969345675290273244277544856724827269907893450443353972601148529614366784699 : Int) * 47562420114013595046701249284711989253869148196736746399603959426518312148082852683060974880712265009405567383722170395839308816419659714516135213793280000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082P03LogY) * q11EdgeS003G011082P03LogP6) / ((1 : Rat) - (q11EdgeS003G011082P03LogY ^ 2))))) + ((q11EdgeS003G011082P03LogK : Rat) * L2.lo)) = N3.frac (2648362419297619257851868929836698788396330932132106219974271986030838611150161278873561518711969345675290273244277544856724827269907893450443353972601148529614366784699) (2322383794629570070639709437730077600286579501793786445293162081372964460355608041165086664097278564912381219908309101359341250801741196997858164736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (125779708513711313031813047210340521863580525009962204225875744521224337408266694173159219103254506888948341407437903893183687246044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3088468838572311366668912291215064237264230402385503012961296066657033256369016407990972394851445779831530349592348727002552520546731150293255533363200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (79270700190022658411168748807853315423115246994561243999339932377530520246804754471768291467853775015675945639536950659732181360699432857526892022988800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-30933073739740247195443157133544257357053745077443778502151811981357581759873877501838680523439804126050301214720020372810215856459621432 : Int) * 3088468838572311366668912291215064237264230402385503012961296066657033256369016407990972394851445779831530349592348727002552520546731150293255533363200000000000 + (8632569126298155337275772460157798925585709106747149794749032964253119110319853200283913825241391415673670057870684281325613910948286095096859254497 : Int) * 125779708513711313031813047210340521863580525009962204225875744521224337408266694173159219103254506888948341407437903893183687246044921875) * (79270700190022658411168748807853315423115246994561243999339932377530520246804754471768291467853775015675945639536950659732181360699432857526892022988800000000000 : Int) = (-19495087429651977235658322355409865234444500211902375026440571339835875284387774614765985615634035747721821928475755263507279138450642297122810154540563200714609 : Int) * 125779708513711313031813047210340521863580525009962204225875744521224337408266694173159219103254506888948341407437903893183687246044921875 * 3088468838572311366668912291215064237264230402385503012961296066657033256369016407990972394851445779831530349592348727002552520546731150293255533363200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082P03LogY) * q11EdgeS003G011082P03LogP6) / ((1 : Rat) - (q11EdgeS003G011082P03LogY ^ 2))))) = N3.frac (-19495087429651977235658322355409865234444500211902375026440571339835875284387774614765985615634035747721821928475755263507279138450642297122810154540563200714609) (79270700190022658411168748807853315423115246994561243999339932377530520246804754471768291467853775015675945639536950659732181360699432857526892022988800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (79270700190022658411168748807853315423115246994561243999339932377530520246804754471768291467853775015675945639536950659732181360699432857526892022988800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (859792283039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (79270700190022658411168748807853315423115246994561243999339932377530520246804754471768291467853775015675945639536950659732181360699432857526892022988800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-19495087429651977235658322355409865234444500211902375026440571339835875284387774614765985615634035747721821928475755263507279138450642297122810154540563200714609 : Int) * 859792283039 + (1 : Int) * 79270700190022658411168748807853315423115246994561243999339932377530520246804754471768291467853775015675945639536950659732181360699432857526892022988800000000000) * (79270700190022658411168748807853315423115246994561243999339932377530520246804754471768291467853775015675945639536950659732181360699432857526892022988800000000000 : Int) = (-19495087429559779734292254667805495204303996049866722533063667191979455560496009758096498707641331302785394996549971399156834183421818401392897792761363200714609 : Int) * 79270700190022658411168748807853315423115246994561243999339932377530520246804754471768291467853775015675945639536950659732181360699432857526892022988800000000000 * 859792283039 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082P03LogY) * q11EdgeS003G011082P03LogP6) / ((1 : Rat) - (q11EdgeS003G011082P03LogY ^ 2))))) + ((q11EdgeS003G011082P03LogUp - q11EdgeS003G011082P03LogDown) / q11EdgeS003G011082P03LogDown)) = N3.frac (-19495087429559779734292254667805495204303996049866722533063667191979455560496009758096498707641331302785394996549971399156834183421818401392897792761363200714609) (79270700190022658411168748807853315423115246994561243999339932377530520246804754471768291467853775015675945639536950659732181360699432857526892022988800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G011082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (79270700190022658411168748807853315423115246994561243999339932377530520246804754471768291467853775015675945639536950659732181360699432857526892022988800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (774127931543190023546569812576692533428859833931262148431054027124321486785202680388362221365759521637460406636103033786447083600580398999286054912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-19495087429559779734292254667805495204303996049866722533063667191979455560496009758096498707641331302785394996549971399156834183421818401392897792761363200714609 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 79270700190022658411168748807853315423115246994561243999339932377530520246804754471768291467853775015675945639536950659732181360699432857526892022988800000000000) * (774127931543190023546569812576692533428859833931262148431054027124321486785202680388362221365759521637460406636103033786447083600580398999286054912000000000000000000000 : Int) = (882787473104434310397314848962147366313597374556712088217688529829055506165178481327850262872422934856369755217487760499303705178015645256378794527802963970606154006807 : Int) * 79270700190022658411168748807853315423115246994561243999339932377530520246804754471768291467853775015675945639536950659732181360699432857526892022988800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082P03LogY) * q11EdgeS003G011082P03LogP6) / ((1 : Rat) - (q11EdgeS003G011082P03LogY ^ 2))))) + ((q11EdgeS003G011082P03LogUp - q11EdgeS003G011082P03LogDown) / q11EdgeS003G011082P03LogDown)) + ((q11EdgeS003G011082P03LogK : Rat) * L2.hi)) = N3.frac (882787473104434310397314848962147366313597374556712088217688529829055506165178481327850262872422934856369755217487760499303705178015645256378794527802963970606154006807) (774127931543190023546569812576692533428859833931262148431054027124321486785202680388362221365759521637460406636103033786447083600580398999286054912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2322383794629570070639709437730077600286579501793786445293162081372964460355608041165086664097278564912381219908309101359341250801741196997858164736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1253843262821 : Int) * 2322383794629570070639709437730077600286579501793786445293162081372964460355608041165086664097278564912381219908309101359341250801741196997858164736000000000000000000000 ≤ (2648362419297619257851868929836698788396330932132106219974271986030838611150161278873561518711969345675290273244277544856724827269907893450443353972601148529614366784699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1755470382852739997679996459006116627813673324784554212250428290515843019378759908505905781767519525676817725135531239214397397479530294134482844347441364999904820199424 rfl
  have hInt115 : (2648362419297619257851868929836698788396330932132106219974271986030838611150161278873561518711969345675290273244277544856724827269907893450443353972601148529614366784699 : Int) * 1099511627776 < ((1253843262821 : Int)+1) * 2322383794629570070639709437730077600286579501793786445293162081372964460355608041165086664097278564912381219908309101359341250801741196997858164736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566913411776830072959712978723960972472906177009232233042733790857121440976848132659180882329759039235563494772777862144943853322210902863375320388558635000095179800575 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082P03LogY) * q11EdgeS003G011082P03LogP6) / ((1 : Rat) - (q11EdgeS003G011082P03LogY ^ 2))))) + ((q11EdgeS003G011082P03LogK : Rat) * L2.lo))) = N3.frac (1253843262821) 1099511627776 := root129_rdn_cert (1253843262821 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (774127931543190023546569812576692533428859833931262148431054027124321486785202680388362221365759521637460406636103033786447083600580398999286054912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1253843262830 : Int)-1) * 774127931543190023546569812576692533428859833931262148431054027124321486785202680388362221365759521637460406636103033786447083600580398999286054912000000000000000000000 < (882787473104434310397314848962147366313597374556712088217688529829055506165178481327850262872422934856369755217487760499303705178015645256378794527802963970606154006807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140260409823258649951069032291028451453656247869541551369629590820060880131727936884943295354737231402084495721813693764917086028507686131935738270652609427309154271231 rfl
  have hInt119 : (882787473104434310397314848962147366313597374556712088217688529829055506165178481327850262872422934856369755217487760499303705178015645256378794527802963970606154006807 : Int) * 1099511627776 ≤ (1253843262830 : Int) * 774127931543190023546569812576692533428859833931262148431054027124321486785202680388362221365759521637460406636103033786447083600580398999286054912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 633867521719931373595500780285664081975203586061720597061424436304260606653474743503418926011022290235375910914289340021529997572072712867350316641347390572690845728768 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082P03LogY) * q11EdgeS003G011082P03LogP6) / ((1 : Rat) - (q11EdgeS003G011082P03LogY ^ 2))))) + ((q11EdgeS003G011082P03LogUp - q11EdgeS003G011082P03LogDown) / q11EdgeS003G011082P03LogDown)) + ((q11EdgeS003G011082P03LogK : Rat) * L2.hi))) = N3.frac (1253843262830) 1099511627776 := root129_rup_cert (1253843262830 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G011082P03LogPositive.lo = N3.frac (1253843262821) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G011082P03LogPositive.hi = N3.frac (626921631415) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1253843262821 : Int) * 1099511627776 = (1253843262821 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082P03LogY) * q11EdgeS003G011082P03LogP6) / ((1 : Rat) - (q11EdgeS003G011082P03LogY ^ 2))))) + ((q11EdgeS003G011082P03LogK : Rat) * L2.lo))) = q11EdgeS003G011082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1253843262830 : Int) * 549755813888 = (626921631415 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G011082P03LogY * q11EdgeS003G011082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082P03LogY) * q11EdgeS003G011082P03LogP6) / ((1 : Rat) - (q11EdgeS003G011082P03LogY ^ 2))))) + ((q11EdgeS003G011082P03LogUp - q11EdgeS003G011082P03LogDown) / q11EdgeS003G011082P03LogDown)) + ((q11EdgeS003G011082P03LogK : Rat) * L2.hi))) = q11EdgeS003G011082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G011082P03LogValue : QI := ⟨((1253843262821 : Rat) / 1099511627776), ((626921631415 : Rat) / 549755813888)⟩
theorem q11EdgeS003G011082P03LogValue_exact : logI q11EdgeS003G011082P03LogArgument = q11EdgeS003G011082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G011082P03LogArgument q11EdgeS003G011082P03LogK q11EdgeS003G011082P03LogPositive q11EdgeS003G011082P03LogValue q11EdgeS003G011082P03LogK_exact q11EdgeS003G011082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P03LogArgument = N3.frac (76369053207762114186469195160796696481) (24415391851183880741628313891126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24415391851183880741628313891126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24415391851183880741628313891126562499 rfl
  have hInt7 : (0 : Int) * 24415391851183880741628313891126562500 < (76369053207762114186469195160796696481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76369053207762114186469195160796696480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G011082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G011082P03LogPositive.lo = N3.frac (1253843262821) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G011082P03LogPositive.hi = N3.frac (626921631415) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G011082P03LogValue.lo = N3.frac (1253843262821) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G011082P03LogValue.hi = N3.frac (626921631415) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1253843262821 : Int) * 1099511627776 = (1253843262821 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G011082P03LogPositive.lo = q11EdgeS003G011082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (626921631415 : Int) * 549755813888 = (626921631415 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G011082P03LogPositive.hi = q11EdgeS003G011082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G011082P03AtanMagnitude : Rat := ((8652985342453088559 : Rat) / 1222660161718750000)
def q11EdgeS003G011082P03AtanReduced : Rat := ((1222660161718750000 : Rat) / 8652985342453088559)
def q11EdgeS003G011082P03AtanRatio : Rat := ((-3762344695578088559 : Rat) / 35834601531531104236)
def q11EdgeS003G011082P03AtanDown : Rat := ((-57719934975 : Rat) / 549755813888)
def q11EdgeS003G011082P03AtanUp : Rat := ((-115439869949 : Rat) / 1099511627776)
def q11EdgeS003G011082P03AtanIndex : Nat := 1
theorem q11EdgeS003G011082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G011082P03AtanArgument = q11EdgeS003G011082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G011082P03AtanArgument = N3.frac (8652985342453088559) (1222660161718750000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1222660161718750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1222660161718749999 rfl
  have hInt5 : (0 : Int) * 1222660161718750000 ≤ (8652985342453088559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8652985342453088559 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G011082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G011082P03AtanMagnitude = N3.frac (8652985342453088559) (1222660161718750000) := rfl
  have hInt8 : (1222660161718750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1222660161718750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8652985342453088559 : Int) * 1222660161718750000 = (8652985342453088559 : Int) * 1222660161718750000 := rfl
  have hBridge11 : q11EdgeS003G011082P03AtanArgument = q11EdgeS003G011082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G011082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G011082P03AtanMagnitude = q11EdgeS003G011082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G011082P03AtanMagnitude = N3.frac (8652985342453088559) (1222660161718750000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1222660161718750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1222660161718749999 rfl
  have hInt5 : (1 : Int) * 1222660161718750000 < (8652985342453088559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7430325180734338558 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G011082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1222660161718750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8652985342453088559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8652985342453088559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1222660161718750000 * (8652985342453088559 : Int) = (1222660161718750000 : Int) * 1 * (8652985342453088559 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G011082P03AtanMagnitude) = N3.frac (1222660161718750000) (8652985342453088559) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G011082P03AtanReduced = N3.frac (1222660161718750000) (8652985342453088559) := rfl
  have hInt14 : (8652985342453088559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8652985342453088559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1222660161718750000 : Int) * 8652985342453088559 = (1222660161718750000 : Int) * 8652985342453088559 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G011082P03AtanMagnitude) = q11EdgeS003G011082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G011082P03AtanIndex_exact : atIdx q11EdgeS003G011082P03AtanReduced = q11EdgeS003G011082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G011082P03AtanReduced = N3.frac (1222660161718750000) (8652985342453088559) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8652985342453088559 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8652985342453088558 rfl
  have hInt12 : (1 : Int) * 8652985342453088559 ≤ (1222660161718750000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1128295951296911441 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G011082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8652985342453088559 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8652985342453088558 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1222660161718750000 : Int) * 8 < (3 : Int) * 8652985342453088559 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16177674733609265676 rfl
  have hBridge25 : q11EdgeS003G011082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G011082P03AtanIndex]
theorem q11EdgeS003G011082P03AtanRatio_exact : (q11EdgeS003G011082P03AtanReduced - (q11EdgeS003G011082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G011082P03AtanReduced * ((q11EdgeS003G011082P03AtanIndex : Rat) / 4)) = q11EdgeS003G011082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G011082P03AtanReduced = N3.frac (1222660161718750000) (8652985342453088559) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G011082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G011082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G011082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G011082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8652985342453088559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34611941369812354236 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1222660161718750000 : Int) * 4 - (1 : Int) * 8652985342453088559) * (34611941369812354236 : Int) = (-3762344695578088559 : Int) * 8652985342453088559 * 4 := rfl
  have hBridge16 : (q11EdgeS003G011082P03AtanReduced - ((q11EdgeS003G011082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3762344695578088559) (34611941369812354236) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8652985342453088559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8652985342453088559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1222660161718750000 : Int) * (1 : Int) * (8652985342453088559 : Int) = (305665040429687500 : Int) * 8652985342453088559 * 4 := rfl
  have hBridge22 : (q11EdgeS003G011082P03AtanReduced * ((q11EdgeS003G011082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (305665040429687500) (8652985342453088559) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8652985342453088559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8652985342453088559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8652985342453088559 + (305665040429687500 : Int) * 1) * (8652985342453088559 : Int) = (8958650382882776059 : Int) * 1 * 8652985342453088559 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G011082P03AtanReduced * ((q11EdgeS003G011082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8958650382882776059) (8652985342453088559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34611941369812354236 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8652985342453088559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35834601531531104236 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8958650382882776059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3762344695578088559 : Int) * 8652985342453088559 * (35834601531531104236 : Int) = (-3762344695578088559 : Int) * 34611941369812354236 * (8958650382882776059 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G011082P03AtanReduced - ((q11EdgeS003G011082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G011082P03AtanReduced * ((q11EdgeS003G011082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3762344695578088559) (35834601531531104236) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G011082P03AtanRatio = N3.frac (-3762344695578088559) (35834601531531104236) := rfl
  have hInt35 : (35834601531531104236 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (35834601531531104236 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3762344695578088559 : Int) * 35834601531531104236 = (-3762344695578088559 : Int) * 35834601531531104236 := rfl
  have hBridge38 : ((q11EdgeS003G011082P03AtanReduced - ((q11EdgeS003G011082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G011082P03AtanReduced * ((q11EdgeS003G011082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G011082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G011082P03AtanDown_exact : rdn q11EdgeS003G011082P03AtanRatio = q11EdgeS003G011082P03AtanDown := by
  have hBridge1 : q11EdgeS003G011082P03AtanRatio = N3.frac (-3762344695578088559) (35834601531531104236) := rfl
  have hInt2 : 0 < (35834601531531104236 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-115439869950 : Int) * 35834601531531104236 ≤ (-3762344695578088559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20558156558961893416 rfl
  have hInt4 : (-3762344695578088559 : Int) * 1099511627776 < ((-115439869950 : Int)+1) * 35834601531531104236 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15276444972569210819 rfl
  have hBridge5 : (rdn q11EdgeS003G011082P03AtanRatio) = N3.frac (-115439869950) 1099511627776 := root129_rdn_cert (-115439869950 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G011082P03AtanDown = N3.frac (-57719934975) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-115439869950 : Int) * 549755813888 = (-57719934975 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G011082P03AtanRatio) = q11EdgeS003G011082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G011082P03AtanUp_exact : rup q11EdgeS003G011082P03AtanRatio = q11EdgeS003G011082P03AtanUp := by
  have hBridge1 : q11EdgeS003G011082P03AtanRatio = N3.frac (-3762344695578088559) (35834601531531104236) := rfl
  have hInt2 : 0 < (35834601531531104236 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-115439869949 : Int)-1) * 35834601531531104236 < (-3762344695578088559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20558156558961893415 rfl
  have hInt4 : (-3762344695578088559 : Int) * 1099511627776 ≤ (-115439869949 : Int) * 35834601531531104236 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15276444972569210820 rfl
  have hBridge5 : (rup q11EdgeS003G011082P03AtanRatio) = N3.frac (-115439869949) 1099511627776 := root129_rup_cert (-115439869949 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G011082P03AtanUp = N3.frac (-115439869949) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-115439869949 : Int) * 1099511627776 = (-115439869949 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G011082P03AtanRatio) = q11EdgeS003G011082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G011082P03AtanH0 : Rat := ((193464291938353972715492188891134363605770971490993530470082698409360762036144876110397436220053045016485963620974714873 : Rat) / (77 * 2 ^ 390))
def q11EdgeS003G011082P03AtanH1 : Rat := ((638248770751248413839023552217848033708718081842111436680269336118437734566602812767313259626517 : Rat) / (231 * 2 ^ 312))
def q11EdgeS003G011082P03AtanH2 : Rat := ((2109142464560704770540761433134493784507104245267796682331371990346211293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G011082P03AtanH3 : Rat := ((996245384334316192739055799984515012067908337671 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G011082P03AtanH4 : Rat := ((3294561685898566176186359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G011082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G011082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G011082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G011082P03AtanP1 : Rat := ((3331590893518228250625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G011082P03AtanP2 : Rat := ((11099497881773586489823703635995847812890625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G011082P03AtanP3 : Rat := ((36978986065541744807531907008168225859180954246916165918212890625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G011082P03AtanP4 : Rat := ((123198853227496333370735289199853575377127564880788805222292578206282791259918212890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G011082P03AtanP5 : Rat := ((410448177504615567635925242203271387151920810029943006720578163333974569799926445289910910225009918212890625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G011082P03AtanP6 : Rat := ((1367445410435530531602310480032345113413097329768798200989666322899394034012168936133382771283248926320749556493818759918212890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G011082P03AtanH6_exact : hsum (-q11EdgeS003G011082P03AtanDown ^ 2) 6 0 = q11EdgeS003G011082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G011082P03AtanDown = N3.frac (-57719934975) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57719934975 : Int) * (-57719934975 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3331590893518228250625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanDown) = N3.frac (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P03AtanDown ^ 2) = (q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanDown) := pow_two q11EdgeS003G011082P03AtanDown
  have hBridge8 : (q11EdgeS003G011082P03AtanDown ^ 2) = N3.frac (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P03AtanDown ^ 2)) = N3.frac (-3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G011082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G011082P03AtanH5_exact : hsum (-q11EdgeS003G011082P03AtanDown ^ 2) 5 1 = q11EdgeS003G011082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G011082P03AtanDown = N3.frac (-57719934975) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57719934975 : Int) * (-57719934975 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3331590893518228250625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanDown) = N3.frac (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P03AtanDown ^ 2) = (q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanDown) := pow_two q11EdgeS003G011082P03AtanDown
  have hBridge8 : (q11EdgeS003G011082P03AtanDown ^ 2) = N3.frac (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P03AtanDown ^ 2)) = N3.frac (-3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3331590893518228250625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P03AtanDown ^ 2)) * q11EdgeS003G011082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G011082P03AtanDown ^ 2)) * q11EdgeS003G011082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G011082P03AtanDown ^ 2)) * q11EdgeS003G011082P03AtanH6)) = q11EdgeS003G011082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P03AtanDown ^ 2) 5 0 q11EdgeS003G011082P03AtanH6 q11EdgeS003G011082P03AtanH5 q11EdgeS003G011082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_877cb02c5711bfb3 : q11EdgeS003G011082P03AtanH4 = N3.frac (3294561685898566176186359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G011082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P03AtanH4_exact : hsum (-q11EdgeS003G011082P03AtanDown ^ 2) 4 2 = q11EdgeS003G011082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G011082P03AtanDown = N3.frac (-57719934975) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57719934975 : Int) * (-57719934975 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3331590893518228250625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanDown) = N3.frac (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P03AtanDown ^ 2) = (q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanDown) := pow_two q11EdgeS003G011082P03AtanDown
  have hBridge8 : (q11EdgeS003G011082P03AtanDown ^ 2) = N3.frac (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P03AtanDown ^ 2)) = N3.frac (-3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P03AtanH4 = N3.frac (3294561685898566176186359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_877cb02c5711bfb3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3331590893518228250625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3331590893518228250625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P03AtanDown ^ 2)) * q11EdgeS003G011082P03AtanH5) = N3.frac (-3331590893518228250625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3331590893518228250625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3294561685898566176186359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G011082P03AtanDown ^ 2)) * q11EdgeS003G011082P03AtanH5)) = N3.frac (3294561685898566176186359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3294561685898566176186359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3294561685898566176186359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G011082P03AtanDown ^ 2)) * q11EdgeS003G011082P03AtanH5)) = q11EdgeS003G011082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P03AtanDown ^ 2) 4 1 q11EdgeS003G011082P03AtanH5 q11EdgeS003G011082P03AtanH4 q11EdgeS003G011082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5ace01fb9fec63d2 : q11EdgeS003G011082P03AtanH3 = N3.frac (996245384334316192739055799984515012067908337671) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G011082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P03AtanH3_exact : hsum (-q11EdgeS003G011082P03AtanDown ^ 2) 3 3 = q11EdgeS003G011082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G011082P03AtanDown = N3.frac (-57719934975) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57719934975 : Int) * (-57719934975 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3331590893518228250625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanDown) = N3.frac (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P03AtanDown ^ 2) = (q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanDown) := pow_two q11EdgeS003G011082P03AtanDown
  have hBridge8 : (q11EdgeS003G011082P03AtanDown ^ 2) = N3.frac (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P03AtanDown ^ 2)) = N3.frac (-3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P03AtanH3 = N3.frac (996245384334316192739055799984515012067908337671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5ace01fb9fec63d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P03AtanH4 = N3.frac (3294561685898566176186359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_877cb02c5711bfb3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3331590893518228250625 : Int) * (3294561685898566176186359 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1219570190097080503711074643989937706506469375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P03AtanDown ^ 2)) * q11EdgeS003G011082P03AtanH4) = N3.frac (-1219570190097080503711074643989937706506469375) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1219570190097080503711074643989937706506469375 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (996245384334316192739055799984515012067908337671 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G011082P03AtanDown ^ 2)) * q11EdgeS003G011082P03AtanH4)) = N3.frac (996245384334316192739055799984515012067908337671) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (996245384334316192739055799984515012067908337671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (996245384334316192739055799984515012067908337671 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G011082P03AtanDown ^ 2)) * q11EdgeS003G011082P03AtanH4)) = q11EdgeS003G011082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P03AtanDown ^ 2) 3 2 q11EdgeS003G011082P03AtanH4 q11EdgeS003G011082P03AtanH3 q11EdgeS003G011082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_80672d087468d87b : q11EdgeS003G011082P03AtanH2 = N3.frac (2109142464560704770540761433134493784507104245267796682331371990346211293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G011082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P03AtanH2_exact : hsum (-q11EdgeS003G011082P03AtanDown ^ 2) 2 4 = q11EdgeS003G011082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G011082P03AtanDown = N3.frac (-57719934975) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57719934975 : Int) * (-57719934975 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3331590893518228250625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanDown) = N3.frac (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P03AtanDown ^ 2) = (q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanDown) := pow_two q11EdgeS003G011082P03AtanDown
  have hBridge8 : (q11EdgeS003G011082P03AtanDown ^ 2) = N3.frac (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P03AtanDown ^ 2)) = N3.frac (-3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P03AtanH2 = N3.frac (2109142464560704770540761433134493784507104245267796682331371990346211293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_80672d087468d87b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P03AtanH3 = N3.frac (996245384334316192739055799984515012067908337671) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5ace01fb9fec63d2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3331590893518228250625 : Int) * (996245384334316192739055799984515012067908337671 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-3319082050157775197828674489366010969567463632136475331737094116794375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P03AtanDown ^ 2)) * q11EdgeS003G011082P03AtanH3) = N3.frac (-3319082050157775197828674489366010969567463632136475331737094116794375) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-3319082050157775197828674489366010969567463632136475331737094116794375 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2109142464560704770540761433134493784507104245267796682331371990346211293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G011082P03AtanDown ^ 2)) * q11EdgeS003G011082P03AtanH3)) = N3.frac (2109142464560704770540761433134493784507104245267796682331371990346211293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2109142464560704770540761433134493784507104245267796682331371990346211293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2109142464560704770540761433134493784507104245267796682331371990346211293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G011082P03AtanDown ^ 2)) * q11EdgeS003G011082P03AtanH3)) = q11EdgeS003G011082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P03AtanDown ^ 2) 2 3 q11EdgeS003G011082P03AtanH3 q11EdgeS003G011082P03AtanH2 q11EdgeS003G011082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9dea3b39debadaf3 : q11EdgeS003G011082P03AtanH1 = N3.frac (638248770751248413839023552217848033708718081842111436680269336118437734566602812767313259626517) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G011082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P03AtanH1_exact : hsum (-q11EdgeS003G011082P03AtanDown ^ 2) 1 5 = q11EdgeS003G011082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G011082P03AtanDown = N3.frac (-57719934975) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57719934975 : Int) * (-57719934975 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3331590893518228250625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanDown) = N3.frac (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P03AtanDown ^ 2) = (q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanDown) := pow_two q11EdgeS003G011082P03AtanDown
  have hBridge8 : (q11EdgeS003G011082P03AtanDown ^ 2) = N3.frac (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P03AtanDown ^ 2)) = N3.frac (-3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P03AtanH1 = N3.frac (638248770751248413839023552217848033708718081842111436680269336118437734566602812767313259626517) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9dea3b39debadaf3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P03AtanH2 = N3.frac (2109142464560704770540761433134493784507104245267796682331371990346211293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_80672d087468d87b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3331590893518228250625 : Int) * (2109142464560704770540761433134493784507104245267796682331371990346211293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-1405359965612607293784690113654187753875545924325176426788090828113097442785159223093601861625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P03AtanDown ^ 2)) * q11EdgeS003G011082P03AtanH2) = N3.frac (-1405359965612607293784690113654187753875545924325176426788090828113097442785159223093601861625) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-1405359965612607293784690113654187753875545924325176426788090828113097442785159223093601861625 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (638248770751248413839023552217848033708718081842111436680269336118437734566602812767313259626517 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G011082P03AtanDown ^ 2)) * q11EdgeS003G011082P03AtanH2)) = N3.frac (638248770751248413839023552217848033708718081842111436680269336118437734566602812767313259626517) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (638248770751248413839023552217848033708718081842111436680269336118437734566602812767313259626517 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (638248770751248413839023552217848033708718081842111436680269336118437734566602812767313259626517 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G011082P03AtanDown ^ 2)) * q11EdgeS003G011082P03AtanH2)) = q11EdgeS003G011082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P03AtanDown ^ 2) 1 4 q11EdgeS003G011082P03AtanH2 q11EdgeS003G011082P03AtanH1 q11EdgeS003G011082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cc74dede7201e2b0 : q11EdgeS003G011082P03AtanH0 = N3.frac (193464291938353972715492188891134363605770971490993530470082698409360762036144876110397436220053045016485963620974714873) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G011082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P03AtanH0_exact : hsum (-q11EdgeS003G011082P03AtanDown ^ 2) 0 6 = q11EdgeS003G011082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G011082P03AtanDown = N3.frac (-57719934975) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57719934975 : Int) * (-57719934975 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3331590893518228250625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanDown) = N3.frac (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082P03AtanDown ^ 2) = (q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanDown) := pow_two q11EdgeS003G011082P03AtanDown
  have hBridge8 : (q11EdgeS003G011082P03AtanDown ^ 2) = N3.frac (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082P03AtanDown ^ 2)) = N3.frac (-3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082P03AtanH0 = N3.frac (193464291938353972715492188891134363605770971490993530470082698409360762036144876110397436220053045016485963620974714873) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cc74dede7201e2b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082P03AtanH1 = N3.frac (638248770751248413839023552217848033708718081842111436680269336118437734566602812767313259626517) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9dea3b39debadaf3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3331590893518228250625 : Int) * (638248770751248413839023552217848033708718081842111436680269336118437734566602812767313259626517 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-708794597478020842618920722373365225661983633860190709566491486762154853793377782652067884019819261409099115257274375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082P03AtanDown ^ 2)) * q11EdgeS003G011082P03AtanH1) = N3.frac (-708794597478020842618920722373365225661983633860190709566491486762154853793377782652067884019819261409099115257274375) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-708794597478020842618920722373365225661983633860190709566491486762154853793377782652067884019819261409099115257274375 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193464291938353972715492188891134363605770971490993530470082698409360762036144876110397436220053045016485963620974714873 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G011082P03AtanDown ^ 2)) * q11EdgeS003G011082P03AtanH1)) = N3.frac (193464291938353972715492188891134363605770971490993530470082698409360762036144876110397436220053045016485963620974714873) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193464291938353972715492188891134363605770971490993530470082698409360762036144876110397436220053045016485963620974714873 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193464291938353972715492188891134363605770971490993530470082698409360762036144876110397436220053045016485963620974714873 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G011082P03AtanDown ^ 2)) * q11EdgeS003G011082P03AtanH1)) = q11EdgeS003G011082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082P03AtanDown ^ 2) 0 5 q11EdgeS003G011082P03AtanH1 q11EdgeS003G011082P03AtanH0 q11EdgeS003G011082P03AtanH1_exact hBridge33
theorem q11EdgeS003G011082P03AtanP0_exact : (q11EdgeS003G011082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G011082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G011082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G011082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_89f385da34fccbe0 : q11EdgeS003G011082P03AtanP1 = N3.frac (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G011082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P03AtanP1_exact : (q11EdgeS003G011082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G011082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G011082P03AtanP1 = N3.frac (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_89f385da34fccbe0
  have hBridge2 : q11EdgeS003G011082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G011082P03AtanDown = N3.frac (-57719934975) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57719934975 : Int) * (-57719934975 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3331590893518228250625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanDown) = N3.frac (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P03AtanDown ^ 2) = (q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanDown) := pow_two q11EdgeS003G011082P03AtanDown
  have hBridge10 : (q11EdgeS003G011082P03AtanDown ^ 2) = N3.frac (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3331590893518228250625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3331590893518228250625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P03AtanP0 * (q11EdgeS003G011082P03AtanDown ^ 2)) = N3.frac (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3331590893518228250625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3331590893518228250625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P03AtanP0 * (q11EdgeS003G011082P03AtanDown ^ 2)) = q11EdgeS003G011082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P03AtanDown ^ 2) 0 q11EdgeS003G011082P03AtanP0 q11EdgeS003G011082P03AtanP1 q11EdgeS003G011082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e8e3292ece389c99 : q11EdgeS003G011082P03AtanP2 = N3.frac (11099497881773586489823703635995847812890625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G011082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P03AtanP2_exact : (q11EdgeS003G011082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G011082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G011082P03AtanP2 = N3.frac (11099497881773586489823703635995847812890625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e8e3292ece389c99
  have hBridge2 : q11EdgeS003G011082P03AtanP1 = N3.frac (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_89f385da34fccbe0
  have hBridge3 : q11EdgeS003G011082P03AtanDown = N3.frac (-57719934975) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57719934975 : Int) * (-57719934975 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3331590893518228250625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanDown) = N3.frac (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P03AtanDown ^ 2) = (q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanDown) := pow_two q11EdgeS003G011082P03AtanDown
  have hBridge10 : (q11EdgeS003G011082P03AtanDown ^ 2) = N3.frac (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3331590893518228250625 : Int) * (3331590893518228250625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (11099497881773586489823703635995847812890625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P03AtanP1 * (q11EdgeS003G011082P03AtanDown ^ 2)) = N3.frac (11099497881773586489823703635995847812890625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11099497881773586489823703635995847812890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (11099497881773586489823703635995847812890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P03AtanP1 * (q11EdgeS003G011082P03AtanDown ^ 2)) = q11EdgeS003G011082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P03AtanDown ^ 2) 1 q11EdgeS003G011082P03AtanP1 q11EdgeS003G011082P03AtanP2 q11EdgeS003G011082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a04b1b13c8e6c0f4 : q11EdgeS003G011082P03AtanP3 = N3.frac (36978986065541744807531907008168225859180954246916165918212890625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G011082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P03AtanP3_exact : (q11EdgeS003G011082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G011082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G011082P03AtanP3 = N3.frac (36978986065541744807531907008168225859180954246916165918212890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a04b1b13c8e6c0f4
  have hBridge2 : q11EdgeS003G011082P03AtanP2 = N3.frac (11099497881773586489823703635995847812890625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e8e3292ece389c99
  have hBridge3 : q11EdgeS003G011082P03AtanDown = N3.frac (-57719934975) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57719934975 : Int) * (-57719934975 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3331590893518228250625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanDown) = N3.frac (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P03AtanDown ^ 2) = (q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanDown) := pow_two q11EdgeS003G011082P03AtanDown
  have hBridge10 : (q11EdgeS003G011082P03AtanDown ^ 2) = N3.frac (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11099497881773586489823703635995847812890625 : Int) * (3331590893518228250625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (36978986065541744807531907008168225859180954246916165918212890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P03AtanP2 * (q11EdgeS003G011082P03AtanDown ^ 2)) = N3.frac (36978986065541744807531907008168225859180954246916165918212890625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36978986065541744807531907008168225859180954246916165918212890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (36978986065541744807531907008168225859180954246916165918212890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P03AtanP2 * (q11EdgeS003G011082P03AtanDown ^ 2)) = q11EdgeS003G011082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P03AtanDown ^ 2) 2 q11EdgeS003G011082P03AtanP2 q11EdgeS003G011082P03AtanP3 q11EdgeS003G011082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_faef61970773e732 : q11EdgeS003G011082P03AtanP4 = N3.frac (123198853227496333370735289199853575377127564880788805222292578206282791259918212890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G011082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P03AtanP4_exact : (q11EdgeS003G011082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G011082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G011082P03AtanP4 = N3.frac (123198853227496333370735289199853575377127564880788805222292578206282791259918212890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_faef61970773e732
  have hBridge2 : q11EdgeS003G011082P03AtanP3 = N3.frac (36978986065541744807531907008168225859180954246916165918212890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a04b1b13c8e6c0f4
  have hBridge3 : q11EdgeS003G011082P03AtanDown = N3.frac (-57719934975) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57719934975 : Int) * (-57719934975 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3331590893518228250625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanDown) = N3.frac (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P03AtanDown ^ 2) = (q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanDown) := pow_two q11EdgeS003G011082P03AtanDown
  have hBridge10 : (q11EdgeS003G011082P03AtanDown ^ 2) = N3.frac (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36978986065541744807531907008168225859180954246916165918212890625 : Int) * (3331590893518228250625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (123198853227496333370735289199853575377127564880788805222292578206282791259918212890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P03AtanP3 * (q11EdgeS003G011082P03AtanDown ^ 2)) = N3.frac (123198853227496333370735289199853575377127564880788805222292578206282791259918212890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123198853227496333370735289199853575377127564880788805222292578206282791259918212890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (123198853227496333370735289199853575377127564880788805222292578206282791259918212890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P03AtanP3 * (q11EdgeS003G011082P03AtanDown ^ 2)) = q11EdgeS003G011082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P03AtanDown ^ 2) 3 q11EdgeS003G011082P03AtanP3 q11EdgeS003G011082P03AtanP4 q11EdgeS003G011082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_287fd5692181dc2c : q11EdgeS003G011082P03AtanP5 = N3.frac (410448177504615567635925242203271387151920810029943006720578163333974569799926445289910910225009918212890625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G011082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P03AtanP5_exact : (q11EdgeS003G011082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G011082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G011082P03AtanP5 = N3.frac (410448177504615567635925242203271387151920810029943006720578163333974569799926445289910910225009918212890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_287fd5692181dc2c
  have hBridge2 : q11EdgeS003G011082P03AtanP4 = N3.frac (123198853227496333370735289199853575377127564880788805222292578206282791259918212890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_faef61970773e732
  have hBridge3 : q11EdgeS003G011082P03AtanDown = N3.frac (-57719934975) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57719934975 : Int) * (-57719934975 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3331590893518228250625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanDown) = N3.frac (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P03AtanDown ^ 2) = (q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanDown) := pow_two q11EdgeS003G011082P03AtanDown
  have hBridge10 : (q11EdgeS003G011082P03AtanDown ^ 2) = N3.frac (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (123198853227496333370735289199853575377127564880788805222292578206282791259918212890625 : Int) * (3331590893518228250625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (410448177504615567635925242203271387151920810029943006720578163333974569799926445289910910225009918212890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P03AtanP4 * (q11EdgeS003G011082P03AtanDown ^ 2)) = N3.frac (410448177504615567635925242203271387151920810029943006720578163333974569799926445289910910225009918212890625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (410448177504615567635925242203271387151920810029943006720578163333974569799926445289910910225009918212890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (410448177504615567635925242203271387151920810029943006720578163333974569799926445289910910225009918212890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P03AtanP4 * (q11EdgeS003G011082P03AtanDown ^ 2)) = q11EdgeS003G011082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P03AtanDown ^ 2) 4 q11EdgeS003G011082P03AtanP4 q11EdgeS003G011082P03AtanP5 q11EdgeS003G011082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_14f4c88baad5b967 : q11EdgeS003G011082P03AtanP6 = N3.frac (1367445410435530531602310480032345113413097329768798200989666322899394034012168936133382771283248926320749556493818759918212890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G011082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P03AtanP6_exact : (q11EdgeS003G011082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G011082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G011082P03AtanP6 = N3.frac (1367445410435530531602310480032345113413097329768798200989666322899394034012168936133382771283248926320749556493818759918212890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_14f4c88baad5b967
  have hBridge2 : q11EdgeS003G011082P03AtanP5 = N3.frac (410448177504615567635925242203271387151920810029943006720578163333974569799926445289910910225009918212890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_287fd5692181dc2c
  have hBridge3 : q11EdgeS003G011082P03AtanDown = N3.frac (-57719934975) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57719934975 : Int) * (-57719934975 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3331590893518228250625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanDown) = N3.frac (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082P03AtanDown ^ 2) = (q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanDown) := pow_two q11EdgeS003G011082P03AtanDown
  have hBridge10 : (q11EdgeS003G011082P03AtanDown ^ 2) = N3.frac (3331590893518228250625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (410448177504615567635925242203271387151920810029943006720578163333974569799926445289910910225009918212890625 : Int) * (3331590893518228250625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1367445410435530531602310480032345113413097329768798200989666322899394034012168936133382771283248926320749556493818759918212890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082P03AtanP5 * (q11EdgeS003G011082P03AtanDown ^ 2)) = N3.frac (1367445410435530531602310480032345113413097329768798200989666322899394034012168936133382771283248926320749556493818759918212890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1367445410435530531602310480032345113413097329768798200989666322899394034012168936133382771283248926320749556493818759918212890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1367445410435530531602310480032345113413097329768798200989666322899394034012168936133382771283248926320749556493818759918212890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082P03AtanP5 * (q11EdgeS003G011082P03AtanDown ^ 2)) = q11EdgeS003G011082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082P03AtanDown ^ 2) 5 q11EdgeS003G011082P03AtanP5 q11EdgeS003G011082P03AtanP6 q11EdgeS003G011082P03AtanP5_exact hBridge19
def q11EdgeS003G011082P03AtanSeries : QI := ⟨((-43874245949331475661931723786757508744439462624256570252691672152889263079720392416489530368938128964429478281344432018179492473338324248706336619434135475 : Rat) / (1001 * 2 ^ 507)), ((-43874245948937866723560626190837840808274933405468244830417036929841679124034901528317093660622602666430534809910018512709969655956976027306232240333598797 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS003G011082P03AtanShifted : QI := ⟨((28072828331927019367647816096102951927431238776951856234668440159898521127649719837359076552189463123770282313193333487540658517470446339313027968562024808431457807962033 : Rat) / (477313995361328125 * 2 ^ 507)), ((28072828332114706735664022636943435434209302149439200342594362099366139863144009808231612052929038786733725464769127898801444781655941837472742837295411365668259792351311 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G011082P03AtanPositive : QI := ⟨((286073398046744029836234965913748275407389992744385758396117963294956466937321236131012717749858061792241383394793766719392853388099539057263365181077729695305656762175409 : Rat) / (477313995361328125 * 2 ^ 507)), ((286073398046931717205251130950225977545724209341520449535101276191482529231858731259192452325976384778641762997302858878855555414861843524868949945380705876091769615741007 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G011082P03AtanValue : QI := ⟨((786385207291 : Rat) / 549755813888), ((196596301823 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_8aab0d291b460e63 : q11EdgeS003G011082P03AtanSeries.lo = N3.frac (-43874245949331475661931723786757508744439462624256570252691672152889263079720392416489530368938128964429478281344432018179492473338324248706336619434135475) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G011082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_042aacc6ee54deaa : q11EdgeS003G011082P03AtanSeries.hi = N3.frac (-43874245948937866723560626190837840808274933405468244830417036929841679124034901528317093660622602666430534809910018512709969655956976027306232240333598797) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G011082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P03AtanSeries_exact : atser q11EdgeS003G011082P03AtanRatio = q11EdgeS003G011082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G011082P03AtanRatio q11EdgeS003G011082P03AtanDown q11EdgeS003G011082P03AtanUp q11EdgeS003G011082P03AtanH0 q11EdgeS003G011082P03AtanP6 q11EdgeS003G011082P03AtanSeries
    q11EdgeS003G011082P03AtanDown_exact q11EdgeS003G011082P03AtanUp_exact q11EdgeS003G011082P03AtanH0_exact q11EdgeS003G011082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P03AtanDown = N3.frac (-57719934975) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G011082P03AtanUp = N3.frac (-115439869949) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G011082P03AtanH0 = N3.frac (193464291938353972715492188891134363605770971490993530470082698409360762036144876110397436220053045016485963620974714873) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cc74dede7201e2b0
  have hBridge7 : q11EdgeS003G011082P03AtanP6 = N3.frac (1367445410435530531602310480032345113413097329768798200989666322899394034012168936133382771283248926320749556493818759918212890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_14f4c88baad5b967
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-57719934975 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57719934974 rfl
  have hBridge11 : q11EdgeS003G011082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-57719934975 : Int) * (193464291938353972715492188891134363605770971490993530470082698409360762036144876110397436220053045016485963620974714873 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (-11166746350666208013671133317916692821313107009202725376878854535060839116042730848771570940028171549402317623202876088588725383175 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanH0) = N3.frac (-11166746350666208013671133317916692821313107009202725376878854535060839116042730848771570940028171549402317623202876088588725383175) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G011082P03AtanDown) = N3.frac (57719934975) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-57719934975) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (57719934975 : Int) * (1367445410435530531602310480032345113413097329768798200989666322899394034012168936133382771283248926320749556493818759918212890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (78928860172201008713712543467227995842962978187601163945020520804700377110085329352333781485254425333972230394083307811914384365081787109375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G011082P03AtanDown) * q11EdgeS003G011082P03AtanP6) = N3.frac (78928860172201008713712543467227995842962978187601163945020520804700377110085329352333781485254425333972230394083307811914384365081787109375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (78928860172201008713712543467227995842962978187601163945020520804700377110085329352333781485254425333972230394083307811914384365081787109375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (78928860172201008713712543467227995842962978187601163945020520804700377110085329352333781485254425333972230394083307811914384365081787109375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G011082P03AtanDown) * q11EdgeS003G011082P03AtanP6) / (13 : Rat)) = N3.frac (78928860172201008713712543467227995842962978187601163945020520804700377110085329352333781485254425333972230394083307811914384365081787109375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-11166746350666208013671133317916692821313107009202725376878854535060839116042730848771570940028171549402317623202876088588725383175 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (78928860172201008713712543467227995842962978187601163945020520804700377110085329352333781485254425333972230394083307811914384365081787109375 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-43874245949331475661931723786757508744439462624256570252691672152889263079720392416489530368938128964429478281344432018179492473338324248706336619434135475 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanH0) - (((-q11EdgeS003G011082P03AtanDown) * q11EdgeS003G011082P03AtanP6) / (13 : Rat))) = N3.frac (-43874245949331475661931723786757508744439462624256570252691672152889263079720392416489530368938128964429478281344432018179492473338324248706336619434135475) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-11166746350666208013671133317916692821313107009202725376878854535060839116042730848771570940028171549402317623202876088588725383175 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (78928860172201008713712543467227995842962978187601163945020520804700377110085329352333781485254425333972230394083307811914384365081787109375 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-43874245949319320617465204831415597012745509512896753954050781573641729919516468558414577228217869562080749099843000294698803643935289433514114024219291725 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanH0) + (((-q11EdgeS003G011082P03AtanDown) * q11EdgeS003G011082P03AtanP6) / (13 : Rat))) = N3.frac (-43874245949319320617465204831415597012745509512896753954050781573641729919516468558414577228217869562080749099843000294698803643935289433514114024219291725) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-115439869949 : Int) * 549755813888 - (-57719934975 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G011082P03AtanUp - q11EdgeS003G011082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-43874245949319320617465204831415597012745509512896753954050781573641729919516468558414577228217869562080749099843000294698803643935289433514114024219291725 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-43874245948937866723560626190837840808274933405468244830417036929841679124034901528317093660622602666430534809910018512709969655956976027306232240333598797 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanH0) + (((-q11EdgeS003G011082P03AtanDown) * q11EdgeS003G011082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G011082P03AtanUp - q11EdgeS003G011082P03AtanDown)) = N3.frac (-43874245948937866723560626190837840808274933405468244830417036929841679124034901528317093660622602666430534809910018512709969655956976027306232240333598797) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G011082P03AtanSeries.lo = N3.frac (-43874245949331475661931723786757508744439462624256570252691672152889263079720392416489530368938128964429478281344432018179492473338324248706336619434135475) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8aab0d291b460e63
  have hBridge53 : q11EdgeS003G011082P03AtanSeries.hi = N3.frac (-43874245948937866723560626190837840808274933405468244830417036929841679124034901528317093660622602666430534809910018512709969655956976027306232240333598797) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_042aacc6ee54deaa
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-43874245949331475661931723786757508744439462624256570252691672152889263079720392416489530368938128964429478281344432018179492473338324248706336619434135475 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-43874245949331475661931723786757508744439462624256570252691672152889263079720392416489530368938128964429478281344432018179492473338324248706336619434135475 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanH0) - (((-q11EdgeS003G011082P03AtanDown) * q11EdgeS003G011082P03AtanP6) / (13 : Rat))) = q11EdgeS003G011082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-43874245948937866723560626190837840808274933405468244830417036929841679124034901528317093660622602666430534809910018512709969655956976027306232240333598797 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-43874245948937866723560626190837840808274933405468244830417036929841679124034901528317093660622602666430534809910018512709969655956976027306232240333598797 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G011082P03AtanDown * q11EdgeS003G011082P03AtanH0) + (((-q11EdgeS003G011082P03AtanDown) * q11EdgeS003G011082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G011082P03AtanUp - q11EdgeS003G011082P03AtanDown)) = q11EdgeS003G011082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_6e46c83e9c780782 : q11EdgeS003G011082P03AtanShifted.lo = N3.frac (28072828331927019367647816096102951927431238776951856234668440159898521127649719837359076552189463123770282313193333487540658517470446339313027968562024808431457807962033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G011082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2a9d2c515098d28e : q11EdgeS003G011082P03AtanShifted.hi = N3.frac (28072828332114706735664022636943435434209302149439200342594362099366139863144009808231612052929038786733725464769127898801444781655941837472742837295411365668259792351311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G011082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P03AtanShifted_exact : atanS q11EdgeS003G011082P03AtanReduced = q11EdgeS003G011082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G011082P03AtanReduced q11EdgeS003G011082P03AtanRatio q11EdgeS003G011082P03AtanIndex q11EdgeS003G011082P03AtanSeries q11EdgeS003G011082P03AtanShifted
    q11EdgeS003G011082P03AtanIndex_exact q11EdgeS003G011082P03AtanRatio_exact q11EdgeS003G011082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G011082P03AtanSeries.lo = N3.frac (-43874245949331475661931723786757508744439462624256570252691672152889263079720392416489530368938128964429478281344432018179492473338324248706336619434135475) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8aab0d291b460e63
  have hBridge9 : q11EdgeS003G011082P03AtanSeries.hi = N3.frac (-43874245948937866723560626190837840808274933405468244830417036929841679124034901528317093660622602666430534809910018512709969655956976027306232240333598797) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_042aacc6ee54deaa
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-43874245949331475661931723786757508744439462624256570252691672152889263079720392416489530368938128964429478281344432018179492473338324248706336619434135475 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (28072828331927019367647816096102951927431238776951856234668440159898521127649719837359076552189463123770282313193333487540658517470446339313027968562024808431457807962033 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G011082P03AtanSeries.lo) = N3.frac (28072828331927019367647816096102951927431238776951856234668440159898521127649719837359076552189463123770282313193333487540658517470446339313027968562024808431457807962033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-43874245948937866723560626190837840808274933405468244830417036929841679124034901528317093660622602666430534809910018512709969655956976027306232240333598797 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (28072828332114706735664022636943435434209302149439200342594362099366139863144009808231612052929038786733725464769127898801444781655941837472742837295411365668259792351311 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G011082P03AtanSeries.hi) = N3.frac (28072828332114706735664022636943435434209302149439200342594362099366139863144009808231612052929038786733725464769127898801444781655941837472742837295411365668259792351311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G011082P03AtanShifted.lo = N3.frac (28072828331927019367647816096102951927431238776951856234668440159898521127649719837359076552189463123770282313193333487540658517470446339313027968562024808431457807962033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6e46c83e9c780782
  have hBridge21 : q11EdgeS003G011082P03AtanShifted.hi = N3.frac (28072828332114706735664022636943435434209302149439200342594362099366139863144009808231612052929038786733725464769127898801444781655941837472742837295411365668259792351311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a9d2c515098d28e
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (28072828331927019367647816096102951927431238776951856234668440159898521127649719837359076552189463123770282313193333487540658517470446339313027968562024808431457807962033 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (28072828331927019367647816096102951927431238776951856234668440159898521127649719837359076552189463123770282313193333487540658517470446339313027968562024808431457807962033 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G011082P03AtanSeries.lo) = q11EdgeS003G011082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (28072828332114706735664022636943435434209302149439200342594362099366139863144009808231612052929038786733725464769127898801444781655941837472742837295411365668259792351311 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (28072828332114706735664022636943435434209302149439200342594362099366139863144009808231612052929038786733725464769127898801444781655941837472742837295411365668259792351311 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G011082P03AtanSeries.hi) = q11EdgeS003G011082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G011082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9128a40c7c734a4f : q11EdgeS003G011082P03AtanPositive.lo = N3.frac (286073398046744029836234965913748275407389992744385758396117963294956466937321236131012717749858061792241383394793766719392853388099539057263365181077729695305656762175409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G011082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e6af8ee9fa96fb72 : q11EdgeS003G011082P03AtanPositive.hi = N3.frac (286073398046931717205251130950225977545724209341520449535101276191482529231858731259192452325976384778641762997302858878855555414861843524868949945380705876091769615741007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G011082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082P03AtanPositive_exact : atanP q11EdgeS003G011082P03AtanMagnitude = q11EdgeS003G011082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G011082P03AtanMagnitude q11EdgeS003G011082P03AtanReduced q11EdgeS003G011082P03AtanShifted q11EdgeS003G011082P03AtanPositive
    q11EdgeS003G011082P03AtanReduced_exact q11EdgeS003G011082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P03AtanMagnitude = N3.frac (8652985342453088559) (1222660161718750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1222660161718750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1222660161718749999 rfl
  have hInt7 : (1 : Int) * 1222660161718750000 < (8652985342453088559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7430325180734338558 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G011082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G011082P03AtanShifted.lo = N3.frac (28072828331927019367647816096102951927431238776951856234668440159898521127649719837359076552189463123770282313193333487540658517470446339313027968562024808431457807962033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6e46c83e9c780782
  have hBridge24 : q11EdgeS003G011082P03AtanShifted.hi = N3.frac (28072828332114706735664022636943435434209302149439200342594362099366139863144009808231612052929038786733725464769127898801444781655941837472742837295411365668259792351311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a9d2c515098d28e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (28072828332114706735664022636943435434209302149439200342594362099366139863144009808231612052929038786733725464769127898801444781655941837472742837295411365668259792351311 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (286073398046744029836234965913748275407389992744385758396117963294956466937321236131012717749858061792241383394793766719392853388099539057263365181077729695305656762175409 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G011082P03AtanShifted.hi) = N3.frac (286073398046744029836234965913748275407389992744385758396117963294956466937321236131012717749858061792241383394793766719392853388099539057263365181077729695305656762175409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (28072828331927019367647816096102951927431238776951856234668440159898521127649719837359076552189463123770282313193333487540658517470446339313027968562024808431457807962033 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (286073398046931717205251130950225977545724209341520449535101276191482529231858731259192452325976384778641762997302858878855555414861843524868949945380705876091769615741007 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G011082P03AtanShifted.lo) = N3.frac (286073398046931717205251130950225977545724209341520449535101276191482529231858731259192452325976384778641762997302858878855555414861843524868949945380705876091769615741007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G011082P03AtanPositive.lo = N3.frac (286073398046744029836234965913748275407389992744385758396117963294956466937321236131012717749858061792241383394793766719392853388099539057263365181077729695305656762175409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9128a40c7c734a4f
  have hBridge46 : q11EdgeS003G011082P03AtanPositive.hi = N3.frac (286073398046931717205251130950225977545724209341520449535101276191482529231858731259192452325976384778641762997302858878855555414861843524868949945380705876091769615741007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e6af8ee9fa96fb72
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (286073398046744029836234965913748275407389992744385758396117963294956466937321236131012717749858061792241383394793766719392853388099539057263365181077729695305656762175409 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (286073398046744029836234965913748275407389992744385758396117963294956466937321236131012717749858061792241383394793766719392853388099539057263365181077729695305656762175409 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G011082P03AtanShifted.hi) = q11EdgeS003G011082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (286073398046931717205251130950225977545724209341520449535101276191482529231858731259192452325976384778641762997302858878855555414861843524868949945380705876091769615741007 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (286073398046931717205251130950225977545724209341520449535101276191482529231858731259192452325976384778641762997302858878855555414861843524868949945380705876091769615741007 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G011082P03AtanShifted.lo) = q11EdgeS003G011082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G011082P03AtanValue_exact : atanI q11EdgeS003G011082P03AtanArgument = q11EdgeS003G011082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G011082P03AtanArgument q11EdgeS003G011082P03AtanMagnitude q11EdgeS003G011082P03AtanPositive q11EdgeS003G011082P03AtanValue
    q11EdgeS003G011082P03AtanMagnitude_exact q11EdgeS003G011082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P03AtanArgument = N3.frac (8652985342453088559) (1222660161718750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1222660161718750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1222660161718749999 rfl
  have hInt7 : (0 : Int) * 1222660161718750000 ≤ (8652985342453088559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8652985342453088559 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G011082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G011082P03AtanPositive.lo = N3.frac (286073398046744029836234965913748275407389992744385758396117963294956466937321236131012717749858061792241383394793766719392853388099539057263365181077729695305656762175409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9128a40c7c734a4f
  have hBridge10 : q11EdgeS003G011082P03AtanPositive.hi = N3.frac (286073398046931717205251130950225977545724209341520449535101276191482529231858731259192452325976384778641762997302858878855555414861843524868949945380705876091769615741007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e6af8ee9fa96fb72
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1572770414582 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (286073398046744029836234965913748275407389992744385758396117963294956466937321236131012717749858061792241383394793766719392853388099539057263365181077729695305656762175409 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 158830097659455090688407354180199388419207587382046720126602069984098392675580275234005460548895593006086590658658362647337403715937919210381319848407172440225656428560384 rfl
  have hInt13 : (286073398046744029836234965913748275407389992744385758396117963294956466937321236131012717749858061792241383394793766719392853388099539057263365181077729695305656762175409 : Int) * 1099511627776 < ((1572770414582 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 41161601467988635622823290749270017792270604029641991682038961477341422400169189453381829637763956634296561856703431241836575397980005499480853986856827559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS003G011082P03AtanPositive.lo) = N3.frac (1572770414582) 1099511627776 := root129_rdn_cert (1572770414582 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1572770414584 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (286073398046931717205251130950225977545724209341520449535101276191482529231858731259192452325976384778641762997302858878855555414861843524868949945380705876091769615741007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 165202843151969771291833404898660402041049267712903820878465247597157399050400542230104852718634930984783212234131035762839124815953559847629784590637771359772639003410431 rfl
  have hInt17 : (286073398046931717205251130950225977545724209341520449535101276191482529231858731259192452325976384778641762997302858878855555414861843524868949945380705876091769615741007 : Int) * 1099511627776 ≤ (1572770414584 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 34788855975473955019397240030809004170428923698784890930175783864282416025348922457282437468024618655599940281230758126334854297964364862232389244626228640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS003G011082P03AtanPositive.hi) = N3.frac (1572770414584) 1099511627776 := root129_rup_cert (1572770414584 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G011082P03AtanValue.lo = N3.frac (786385207291) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G011082P03AtanValue.hi = N3.frac (196596301823) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1572770414582 : Int) * 549755813888 = (786385207291 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G011082P03AtanPositive.lo) = q11EdgeS003G011082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1572770414584 : Int) * 137438953472 = (196596301823 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G011082P03AtanPositive.hi) = q11EdgeS003G011082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G011082P03 : EV := ⟨⟨((-219213297571 : Rat) / 549755813888), ((-109606648783 : Rat) / 274877906944)⟩, ⟨((1253843262821 : Rat) / 2199023255552), ((626921631415 : Rat) / 1099511627776)⟩, ⟨((786385207291 : Rat) / 549755813888), ((196596301823 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G011082P03AtU_exact : edge q11EdgeS003G011082P03U q11EdgeS003G011082Y = q11EdgeS003G011082P03 := by
  refine q11Edge082_exact q11EdgeS003G011082P03U q11EdgeS003G011082Y q11EdgeS003G011082P03LogArgument q11EdgeS003G011082P03AtanArgument q11EdgeS003G011082P03LogValue q11EdgeS003G011082P03AtanValue q11EdgeS003G011082P03
    q11EdgeS003G011082P03LogArgument_exact q11EdgeS003G011082P03AtanArgument_exact q11EdgeS003G011082P03LogValue_exact q11EdgeS003G011082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082P03U = N3.frac (8652985342453088559) (4941193363063611250) := rfl
  have hBridge5 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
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
  have hInt17 : 0 < (4941193363063611250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4941193363063611249 rfl
  have hInt18 : (0 : Int) * 4941193363063611250 ≤ (8652985342453088559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8652985342453088559 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G011082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3952954690450889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3952954690450888 rfl
  have hInt22 : (0 : Int) * 3952954690450889 ≤ (978128129375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 978128129375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G011082P03LogValue.lo = N3.frac (1253843262821) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G011082P03LogValue.hi = N3.frac (626921631415) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1253843262821 : Int) * (2199023255552 : Int) = (1253843262821 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P03LogValue.lo) = N3.frac (1253843262821) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (626921631415 : Int) * (1099511627776 : Int) = (626921631415 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P03LogValue.hi) = N3.frac (626921631415) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G011082P03AtanValue.lo = N3.frac (786385207291) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G011082P03AtanValue.hi = N3.frac (196596301823) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1253843262821 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-945179992731 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P03LogValue.lo) - (1 : Rat)) = N3.frac (-945179992731) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4941193363063611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10865799115556077919440732160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8652985342453088559 : Int) * (-945179992731 : Int) * (10865799115556077919440732160000 : Int) = (-8178628623081259789904119264629 : Int) * 4941193363063611250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P03LogValue.lo) - (1 : Rat))) = N3.frac (-8178628623081259789904119264629) (10865799115556077919440732160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (271644977888901947986018304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (978128129375000 : Int) * (786385207291 : Int) * (271644977888901947986018304 : Int) = (96148186471964680159140625 : Int) * 3952954690450889 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G011082Y * q11EdgeS003G011082P03AtanValue.lo) = N3.frac (96148186471964680159140625) (271644977888901947986018304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10865799115556077919440732160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (271644977888901947986018304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10865799115556077919440732160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8178628623081259789904119264629 : Int) * 271644977888901947986018304 + (96148186471964680159140625 : Int) * 10865799115556077919440732160000) * (10865799115556077919440732160000 : Int) = (-4332701164202672583538494264629 : Int) * 10865799115556077919440732160000 * 271644977888901947986018304 := rfl
  have hBridge57 : ((q11EdgeS003G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P03AtanValue.lo)) = N3.frac (-4332701164202672583538494264629) (10865799115556077919440732160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((626921631415 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-472589996361 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P03LogValue.hi) - (1 : Rat)) = N3.frac (-472589996361) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4941193363063611250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5432899557778038959720366080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8652985342453088559 : Int) * (-472589996361 : Int) * (5432899557778038959720366080000 : Int) = (-4089314311501691460911020733799 : Int) * 4941193363063611250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P03LogValue.hi) - (1 : Rat))) = N3.frac (-4089314311501691460911020733799) (5432899557778038959720366080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (67911244472225486996504576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (978128129375000 : Int) * (196596301823 : Int) * (67911244472225486996504576 : Int) = (24037046618021736543828125 : Int) * 3952954690450889 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G011082Y * q11EdgeS003G011082P03AtanValue.hi) = N3.frac (24037046618021736543828125) (67911244472225486996504576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5432899557778038959720366080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (67911244472225486996504576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5432899557778038959720366080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4089314311501691460911020733799 : Int) * 67911244472225486996504576 + (24037046618021736543828125 : Int) * 5432899557778038959720366080000) * (5432899557778038959720366080000 : Int) = (-2166350582059952537404770733799 : Int) * 5432899557778038959720366080000 * 67911244472225486996504576 := rfl
  have hBridge77 : ((q11EdgeS003G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P03AtanValue.hi)) = N3.frac (-2166350582059952537404770733799) (5432899557778038959720366080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10865799115556077919440732160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-438426595142 : Int) * 10865799115556077919440732160000 ≤ (-4332701164202672583538494264629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10755454688070398918107275984896 rfl
  have hInt80 : (-4332701164202672583538494264629 : Int) * 1099511627776 < ((-438426595142 : Int)+1) * 10865799115556077919440732160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110344427485679001333456175103 rfl
  have hBridge81 : (rdn ((q11EdgeS003G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P03AtanValue.lo))) = N3.frac (-438426595142) 1099511627776 := root129_rdn_cert (-438426595142 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5432899557778038959720366080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-438426595132 : Int)-1) * 5432899557778038959720366080000 < (-2166350582059952537404770733799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1983550448800438143281818238975 rfl
  have hInt84 : (-2166350582059952537404770733799 : Int) * 1099511627776 ≤ (-438426595132 : Int) * 5432899557778038959720366080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3449349108977600816438547841024 rfl
  have hBridge85 : (rup ((q11EdgeS003G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P03AtanValue.hi))) = N3.frac (-438426595132) 1099511627776 := root129_rup_cert (-438426595132 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G011082P03.g.lo = N3.frac (-219213297571) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-438426595142 : Int) * 549755813888 = (-219213297571 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P03AtanValue.lo))) = q11EdgeS003G011082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G011082P03.g.hi = N3.frac (-109606648783) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-438426595132 : Int) * 274877906944 = (-109606648783 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G011082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082P03AtanValue.hi))) = q11EdgeS003G011082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G011082P03.l.lo = N3.frac (1253843262821) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1253843262821 : Int) * 2199023255552 = (1253843262821 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P03LogValue.lo) = q11EdgeS003G011082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G011082P03.l.hi = N3.frac (626921631415) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (626921631415 : Int) * 1099511627776 = (626921631415 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082P03LogValue.hi) = q11EdgeS003G011082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G011082P03.a.lo = N3.frac (786385207291) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (786385207291 : Int) * 549755813888 = (786385207291 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G011082P03AtanValue.lo = q11EdgeS003G011082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G011082P03.a.hi = N3.frac (196596301823) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (196596301823 : Int) * 137438953472 = (196596301823 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G011082P03AtanValue.hi = q11EdgeS003G011082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G011082P03_exact : edge (q11EdgeS003G011082X - pinnedEdge 3) q11EdgeS003G011082Y = q11EdgeS003G011082P03 := by
  rw [q11EdgeS003G011082P03U_exact]
  exact q11EdgeS003G011082P03AtU_exact

end Li2Lean.P0.Q11Data
end
