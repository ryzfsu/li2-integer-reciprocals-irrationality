/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G015.Coordinates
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
def q11EdgeS003G015082P03U : Rat := ((2212379086739280923439 : Rat) / 1268538329799689211250)
def q11EdgeS003G015082P03LogArgument : Rat := ((5016142292569522444832114127268820579586721 : Rat) / 1609189494170985073156308837089647126562500)
def q11EdgeS003G015082P03AtanArgument : Rat := ((2212379086739280923439 : Rat) / 348598722212500000000)
theorem q11EdgeS003G015082P03U_exact : q11EdgeS003G015082X - pinnedEdge 3 = q11EdgeS003G015082P03U := by
  have hBridge1 : q11EdgeS003G015082X = N3.frac (12020862171456346721881) (5074153319198756845000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5074153319198756845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1268538329799689211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12020862171456346721881 : Int) * 32 - (20 : Int) * 5074153319198756845000) * (1268538329799689211250 : Int) = (2212379086739280923439 : Int) * 5074153319198756845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G015082X - pinnedEdge 3) = N3.frac (2212379086739280923439) (1268538329799689211250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G015082P03U = N3.frac (2212379086739280923439) (1268538329799689211250) := rfl
  have hInt9 : (1268538329799689211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1268538329799689211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2212379086739280923439 : Int) * 1268538329799689211250 = (2212379086739280923439 : Int) * 1268538329799689211250 := rfl
  have hBridge12 : (q11EdgeS003G015082X - pinnedEdge 3) = q11EdgeS003G015082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G015082P03LogArgument_exact : q11EdgeS003G015082P03U ^ 2 + q11EdgeS003G015082Y ^ 2 = q11EdgeS003G015082P03LogArgument := by
  have hBridge1 : q11EdgeS003G015082P03U = N3.frac (2212379086739280923439) (1268538329799689211250) := rfl
  have hInt2 : (1268538329799689211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1268538329799689211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1609189494170985073156308837089647126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2212379086739280923439 : Int) * (2212379086739280923439 : Int) * (1609189494170985073156308837089647126562500 : Int) = (4894621223441334703936957877268820579586721 : Int) * 1268538329799689211250 * 1268538329799689211250 := rfl
  have hBridge6 : (q11EdgeS003G015082P03U * q11EdgeS003G015082P03U) = N3.frac (4894621223441334703936957877268820579586721) (1609189494170985073156308837089647126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P03U ^ 2) = (q11EdgeS003G015082P03U * q11EdgeS003G015082P03U) := pow_two q11EdgeS003G015082P03U
  have hBridge8 : (q11EdgeS003G015082P03U ^ 2) = N3.frac (4894621223441334703936957877268820579586721) (1609189494170985073156308837089647126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082Y = N3.frac (278878977770000000) (1014830663839751369) := rfl
  have hInt10 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1029881276269430446820037655737374161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (278878977770000000 : Int) * (278878977770000000 : Int) * (1029881276269430446820037655737374161 : Int) = (77773484242040154172900000000000000 : Int) * 1014830663839751369 * 1014830663839751369 := rfl
  have hBridge14 : (q11EdgeS003G015082Y * q11EdgeS003G015082Y) = N3.frac (77773484242040154172900000000000000) (1029881276269430446820037655737374161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G015082Y ^ 2) = (q11EdgeS003G015082Y * q11EdgeS003G015082Y) := pow_two q11EdgeS003G015082Y
  have hBridge16 : (q11EdgeS003G015082Y ^ 2) = N3.frac (77773484242040154172900000000000000) (1029881276269430446820037655737374161) := hBridge15.trans hBridge14
  have hInt17 : (1609189494170985073156308837089647126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1029881276269430446820037655737374161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1609189494170985073156308837089647126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4894621223441334703936957877268820579586721 : Int) * 1029881276269430446820037655737374161 + (77773484242040154172900000000000000 : Int) * 1609189494170985073156308837089647126562500) * (1609189494170985073156308837089647126562500 : Int) = (5016142292569522444832114127268820579586721 : Int) * 1609189494170985073156308837089647126562500 * 1029881276269430446820037655737374161 := rfl
  have hBridge21 : ((q11EdgeS003G015082P03U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = N3.frac (5016142292569522444832114127268820579586721) (1609189494170985073156308837089647126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G015082P03LogArgument = N3.frac (5016142292569522444832114127268820579586721) (1609189494170985073156308837089647126562500) := rfl
  have hInt23 : (1609189494170985073156308837089647126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1609189494170985073156308837089647126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5016142292569522444832114127268820579586721 : Int) * 1609189494170985073156308837089647126562500 = (5016142292569522444832114127268820579586721 : Int) * 1609189494170985073156308837089647126562500 := rfl
  have hBridge26 : ((q11EdgeS003G015082P03U ^ 2) + (q11EdgeS003G015082Y ^ 2)) = q11EdgeS003G015082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G015082P03AtanArgument_exact : q11EdgeS003G015082P03U / q11EdgeS003G015082Y = q11EdgeS003G015082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G015082P03U = N3.frac (2212379086739280923439) (1268538329799689211250) := rfl
  have hBridge2 : q11EdgeS003G015082Y = N3.frac (278878977770000000) (1014830663839751369) := rfl
  have hInt3 : (1268538329799689211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (348598722212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (278878977770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2212379086739280923439 : Int) * 1014830663839751369 * (348598722212500000000 : Int) = (2212379086739280923439 : Int) * 1268538329799689211250 * (278878977770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G015082P03U / q11EdgeS003G015082Y) = N3.frac (2212379086739280923439) (348598722212500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G015082P03AtanArgument = N3.frac (2212379086739280923439) (348598722212500000000) := rfl
  have hInt10 : (348598722212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (348598722212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2212379086739280923439 : Int) * 348598722212500000000 = (2212379086739280923439 : Int) * 348598722212500000000 := rfl
  have hBridge13 : (q11EdgeS003G015082P03U / q11EdgeS003G015082Y) = q11EdgeS003G015082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G015082P03LogK : Int := 2
def q11EdgeS003G015082P03LogDown : Rat := ((428422724393 : Rat) / 549755813888)
def q11EdgeS003G015082P03LogUp : Rat := ((856845448787 : Rat) / 1099511627776)
def q11EdgeS003G015082P03LogY : Rat := ((-121333089495 : Rat) / 978178538281)
theorem q11EdgeS003G015082P03LogK_exact : logRed q11EdgeS003G015082P03LogArgument = q11EdgeS003G015082P03LogK := by
  have hBridge1 : q11EdgeS003G015082P03LogArgument = N3.frac (5016142292569522444832114127268820579586721) (1609189494170985073156308837089647126562500) := rfl
  have hInt2 : (1609189494170985073156308837089647126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-342227660001754480409916702309556095191319 : Int) * 5016142292569522444832114127268820579586721 + (1066787128079211224244550565578459508315326 : Int) * 1609189494170985073156308837089647126562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G015082P03LogArgument.num = (5016142292569522444832114127268820579586721 : Int) ∧ q11EdgeS003G015082P03LogArgument.den = (1609189494170985073156308837089647126562500 : Nat) := N3.canonical hInt2 (-342227660001754480409916702309556095191319) (1066787128079211224244550565578459508315326) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 5016142292569522444832114127268820579586721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5016142292569522444832114127268820579586721 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5016142292569522444832114127268820579586721 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1609189494170985073156308837089647126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1609189494170985073156308837089647126562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1609189494170985073156308837089647126562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1609189494170985073156308837089647126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3218378988341970146312617674179294253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5016142292569522444832114127268820579586721 : Int) * 1 * (3218378988341970146312617674179294253125000 : Int) = (5016142292569522444832114127268820579586721 : Int) * 1609189494170985073156308837089647126562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G015082P03LogArgument / pow2z (1 : Int)) = N3.frac (5016142292569522444832114127268820579586721) (3218378988341970146312617674179294253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3218378988341970146312617674179294253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3218378988341970146312617674179294253124999 rfl
  have hInt41 : (4 : Int) * 3218378988341970146312617674179294253125000 < (5016142292569522444832114127268820579586721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2174910924340686749245871685089284726260162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G015082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G015082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G015082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5016142292569522444832114127268820579586721 : Int) - (Nat.log2 1609189494170985073156308837089647126562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G015082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G015082P03LogDown_exact : rdn (q11EdgeS003G015082P03LogArgument / pow2z q11EdgeS003G015082P03LogK) = q11EdgeS003G015082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G015082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G015082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G015082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P03LogArgument = N3.frac (5016142292569522444832114127268820579586721) (1609189494170985073156308837089647126562500) := rfl
  have hInt10 : (1609189494170985073156308837089647126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6436757976683940292625235348358588506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5016142292569522444832114127268820579586721 : Int) * 1 * (6436757976683940292625235348358588506250000 : Int) = (5016142292569522444832114127268820579586721 : Int) * 1609189494170985073156308837089647126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P03LogArgument / pow2z q11EdgeS003G015082P03LogK) = N3.frac (5016142292569522444832114127268820579586721) (6436757976683940292625235348358588506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6436757976683940292625235348358588506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (856845448786 : Int) * 6436757976683940292625235348358588506250000 ≤ (5016142292569522444832114127268820579586721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 535908851027014939560727497800748151862496 rfl
  have hInt18 : (5016142292569522444832114127268820579586721 : Int) * 1099511627776 < ((856845448786 : Int)+1) * 6436757976683940292625235348358588506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5900849125656925353064507850557840354387503 rfl
  have hBridge19 : (rdn (q11EdgeS003G015082P03LogArgument / pow2z q11EdgeS003G015082P03LogK)) = N3.frac (856845448786) 1099511627776 := root129_rdn_cert (856845448786 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G015082P03LogDown = N3.frac (428422724393) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (856845448786 : Int) * 549755813888 = (428422724393 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G015082P03LogArgument / pow2z q11EdgeS003G015082P03LogK)) = q11EdgeS003G015082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G015082P03LogUp_exact : rup (q11EdgeS003G015082P03LogArgument / pow2z q11EdgeS003G015082P03LogK) = q11EdgeS003G015082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G015082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G015082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G015082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P03LogArgument = N3.frac (5016142292569522444832114127268820579586721) (1609189494170985073156308837089647126562500) := rfl
  have hInt10 : (1609189494170985073156308837089647126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6436757976683940292625235348358588506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5016142292569522444832114127268820579586721 : Int) * 1 * (6436757976683940292625235348358588506250000 : Int) = (5016142292569522444832114127268820579586721 : Int) * 1609189494170985073156308837089647126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P03LogArgument / pow2z q11EdgeS003G015082P03LogK) = N3.frac (5016142292569522444832114127268820579586721) (6436757976683940292625235348358588506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6436757976683940292625235348358588506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((856845448787 : Int)-1) * 6436757976683940292625235348358588506250000 < (5016142292569522444832114127268820579586721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 535908851027014939560727497800748151862495 rfl
  have hInt18 : (5016142292569522444832114127268820579586721 : Int) * 1099511627776 ≤ (856845448787 : Int) * 6436757976683940292625235348358588506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5900849125656925353064507850557840354387504 rfl
  have hBridge19 : (rup (q11EdgeS003G015082P03LogArgument / pow2z q11EdgeS003G015082P03LogK)) = N3.frac (856845448787) 1099511627776 := root129_rup_cert (856845448787 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G015082P03LogUp = N3.frac (856845448787) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (856845448787 : Int) * 1099511627776 = (856845448787 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G015082P03LogArgument / pow2z q11EdgeS003G015082P03LogK)) = q11EdgeS003G015082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G015082P03LogY_exact : logCoordinate q11EdgeS003G015082P03LogDown = q11EdgeS003G015082P03LogY := by
  have hBridge1 : q11EdgeS003G015082P03LogDown = N3.frac (428422724393) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((428422724393 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-121333089495 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G015082P03LogDown - (1 : Rat)) = N3.frac (-121333089495) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((428422724393 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (978178538281 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G015082P03LogDown + (1 : Rat)) = N3.frac (978178538281) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-121333089495 : Int) * 549755813888 * (978178538281 : Int) = (-121333089495 : Int) * 549755813888 * (978178538281 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G015082P03LogDown - (1 : Rat)) / (q11EdgeS003G015082P03LogDown + (1 : Rat))) = N3.frac (-121333089495) (978178538281) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G015082P03LogDown = ((q11EdgeS003G015082P03LogDown - (1 : Rat)) / (q11EdgeS003G015082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G015082P03LogDown = N3.frac (-121333089495) (978178538281) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G015082P03LogY = N3.frac (-121333089495) (978178538281) := rfl
  have hInt23 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-121333089495 : Int) * 978178538281 = (-121333089495 : Int) * 978178538281 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G015082P03LogDown = q11EdgeS003G015082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G015082P03LogH0 : Rat := ((8867808586618955739647641572574074927087638843767993794829491811674966676613852855555807492559202176759745082589220311236 : Rat) / 8822140798721878927478971776019180518985128441495675775554851148729504901865999738206367192712474368333725369955243458811)
def q11EdgeS003G015082P03LogH1 : Rat := ((9306207199997361856937087972233396082943905385606837790781830564922175544247906485653117510370091 : Rat) / 27660433330469176276570080957605845914803261338451669543557182398582140349306568939636568073363553)
def q11EdgeS003G015082P03LogH2 : Rat := ((9743286863963965954519854217236160341902332949265159929959952164437331616 : Rat) / 48180518480917106742277153305799733389524765792846238749400587570921512455)
def q11EdgeS003G015082P03LogH3 : Rat := ((1456123033542244751959934038572451123932359755633 : Rat) / 10070828609324407506737448999952185910676145786731)
def q11EdgeS003G015082P03LogH4 : Rat := ((10657661247746706720979796 : Rat) / 94726492022601824461061139)
def q11EdgeS003G015082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082P03LogP1 : Rat := ((14721718606401679355025 : Rat) / 956833252753553782434961)
def q11EdgeS003G015082P03LogP2 : Rat := ((216728998726073404105196590494553299992750625 : Rat) / 915529873574946136976131727268380537334195071521)
def q11EdgeS003G015082P03LogP3 : Rat := ((3190623333092440694960732639183209611882657756497202158225665640625 : Rat) / 876009426925765577132311878287267879809541196233567977261828864925845681)
def q11EdgeS003G015082P03LogP4 : Rat := ((46971458888806327219519275450709831440259539062265484943306747474457095341677553437890625 : Rat) / 838194949408156856865760029018358967115250343589444531622944921169155768160805119382926305253441)
def q11EdgeS003G015082P03LogP5 : Rat := ((691500600293171657869160192488029565574789074953287500670626392767404833256560839418033651121920627646494140625 : Rat) / 802012799883807175225361070547198228998648040135970525050441013520864081987818158018760653882952215303065942723203950801)
def q11EdgeS003G015082P03LogP6 : Rat := ((10180077253673915765529443436790060519757465975198553398517650949351339028496992779497007241982800031814989726061329918858691650390625 : Rat) / 767392516062808220525512412905945290711025419418640392074990272579211791471423811093667646333285687045326531486775367959071416648262993026353761)
theorem q11EdgeS003G015082P03LogH6_exact : hsum (q11EdgeS003G015082P03LogY ^ 2) 6 0 = q11EdgeS003G015082P03LogH6 := by
  have hBridge1 : q11EdgeS003G015082P03LogY = N3.frac (-121333089495) (978178538281) := rfl
  have hInt2 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-121333089495 : Int) * (-121333089495 : Int) * (956833252753553782434961 : Int) = (14721718606401679355025 : Int) * 978178538281 * 978178538281 := rfl
  have hBridge6 : (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogY) = N3.frac (14721718606401679355025) (956833252753553782434961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P03LogY ^ 2) = (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogY) := pow_two q11EdgeS003G015082P03LogY
  have hBridge8 : (q11EdgeS003G015082P03LogY ^ 2) = N3.frac (14721718606401679355025) (956833252753553782434961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G015082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G015082P03LogH5_exact : hsum (q11EdgeS003G015082P03LogY ^ 2) 5 1 = q11EdgeS003G015082P03LogH5 := by
  have hBridge1 : q11EdgeS003G015082P03LogY = N3.frac (-121333089495) (978178538281) := rfl
  have hInt2 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-121333089495 : Int) * (-121333089495 : Int) * (956833252753553782434961 : Int) = (14721718606401679355025 : Int) * 978178538281 * 978178538281 := rfl
  have hBridge6 : (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogY) = N3.frac (14721718606401679355025) (956833252753553782434961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P03LogY ^ 2) = (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogY) := pow_two q11EdgeS003G015082P03LogY
  have hBridge8 : (q11EdgeS003G015082P03LogY ^ 2) = N3.frac (14721718606401679355025) (956833252753553782434961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14721718606401679355025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 956833252753553782434961 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G015082P03LogY ^ 2) * q11EdgeS003G015082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082P03LogY ^ 2) * q11EdgeS003G015082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G015082P03LogY ^ 2) * q11EdgeS003G015082P03LogH6)) = q11EdgeS003G015082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P03LogY ^ 2) 5 0 q11EdgeS003G015082P03LogH6 q11EdgeS003G015082P03LogH5 q11EdgeS003G015082P03LogH6_exact hBridge32
theorem q11EdgeS003G015082P03LogH4_exact : hsum (q11EdgeS003G015082P03LogY ^ 2) 4 2 = q11EdgeS003G015082P03LogH4 := by
  have hBridge1 : q11EdgeS003G015082P03LogY = N3.frac (-121333089495) (978178538281) := rfl
  have hInt2 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-121333089495 : Int) * (-121333089495 : Int) * (956833252753553782434961 : Int) = (14721718606401679355025 : Int) * 978178538281 * 978178538281 := rfl
  have hBridge6 : (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogY) = N3.frac (14721718606401679355025) (956833252753553782434961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P03LogY ^ 2) = (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogY) := pow_two q11EdgeS003G015082P03LogY
  have hBridge8 : (q11EdgeS003G015082P03LogY ^ 2) = N3.frac (14721718606401679355025) (956833252753553782434961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P03LogH4 = N3.frac (10657661247746706720979796) (94726492022601824461061139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10525165780289091606784571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14721718606401679355025 : Int) * (1 : Int) * (10525165780289091606784571 : Int) = (14721718606401679355025 : Int) * 956833252753553782434961 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G015082P03LogY ^ 2) * q11EdgeS003G015082P03LogH5) = N3.frac (14721718606401679355025) (10525165780289091606784571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10525165780289091606784571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (94726492022601824461061139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10525165780289091606784571 + (14721718606401679355025 : Int) * 9) * (94726492022601824461061139 : Int) = (10657661247746706720979796 : Int) * 9 * 10525165780289091606784571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082P03LogY ^ 2) * q11EdgeS003G015082P03LogH5)) = N3.frac (10657661247746706720979796) (94726492022601824461061139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (94726492022601824461061139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94726492022601824461061139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10657661247746706720979796 : Int) * 94726492022601824461061139 = (10657661247746706720979796 : Int) * 94726492022601824461061139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G015082P03LogY ^ 2) * q11EdgeS003G015082P03LogH5)) = q11EdgeS003G015082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P03LogY ^ 2) 4 1 q11EdgeS003G015082P03LogH5 q11EdgeS003G015082P03LogH4 q11EdgeS003G015082P03LogH5_exact hBridge32
theorem q11EdgeS003G015082P03LogH3_exact : hsum (q11EdgeS003G015082P03LogY ^ 2) 3 3 = q11EdgeS003G015082P03LogH3 := by
  have hBridge1 : q11EdgeS003G015082P03LogY = N3.frac (-121333089495) (978178538281) := rfl
  have hInt2 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-121333089495 : Int) * (-121333089495 : Int) * (956833252753553782434961 : Int) = (14721718606401679355025 : Int) * 978178538281 * 978178538281 := rfl
  have hBridge6 : (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogY) = N3.frac (14721718606401679355025) (956833252753553782434961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P03LogY ^ 2) = (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogY) := pow_two q11EdgeS003G015082P03LogY
  have hBridge8 : (q11EdgeS003G015082P03LogY ^ 2) = N3.frac (14721718606401679355025) (956833252753553782434961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P03LogH3 = N3.frac (1456123033542244751959934038572451123932359755633) (10070828609324407506737448999952185910676145786731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P03LogH4 = N3.frac (10657661247746706720979796) (94726492022601824461061139) := rfl
  have hInt19 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94726492022601824461061139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10070828609324407506737448999952185910676145786731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14721718606401679355025 : Int) * (10657661247746706720979796 : Int) * (10070828609324407506737448999952185910676145786731 : Int) = (17433232210186536711727038579281708121481786100 : Int) * 956833252753553782434961 * 94726492022601824461061139 := rfl
  have hBridge23 : ((q11EdgeS003G015082P03LogY ^ 2) * q11EdgeS003G015082P03LogH4) = N3.frac (17433232210186536711727038579281708121481786100) (10070828609324407506737448999952185910676145786731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10070828609324407506737448999952185910676145786731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10070828609324407506737448999952185910676145786731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10070828609324407506737448999952185910676145786731 + (17433232210186536711727038579281708121481786100 : Int) * 7) * (10070828609324407506737448999952185910676145786731 : Int) = (1456123033542244751959934038572451123932359755633 : Int) * 7 * 10070828609324407506737448999952185910676145786731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082P03LogY ^ 2) * q11EdgeS003G015082P03LogH4)) = N3.frac (1456123033542244751959934038572451123932359755633) (10070828609324407506737448999952185910676145786731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10070828609324407506737448999952185910676145786731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10070828609324407506737448999952185910676145786731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1456123033542244751959934038572451123932359755633 : Int) * 10070828609324407506737448999952185910676145786731 = (1456123033542244751959934038572451123932359755633 : Int) * 10070828609324407506737448999952185910676145786731 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G015082P03LogY ^ 2) * q11EdgeS003G015082P03LogH4)) = q11EdgeS003G015082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P03LogY ^ 2) 3 2 q11EdgeS003G015082P03LogH4 q11EdgeS003G015082P03LogH3 q11EdgeS003G015082P03LogH4_exact hBridge32
theorem q11EdgeS003G015082P03LogH2_exact : hsum (q11EdgeS003G015082P03LogY ^ 2) 2 4 = q11EdgeS003G015082P03LogH2 := by
  have hBridge1 : q11EdgeS003G015082P03LogY = N3.frac (-121333089495) (978178538281) := rfl
  have hInt2 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-121333089495 : Int) * (-121333089495 : Int) * (956833252753553782434961 : Int) = (14721718606401679355025 : Int) * 978178538281 * 978178538281 := rfl
  have hBridge6 : (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogY) = N3.frac (14721718606401679355025) (956833252753553782434961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P03LogY ^ 2) = (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogY) := pow_two q11EdgeS003G015082P03LogY
  have hBridge8 : (q11EdgeS003G015082P03LogY ^ 2) = N3.frac (14721718606401679355025) (956833252753553782434961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P03LogH2 = N3.frac (9743286863963965954519854217236160341902332949265159929959952164437331616) (48180518480917106742277153305799733389524765792846238749400587570921512455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P03LogH3 = N3.frac (1456123033542244751959934038572451123932359755633) (10070828609324407506737448999952185910676145786731) := rfl
  have hInt19 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10070828609324407506737448999952185910676145786731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9636103696183421348455430661159946677904953158569247749880117514184302491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14721718606401679355025 : Int) * (1456123033542244751959934038572451123932359755633 : Int) * (9636103696183421348455430661159946677904953158569247749880117514184302491 : Int) = (21436633556108921212884711215242732799475958139182436015966930050605825 : Int) * 956833252753553782434961 * 10070828609324407506737448999952185910676145786731 := rfl
  have hBridge23 : ((q11EdgeS003G015082P03LogY ^ 2) * q11EdgeS003G015082P03LogH3) = N3.frac (21436633556108921212884711215242732799475958139182436015966930050605825) (9636103696183421348455430661159946677904953158569247749880117514184302491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9636103696183421348455430661159946677904953158569247749880117514184302491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48180518480917106742277153305799733389524765792846238749400587570921512455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9636103696183421348455430661159946677904953158569247749880117514184302491 + (21436633556108921212884711215242732799475958139182436015966930050605825 : Int) * 5) * (48180518480917106742277153305799733389524765792846238749400587570921512455 : Int) = (9743286863963965954519854217236160341902332949265159929959952164437331616 : Int) * 5 * 9636103696183421348455430661159946677904953158569247749880117514184302491 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082P03LogY ^ 2) * q11EdgeS003G015082P03LogH3)) = N3.frac (9743286863963965954519854217236160341902332949265159929959952164437331616) (48180518480917106742277153305799733389524765792846238749400587570921512455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48180518480917106742277153305799733389524765792846238749400587570921512455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48180518480917106742277153305799733389524765792846238749400587570921512455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9743286863963965954519854217236160341902332949265159929959952164437331616 : Int) * 48180518480917106742277153305799733389524765792846238749400587570921512455 = (9743286863963965954519854217236160341902332949265159929959952164437331616 : Int) * 48180518480917106742277153305799733389524765792846238749400587570921512455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G015082P03LogY ^ 2) * q11EdgeS003G015082P03LogH3)) = q11EdgeS003G015082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P03LogY ^ 2) 2 3 q11EdgeS003G015082P03LogH3 q11EdgeS003G015082P03LogH2 q11EdgeS003G015082P03LogH3_exact hBridge32
theorem q11EdgeS003G015082P03LogH1_exact : hsum (q11EdgeS003G015082P03LogY ^ 2) 1 5 = q11EdgeS003G015082P03LogH1 := by
  have hBridge1 : q11EdgeS003G015082P03LogY = N3.frac (-121333089495) (978178538281) := rfl
  have hInt2 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-121333089495 : Int) * (-121333089495 : Int) * (956833252753553782434961 : Int) = (14721718606401679355025 : Int) * 978178538281 * 978178538281 := rfl
  have hBridge6 : (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogY) = N3.frac (14721718606401679355025) (956833252753553782434961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P03LogY ^ 2) = (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogY) := pow_two q11EdgeS003G015082P03LogY
  have hBridge8 : (q11EdgeS003G015082P03LogY ^ 2) = N3.frac (14721718606401679355025) (956833252753553782434961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P03LogH1 = N3.frac (9306207199997361856937087972233396082943905385606837790781830564922175544247906485653117510370091) (27660433330469176276570080957605845914803261338451669543557182398582140349306568939636568073363553) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P03LogH2 = N3.frac (9743286863963965954519854217236160341902332949265159929959952164437331616) (48180518480917106742277153305799733389524765792846238749400587570921512455) := rfl
  have hInt19 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48180518480917106742277153305799733389524765792846238749400587570921512455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9220144443489725425523360319201948638267753779483889847852394132860713449768856313212189357787851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14721718606401679355025 : Int) * (9743286863963965954519854217236160341902332949265159929959952164437331616 : Int) * (9220144443489725425523360319201948638267753779483889847852394132860713449768856313212189357787851 : Int) = (28687585502545477137909217677149148225383868707649314309812144020487364826350057480309384194080 : Int) * 956833252753553782434961 * 48180518480917106742277153305799733389524765792846238749400587570921512455 := rfl
  have hBridge23 : ((q11EdgeS003G015082P03LogY ^ 2) * q11EdgeS003G015082P03LogH2) = N3.frac (28687585502545477137909217677149148225383868707649314309812144020487364826350057480309384194080) (9220144443489725425523360319201948638267753779483889847852394132860713449768856313212189357787851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9220144443489725425523360319201948638267753779483889847852394132860713449768856313212189357787851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27660433330469176276570080957605845914803261338451669543557182398582140349306568939636568073363553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9220144443489725425523360319201948638267753779483889847852394132860713449768856313212189357787851 + (28687585502545477137909217677149148225383868707649314309812144020487364826350057480309384194080 : Int) * 3) * (27660433330469176276570080957605845914803261338451669543557182398582140349306568939636568073363553 : Int) = (9306207199997361856937087972233396082943905385606837790781830564922175544247906485653117510370091 : Int) * 3 * 9220144443489725425523360319201948638267753779483889847852394132860713449768856313212189357787851 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082P03LogY ^ 2) * q11EdgeS003G015082P03LogH2)) = N3.frac (9306207199997361856937087972233396082943905385606837790781830564922175544247906485653117510370091) (27660433330469176276570080957605845914803261338451669543557182398582140349306568939636568073363553) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27660433330469176276570080957605845914803261338451669543557182398582140349306568939636568073363553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27660433330469176276570080957605845914803261338451669543557182398582140349306568939636568073363553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9306207199997361856937087972233396082943905385606837790781830564922175544247906485653117510370091 : Int) * 27660433330469176276570080957605845914803261338451669543557182398582140349306568939636568073363553 = (9306207199997361856937087972233396082943905385606837790781830564922175544247906485653117510370091 : Int) * 27660433330469176276570080957605845914803261338451669543557182398582140349306568939636568073363553 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G015082P03LogY ^ 2) * q11EdgeS003G015082P03LogH2)) = q11EdgeS003G015082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P03LogY ^ 2) 1 4 q11EdgeS003G015082P03LogH2 q11EdgeS003G015082P03LogH1 q11EdgeS003G015082P03LogH2_exact hBridge32
theorem q11EdgeS003G015082P03LogH0_exact : hsum (q11EdgeS003G015082P03LogY ^ 2) 0 6 = q11EdgeS003G015082P03LogH0 := by
  have hBridge1 : q11EdgeS003G015082P03LogY = N3.frac (-121333089495) (978178538281) := rfl
  have hInt2 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-121333089495 : Int) * (-121333089495 : Int) * (956833252753553782434961 : Int) = (14721718606401679355025 : Int) * 978178538281 * 978178538281 := rfl
  have hBridge6 : (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogY) = N3.frac (14721718606401679355025) (956833252753553782434961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P03LogY ^ 2) = (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogY) := pow_two q11EdgeS003G015082P03LogY
  have hBridge8 : (q11EdgeS003G015082P03LogY ^ 2) = N3.frac (14721718606401679355025) (956833252753553782434961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G015082P03LogH0 = N3.frac (8867808586618955739647641572574074927087638843767993794829491811674966676613852855555807492559202176759745082589220311236) (8822140798721878927478971776019180518985128441495675775554851148729504901865999738206367192712474368333725369955243458811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G015082P03LogH1 = N3.frac (9306207199997361856937087972233396082943905385606837790781830564922175544247906485653117510370091) (27660433330469176276570080957605845914803261338451669543557182398582140349306568939636568073363553) := rfl
  have hInt19 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27660433330469176276570080957605845914803261338451669543557182398582140349306568939636568073363553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8822140798721878927478971776019180518985128441495675775554851148729504901865999738206367192712474368333725369955243458811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14721718606401679355025 : Int) * (9306207199997361856937087972233396082943905385606837790781830564922175544247906485653117510370091 : Int) * (8822140798721878927478971776019180518985128441495675775554851148729504901865999738206367192712474368333725369955243458811 : Int) = (45667787897076812168669796554894408102510402272318019274640662945461774747853117349440299846727808426019712633976852425 : Int) * 956833252753553782434961 * 27660433330469176276570080957605845914803261338451669543557182398582140349306568939636568073363553 := rfl
  have hBridge23 : ((q11EdgeS003G015082P03LogY ^ 2) * q11EdgeS003G015082P03LogH1) = N3.frac (45667787897076812168669796554894408102510402272318019274640662945461774747853117349440299846727808426019712633976852425) (8822140798721878927478971776019180518985128441495675775554851148729504901865999738206367192712474368333725369955243458811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8822140798721878927478971776019180518985128441495675775554851148729504901865999738206367192712474368333725369955243458811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8822140798721878927478971776019180518985128441495675775554851148729504901865999738206367192712474368333725369955243458811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8822140798721878927478971776019180518985128441495675775554851148729504901865999738206367192712474368333725369955243458811 + (45667787897076812168669796554894408102510402272318019274640662945461774747853117349440299846727808426019712633976852425 : Int) * 1) * (8822140798721878927478971776019180518985128441495675775554851148729504901865999738206367192712474368333725369955243458811 : Int) = (8867808586618955739647641572574074927087638843767993794829491811674966676613852855555807492559202176759745082589220311236 : Int) * 1 * 8822140798721878927478971776019180518985128441495675775554851148729504901865999738206367192712474368333725369955243458811 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082P03LogY ^ 2) * q11EdgeS003G015082P03LogH1)) = N3.frac (8867808586618955739647641572574074927087638843767993794829491811674966676613852855555807492559202176759745082589220311236) (8822140798721878927478971776019180518985128441495675775554851148729504901865999738206367192712474368333725369955243458811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8822140798721878927478971776019180518985128441495675775554851148729504901865999738206367192712474368333725369955243458811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8822140798721878927478971776019180518985128441495675775554851148729504901865999738206367192712474368333725369955243458811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8867808586618955739647641572574074927087638843767993794829491811674966676613852855555807492559202176759745082589220311236 : Int) * 8822140798721878927478971776019180518985128441495675775554851148729504901865999738206367192712474368333725369955243458811 = (8867808586618955739647641572574074927087638843767993794829491811674966676613852855555807492559202176759745082589220311236 : Int) * 8822140798721878927478971776019180518985128441495675775554851148729504901865999738206367192712474368333725369955243458811 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G015082P03LogY ^ 2) * q11EdgeS003G015082P03LogH1)) = q11EdgeS003G015082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G015082P03LogY ^ 2) 0 5 q11EdgeS003G015082P03LogH1 q11EdgeS003G015082P03LogH0 q11EdgeS003G015082P03LogH1_exact hBridge32
theorem q11EdgeS003G015082P03LogP0_exact : (q11EdgeS003G015082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G015082P03LogP0 := by
  have hBridge1 : q11EdgeS003G015082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G015082P03LogP1_exact : (q11EdgeS003G015082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G015082P03LogP1 := by
  have hBridge1 : q11EdgeS003G015082P03LogP1 = N3.frac (14721718606401679355025) (956833252753553782434961) := rfl
  have hBridge2 : q11EdgeS003G015082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082P03LogY = N3.frac (-121333089495) (978178538281) := rfl
  have hInt4 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-121333089495 : Int) * (-121333089495 : Int) * (956833252753553782434961 : Int) = (14721718606401679355025 : Int) * 978178538281 * 978178538281 := rfl
  have hBridge8 : (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogY) = N3.frac (14721718606401679355025) (956833252753553782434961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P03LogY ^ 2) = (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogY) := pow_two q11EdgeS003G015082P03LogY
  have hBridge10 : (q11EdgeS003G015082P03LogY ^ 2) = N3.frac (14721718606401679355025) (956833252753553782434961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (14721718606401679355025 : Int) * (956833252753553782434961 : Int) = (14721718606401679355025 : Int) * 1 * 956833252753553782434961 := rfl
  have hBridge15 : (q11EdgeS003G015082P03LogP0 * (q11EdgeS003G015082P03LogY ^ 2)) = N3.frac (14721718606401679355025) (956833252753553782434961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14721718606401679355025 : Int) * 956833252753553782434961 = (14721718606401679355025 : Int) * 956833252753553782434961 := rfl
  have hBridge19 : (q11EdgeS003G015082P03LogP0 * (q11EdgeS003G015082P03LogY ^ 2)) = q11EdgeS003G015082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P03LogY ^ 2) 0 q11EdgeS003G015082P03LogP0 q11EdgeS003G015082P03LogP1 q11EdgeS003G015082P03LogP0_exact hBridge19
theorem q11EdgeS003G015082P03LogP2_exact : (q11EdgeS003G015082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G015082P03LogP2 := by
  have hBridge1 : q11EdgeS003G015082P03LogP2 = N3.frac (216728998726073404105196590494553299992750625) (915529873574946136976131727268380537334195071521) := rfl
  have hBridge2 : q11EdgeS003G015082P03LogP1 = N3.frac (14721718606401679355025) (956833252753553782434961) := rfl
  have hBridge3 : q11EdgeS003G015082P03LogY = N3.frac (-121333089495) (978178538281) := rfl
  have hInt4 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-121333089495 : Int) * (-121333089495 : Int) * (956833252753553782434961 : Int) = (14721718606401679355025 : Int) * 978178538281 * 978178538281 := rfl
  have hBridge8 : (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogY) = N3.frac (14721718606401679355025) (956833252753553782434961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P03LogY ^ 2) = (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogY) := pow_two q11EdgeS003G015082P03LogY
  have hBridge10 : (q11EdgeS003G015082P03LogY ^ 2) = N3.frac (14721718606401679355025) (956833252753553782434961) := hBridge9.trans hBridge8
  have hInt11 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (915529873574946136976131727268380537334195071521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14721718606401679355025 : Int) * (14721718606401679355025 : Int) * (915529873574946136976131727268380537334195071521 : Int) = (216728998726073404105196590494553299992750625 : Int) * 956833252753553782434961 * 956833252753553782434961 := rfl
  have hBridge15 : (q11EdgeS003G015082P03LogP1 * (q11EdgeS003G015082P03LogY ^ 2)) = N3.frac (216728998726073404105196590494553299992750625) (915529873574946136976131727268380537334195071521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (915529873574946136976131727268380537334195071521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (915529873574946136976131727268380537334195071521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (216728998726073404105196590494553299992750625 : Int) * 915529873574946136976131727268380537334195071521 = (216728998726073404105196590494553299992750625 : Int) * 915529873574946136976131727268380537334195071521 := rfl
  have hBridge19 : (q11EdgeS003G015082P03LogP1 * (q11EdgeS003G015082P03LogY ^ 2)) = q11EdgeS003G015082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P03LogY ^ 2) 1 q11EdgeS003G015082P03LogP1 q11EdgeS003G015082P03LogP2 q11EdgeS003G015082P03LogP1_exact hBridge19
theorem q11EdgeS003G015082P03LogP3_exact : (q11EdgeS003G015082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G015082P03LogP3 := by
  have hBridge1 : q11EdgeS003G015082P03LogP3 = N3.frac (3190623333092440694960732639183209611882657756497202158225665640625) (876009426925765577132311878287267879809541196233567977261828864925845681) := rfl
  have hBridge2 : q11EdgeS003G015082P03LogP2 = N3.frac (216728998726073404105196590494553299992750625) (915529873574946136976131727268380537334195071521) := rfl
  have hBridge3 : q11EdgeS003G015082P03LogY = N3.frac (-121333089495) (978178538281) := rfl
  have hInt4 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-121333089495 : Int) * (-121333089495 : Int) * (956833252753553782434961 : Int) = (14721718606401679355025 : Int) * 978178538281 * 978178538281 := rfl
  have hBridge8 : (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogY) = N3.frac (14721718606401679355025) (956833252753553782434961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P03LogY ^ 2) = (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogY) := pow_two q11EdgeS003G015082P03LogY
  have hBridge10 : (q11EdgeS003G015082P03LogY ^ 2) = N3.frac (14721718606401679355025) (956833252753553782434961) := hBridge9.trans hBridge8
  have hInt11 : (915529873574946136976131727268380537334195071521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (876009426925765577132311878287267879809541196233567977261828864925845681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (216728998726073404105196590494553299992750625 : Int) * (14721718606401679355025 : Int) * (876009426925765577132311878287267879809541196233567977261828864925845681 : Int) = (3190623333092440694960732639183209611882657756497202158225665640625 : Int) * 915529873574946136976131727268380537334195071521 * 956833252753553782434961 := rfl
  have hBridge15 : (q11EdgeS003G015082P03LogP2 * (q11EdgeS003G015082P03LogY ^ 2)) = N3.frac (3190623333092440694960732639183209611882657756497202158225665640625) (876009426925765577132311878287267879809541196233567977261828864925845681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (876009426925765577132311878287267879809541196233567977261828864925845681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (876009426925765577132311878287267879809541196233567977261828864925845681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3190623333092440694960732639183209611882657756497202158225665640625 : Int) * 876009426925765577132311878287267879809541196233567977261828864925845681 = (3190623333092440694960732639183209611882657756497202158225665640625 : Int) * 876009426925765577132311878287267879809541196233567977261828864925845681 := rfl
  have hBridge19 : (q11EdgeS003G015082P03LogP2 * (q11EdgeS003G015082P03LogY ^ 2)) = q11EdgeS003G015082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P03LogY ^ 2) 2 q11EdgeS003G015082P03LogP2 q11EdgeS003G015082P03LogP3 q11EdgeS003G015082P03LogP2_exact hBridge19
theorem q11EdgeS003G015082P03LogP4_exact : (q11EdgeS003G015082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G015082P03LogP4 := by
  have hBridge1 : q11EdgeS003G015082P03LogP4 = N3.frac (46971458888806327219519275450709831440259539062265484943306747474457095341677553437890625) (838194949408156856865760029018358967115250343589444531622944921169155768160805119382926305253441) := rfl
  have hBridge2 : q11EdgeS003G015082P03LogP3 = N3.frac (3190623333092440694960732639183209611882657756497202158225665640625) (876009426925765577132311878287267879809541196233567977261828864925845681) := rfl
  have hBridge3 : q11EdgeS003G015082P03LogY = N3.frac (-121333089495) (978178538281) := rfl
  have hInt4 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-121333089495 : Int) * (-121333089495 : Int) * (956833252753553782434961 : Int) = (14721718606401679355025 : Int) * 978178538281 * 978178538281 := rfl
  have hBridge8 : (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogY) = N3.frac (14721718606401679355025) (956833252753553782434961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P03LogY ^ 2) = (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogY) := pow_two q11EdgeS003G015082P03LogY
  have hBridge10 : (q11EdgeS003G015082P03LogY ^ 2) = N3.frac (14721718606401679355025) (956833252753553782434961) := hBridge9.trans hBridge8
  have hInt11 : (876009426925765577132311878287267879809541196233567977261828864925845681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (838194949408156856865760029018358967115250343589444531622944921169155768160805119382926305253441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3190623333092440694960732639183209611882657756497202158225665640625 : Int) * (14721718606401679355025 : Int) * (838194949408156856865760029018358967115250343589444531622944921169155768160805119382926305253441 : Int) = (46971458888806327219519275450709831440259539062265484943306747474457095341677553437890625 : Int) * 876009426925765577132311878287267879809541196233567977261828864925845681 * 956833252753553782434961 := rfl
  have hBridge15 : (q11EdgeS003G015082P03LogP3 * (q11EdgeS003G015082P03LogY ^ 2)) = N3.frac (46971458888806327219519275450709831440259539062265484943306747474457095341677553437890625) (838194949408156856865760029018358967115250343589444531622944921169155768160805119382926305253441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (838194949408156856865760029018358967115250343589444531622944921169155768160805119382926305253441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (838194949408156856865760029018358967115250343589444531622944921169155768160805119382926305253441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46971458888806327219519275450709831440259539062265484943306747474457095341677553437890625 : Int) * 838194949408156856865760029018358967115250343589444531622944921169155768160805119382926305253441 = (46971458888806327219519275450709831440259539062265484943306747474457095341677553437890625 : Int) * 838194949408156856865760029018358967115250343589444531622944921169155768160805119382926305253441 := rfl
  have hBridge19 : (q11EdgeS003G015082P03LogP3 * (q11EdgeS003G015082P03LogY ^ 2)) = q11EdgeS003G015082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P03LogY ^ 2) 3 q11EdgeS003G015082P03LogP3 q11EdgeS003G015082P03LogP4 q11EdgeS003G015082P03LogP3_exact hBridge19
theorem q11EdgeS003G015082P03LogP5_exact : (q11EdgeS003G015082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G015082P03LogP5 := by
  have hBridge1 : q11EdgeS003G015082P03LogP5 = N3.frac (691500600293171657869160192488029565574789074953287500670626392767404833256560839418033651121920627646494140625) (802012799883807175225361070547198228998648040135970525050441013520864081987818158018760653882952215303065942723203950801) := rfl
  have hBridge2 : q11EdgeS003G015082P03LogP4 = N3.frac (46971458888806327219519275450709831440259539062265484943306747474457095341677553437890625) (838194949408156856865760029018358967115250343589444531622944921169155768160805119382926305253441) := rfl
  have hBridge3 : q11EdgeS003G015082P03LogY = N3.frac (-121333089495) (978178538281) := rfl
  have hInt4 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-121333089495 : Int) * (-121333089495 : Int) * (956833252753553782434961 : Int) = (14721718606401679355025 : Int) * 978178538281 * 978178538281 := rfl
  have hBridge8 : (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogY) = N3.frac (14721718606401679355025) (956833252753553782434961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P03LogY ^ 2) = (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogY) := pow_two q11EdgeS003G015082P03LogY
  have hBridge10 : (q11EdgeS003G015082P03LogY ^ 2) = N3.frac (14721718606401679355025) (956833252753553782434961) := hBridge9.trans hBridge8
  have hInt11 : (838194949408156856865760029018358967115250343589444531622944921169155768160805119382926305253441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (802012799883807175225361070547198228998648040135970525050441013520864081987818158018760653882952215303065942723203950801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46971458888806327219519275450709831440259539062265484943306747474457095341677553437890625 : Int) * (14721718606401679355025 : Int) * (802012799883807175225361070547198228998648040135970525050441013520864081987818158018760653882952215303065942723203950801 : Int) = (691500600293171657869160192488029565574789074953287500670626392767404833256560839418033651121920627646494140625 : Int) * 838194949408156856865760029018358967115250343589444531622944921169155768160805119382926305253441 * 956833252753553782434961 := rfl
  have hBridge15 : (q11EdgeS003G015082P03LogP4 * (q11EdgeS003G015082P03LogY ^ 2)) = N3.frac (691500600293171657869160192488029565574789074953287500670626392767404833256560839418033651121920627646494140625) (802012799883807175225361070547198228998648040135970525050441013520864081987818158018760653882952215303065942723203950801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (802012799883807175225361070547198228998648040135970525050441013520864081987818158018760653882952215303065942723203950801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (802012799883807175225361070547198228998648040135970525050441013520864081987818158018760653882952215303065942723203950801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (691500600293171657869160192488029565574789074953287500670626392767404833256560839418033651121920627646494140625 : Int) * 802012799883807175225361070547198228998648040135970525050441013520864081987818158018760653882952215303065942723203950801 = (691500600293171657869160192488029565574789074953287500670626392767404833256560839418033651121920627646494140625 : Int) * 802012799883807175225361070547198228998648040135970525050441013520864081987818158018760653882952215303065942723203950801 := rfl
  have hBridge19 : (q11EdgeS003G015082P03LogP4 * (q11EdgeS003G015082P03LogY ^ 2)) = q11EdgeS003G015082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P03LogY ^ 2) 4 q11EdgeS003G015082P03LogP4 q11EdgeS003G015082P03LogP5 q11EdgeS003G015082P03LogP4_exact hBridge19
theorem q11EdgeS003G015082P03LogP6_exact : (q11EdgeS003G015082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G015082P03LogP6 := by
  have hBridge1 : q11EdgeS003G015082P03LogP6 = N3.frac (10180077253673915765529443436790060519757465975198553398517650949351339028496992779497007241982800031814989726061329918858691650390625) (767392516062808220525512412905945290711025419418640392074990272579211791471423811093667646333285687045326531486775367959071416648262993026353761) := rfl
  have hBridge2 : q11EdgeS003G015082P03LogP5 = N3.frac (691500600293171657869160192488029565574789074953287500670626392767404833256560839418033651121920627646494140625) (802012799883807175225361070547198228998648040135970525050441013520864081987818158018760653882952215303065942723203950801) := rfl
  have hBridge3 : q11EdgeS003G015082P03LogY = N3.frac (-121333089495) (978178538281) := rfl
  have hInt4 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-121333089495 : Int) * (-121333089495 : Int) * (956833252753553782434961 : Int) = (14721718606401679355025 : Int) * 978178538281 * 978178538281 := rfl
  have hBridge8 : (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogY) = N3.frac (14721718606401679355025) (956833252753553782434961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P03LogY ^ 2) = (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogY) := pow_two q11EdgeS003G015082P03LogY
  have hBridge10 : (q11EdgeS003G015082P03LogY ^ 2) = N3.frac (14721718606401679355025) (956833252753553782434961) := hBridge9.trans hBridge8
  have hInt11 : (802012799883807175225361070547198228998648040135970525050441013520864081987818158018760653882952215303065942723203950801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (767392516062808220525512412905945290711025419418640392074990272579211791471423811093667646333285687045326531486775367959071416648262993026353761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (691500600293171657869160192488029565574789074953287500670626392767404833256560839418033651121920627646494140625 : Int) * (14721718606401679355025 : Int) * (767392516062808220525512412905945290711025419418640392074990272579211791471423811093667646333285687045326531486775367959071416648262993026353761 : Int) = (10180077253673915765529443436790060519757465975198553398517650949351339028496992779497007241982800031814989726061329918858691650390625 : Int) * 802012799883807175225361070547198228998648040135970525050441013520864081987818158018760653882952215303065942723203950801 * 956833252753553782434961 := rfl
  have hBridge15 : (q11EdgeS003G015082P03LogP5 * (q11EdgeS003G015082P03LogY ^ 2)) = N3.frac (10180077253673915765529443436790060519757465975198553398517650949351339028496992779497007241982800031814989726061329918858691650390625) (767392516062808220525512412905945290711025419418640392074990272579211791471423811093667646333285687045326531486775367959071416648262993026353761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (767392516062808220525512412905945290711025419418640392074990272579211791471423811093667646333285687045326531486775367959071416648262993026353761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (767392516062808220525512412905945290711025419418640392074990272579211791471423811093667646333285687045326531486775367959071416648262993026353761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10180077253673915765529443436790060519757465975198553398517650949351339028496992779497007241982800031814989726061329918858691650390625 : Int) * 767392516062808220525512412905945290711025419418640392074990272579211791471423811093667646333285687045326531486775367959071416648262993026353761 = (10180077253673915765529443436790060519757465975198553398517650949351339028496992779497007241982800031814989726061329918858691650390625 : Int) * 767392516062808220525512412905945290711025419418640392074990272579211791471423811093667646333285687045326531486775367959071416648262993026353761 := rfl
  have hBridge19 : (q11EdgeS003G015082P03LogP5 * (q11EdgeS003G015082P03LogY ^ 2)) = q11EdgeS003G015082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P03LogY ^ 2) 5 q11EdgeS003G015082P03LogP5 q11EdgeS003G015082P03LogP6 q11EdgeS003G015082P03LogP5_exact hBridge19
def q11EdgeS003G015082P03LogPositive : QI := ⟨((1250068346717 : Rat) / 1099511627776), ((1250068346727 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G015082P03LogPositive_exact : logPos q11EdgeS003G015082P03LogArgument q11EdgeS003G015082P03LogK = q11EdgeS003G015082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G015082P03LogArgument q11EdgeS003G015082P03LogK q11EdgeS003G015082P03LogDown q11EdgeS003G015082P03LogUp q11EdgeS003G015082P03LogY q11EdgeS003G015082P03LogH0 q11EdgeS003G015082P03LogP6 q11EdgeS003G015082P03LogPositive
    q11EdgeS003G015082P03LogDown_exact q11EdgeS003G015082P03LogUp_exact q11EdgeS003G015082P03LogY_exact q11EdgeS003G015082P03LogH0_exact q11EdgeS003G015082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P03LogDown = N3.frac (428422724393) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G015082P03LogUp = N3.frac (856845448787) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G015082P03LogY = N3.frac (-121333089495) (978178538281) := rfl
  have hBridge7 : q11EdgeS003G015082P03LogH0 = N3.frac (8867808586618955739647641572574074927087638843767993794829491811674966676613852855555807492559202176759745082589220311236) (8822140798721878927478971776019180518985128441495675775554851148729504901865999738206367192712474368333725369955243458811) := rfl
  have hBridge8 : q11EdgeS003G015082P03LogP6 = N3.frac (10180077253673915765529443436790060519757465975198553398517650949351339028496992779497007241982800031814989726061329918858691650390625) (767392516062808220525512412905945290711025419418640392074990272579211791471423811093667646333285687045326531486775367959071416648262993026353761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (428422724393 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428422724392 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G015082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (978178538281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 978178538280 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-121333089495 : Int) * 1 < (0 : Int) * 978178538281 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121333089494 rfl
  have hBridge16 : q11EdgeS003G015082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G015082P03LogY) = N3.frac (121333089495) (978178538281) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-121333089495) (978178538281))
  have hInt18 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8822140798721878927478971776019180518985128441495675775554851148729504901865999738206367192712474368333725369955243458811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8629628791002941362335236616231296529080343908479279755514545328402760835164107973251432929294641613131362275978106000931230610243891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-121333089495 : Int) * (8867808586618955739647641572574074927087638843767993794829491811674966676613852855555807492559202176759745082589220311236 : Int) * (8629628791002941362335236616231296529080343908479279755514545328402760835164107973251432929294641613131362275978106000931230610243891 : Int) = (-1075958612864767216222111214690812770645160083539140314124651398251328417624731332079914098461677224298588959219184034345469342065820 : Int) * 978178538281 * 8822140798721878927478971776019180518985128441495675775554851148729504901865999738206367192712474368333725369955243458811 := rfl
  have hBridge22 : (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogH0) = N3.frac (-1075958612864767216222111214690812770645160083539140314124651398251328417624731332079914098461677224298588959219184034345469342065820) (8629628791002941362335236616231296529080343908479279755514545328402760835164107973251432929294641613131362275978106000931230610243891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8629628791002941362335236616231296529080343908479279755514545328402760835164107973251432929294641613131362275978106000931230610243891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8629628791002941362335236616231296529080343908479279755514545328402760835164107973251432929294641613131362275978106000931230610243891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1075958612864767216222111214690812770645160083539140314124651398251328417624731332079914098461677224298588959219184034345469342065820 : Int) * (8629628791002941362335236616231296529080343908479279755514545328402760835164107973251432929294641613131362275978106000931230610243891 : Int) = (-2151917225729534432444222429381625541290320167078280628249302796502656835249462664159828196923354448597177918438368068690938684131640 : Int) * 1 * 8629628791002941362335236616231296529080343908479279755514545328402760835164107973251432929294641613131362275978106000931230610243891 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogH0)) = N3.frac (-2151917225729534432444222429381625541290320167078280628249302796502656835249462664159828196923354448597177918438368068690938684131640) (8629628791002941362335236616231296529080343908479279755514545328402760835164107973251432929294641613131362275978106000931230610243891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (767392516062808220525512412905945290711025419418640392074990272579211791471423811093667646333285687045326531486775367959071416648262993026353761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (750646889650096558341676433724858884002266451937560611524298721368827145968636725717462090265515062709976324362081651112400400571085822836184818446186824841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (121333089495 : Int) * (10180077253673915765529443436790060519757465975198553398517650949351339028496992779497007241982800031814989726061329918858691650390625 : Int) * (750646889650096558341676433724858884002266451937560611524298721368827145968636725717462090265515062709976324362081651112400400571085822836184818446186824841 : Int) = (1235180224486031039126075396573588788570198834863183529896878542974817730542711980253079180776162197510896995714704876903602722275454954833984375 : Int) * 978178538281 * 767392516062808220525512412905945290711025419418640392074990272579211791471423811093667646333285687045326531486775367959071416648262993026353761 := rfl
  have hBridge32 : ((-q11EdgeS003G015082P03LogY) * q11EdgeS003G015082P03LogP6) = N3.frac (1235180224486031039126075396573588788570198834863183529896878542974817730542711980253079180776162197510896995714704876903602722275454954833984375) (750646889650096558341676433724858884002266451937560611524298721368827145968636725717462090265515062709976324362081651112400400571085822836184818446186824841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (978178538281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-121333089495 : Int) * (-121333089495 : Int) * (956833252753553782434961 : Int) = (14721718606401679355025 : Int) * 978178538281 * 978178538281 := rfl
  have hBridge37 : (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogY) = N3.frac (14721718606401679355025) (956833252753553782434961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G015082P03LogY ^ 2) = (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogY) := pow_two q11EdgeS003G015082P03LogY
  have hBridge39 : (q11EdgeS003G015082P03LogY ^ 2) = N3.frac (14721718606401679355025) (956833252753553782434961) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 956833252753553782434961 - (14721718606401679355025 : Int) * 1) * (956833252753553782434961 : Int) = (942111534147152103079936 : Int) * 1 * 956833252753553782434961 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G015082P03LogY ^ 2)) = N3.frac (942111534147152103079936) (956833252753553782434961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (750646889650096558341676433724858884002266451937560611524298721368827145968636725717462090265515062709976324362081651112400400571085822836184818446186824841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (956833252753553782434961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (739097529037474046434267990769232931967402463790073458102498652479231788995607407972106943019871144216945965451923058282203668510105880736781341237566242816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (942111534147152103079936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1235180224486031039126075396573588788570198834863183529896878542974817730542711980253079180776162197510896995714704876903602722275454954833984375 : Int) * 956833252753553782434961 * (739097529037474046434267990769232931967402463790073458102498652479231788995607407972106943019871144216945965451923058282203668510105880736781341237566242816 : Int) = (1235180224486031039126075396573588788570198834863183529896878542974817730542711980253079180776162197510896995714704876903602722275454954833984375 : Int) * 750646889650096558341676433724858884002266451937560611524298721368827145968636725717462090265515062709976324362081651112400400571085822836184818446186824841 * (942111534147152103079936 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G015082P03LogY) * q11EdgeS003G015082P03LogP6) / ((1 : Rat) - (q11EdgeS003G015082P03LogY ^ 2))) = N3.frac (1235180224486031039126075396573588788570198834863183529896878542974817730542711980253079180776162197510896995714704876903602722275454954833984375) (739097529037474046434267990769232931967402463790073458102498652479231788995607407972106943019871144216945965451923058282203668510105880736781341237566242816) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (739097529037474046434267990769232931967402463790073458102498652479231788995607407972106943019871144216945965451923058282203668510105880736781341237566242816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (369548764518737023217133995384616465983701231895036729051249326239615894497803703986053471509935572108472982725961529141101834255052940368390670618783121408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1235180224486031039126075396573588788570198834863183529896878542974817730542711980253079180776162197510896995714704876903602722275454954833984375 : Int) * (369548764518737023217133995384616465983701231895036729051249326239615894497803703986053471509935572108472982725961529141101834255052940368390670618783121408 : Int) = (1235180224486031039126075396573588788570198834863183529896878542974817730542711980253079180776162197510896995714704876903602722275454954833984375 : Int) * 1 * 739097529037474046434267990769232931967402463790073458102498652479231788995607407972106943019871144216945965451923058282203668510105880736781341237566242816 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G015082P03LogY) * q11EdgeS003G015082P03LogP6) / ((1 : Rat) - (q11EdgeS003G015082P03LogY ^ 2)))) = N3.frac (1235180224486031039126075396573588788570198834863183529896878542974817730542711980253079180776162197510896995714704876903602722275454954833984375) (369548764518737023217133995384616465983701231895036729051249326239615894497803703986053471509935572108472982725961529141101834255052940368390670618783121408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G015082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G015082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G015082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G015082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((856845448787 : Int) * 549755813888 - (428422724393 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G015082P03LogUp - q11EdgeS003G015082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (856845448786 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (428422724393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (856845448786 : Int) = (1 : Int) * 1099511627776 * (428422724393 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G015082P03LogUp - q11EdgeS003G015082P03LogDown) / q11EdgeS003G015082P03LogDown) = N3.frac (1) (856845448786) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8629628791002941362335236616231296529080343908479279755514545328402760835164107973251432929294641613131362275978106000931230610243891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (369548764518737023217133995384616465983701231895036729051249326239615894497803703986053471509935572108472982725961529141101834255052940368390670618783121408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4065036409706107255388473949230781125820713550845404019563742588635774839475840743846588186609291293193202809985576820552120176805582344052297376806614335488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2151917225729534432444222429381625541290320167078280628249302796502656835249462664159828196923354448597177918438368068690938684131640 : Int) * 369548764518737023217133995384616465983701231895036729051249326239615894497803703986053471509935572108472982725961529141101834255052940368390670618783121408 - (1235180224486031039126075396573588788570198834863183529896878542974817730542711980253079180776162197510896995714704876903602722275454954833984375 : Int) * 8629628791002941362335236616231296529080343908479279755514545328402760835164107973251432929294641613131362275978106000931230610243891) * (4065036409706107255388473949230781125820713550845404019563742588635774839475840743846588186609291293193202809985576820552120176805582344052297376806614335488 : Int) = (-1013673019458454531807290400771849196959179688690116600263443911323977374583392900007400782389542888394468384415441475661596737091644776289361219250007215645 : Int) * 8629628791002941362335236616231296529080343908479279755514545328402760835164107973251432929294641613131362275978106000931230610243891 * 369548764518737023217133995384616465983701231895036729051249326239615894497803703986053471509935572108472982725961529141101834255052940368390670618783121408 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082P03LogY) * q11EdgeS003G015082P03LogP6) / ((1 : Rat) - (q11EdgeS003G015082P03LogY ^ 2))))) = N3.frac (-1013673019458454531807290400771849196959179688690116600263443911323977374583392900007400782389542888394468384415441475661596737091644776289361219250007215645) (4065036409706107255388473949230781125820713550845404019563742588635774839475840743846588186609291293193202809985576820552120176805582344052297376806614335488) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G015082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4065036409706107255388473949230781125820713550845404019563742588635774839475840743846588186609291293193202809985576820552120176805582344052297376806614335488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1938360409596494319624173140159025729093891883299543390066024107282531184900207874224943249992986342045403866761005792881069267657080814386509598162944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1013673019458454531807290400771849196959179688690116600263443911323977374583392900007400782389542888394468384415441475661596737091644776289361219250007215645 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 4065036409706107255388473949230781125820713550845404019563742588635774839475840743846588186609291293193202809985576820552120176805582344052297376806614335488) * (1938360409596494319624173140159025729093891883299543390066024107282531184900207874224943249992986342045403866761005792881069267657080814386509598162944000000000000000000000 : Int) = (2203781143695911099596664744548742479436623216294768494878202024043840460733542184952266420730748976143745498615274133116605229491566123075227395938047722296007373139396671 : Int) * 4065036409706107255388473949230781125820713550845404019563742588635774839475840743846588186609291293193202809985576820552120176805582344052297376806614335488 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082P03LogY) * q11EdgeS003G015082P03LogP6) / ((1 : Rat) - (q11EdgeS003G015082P03LogY ^ 2))))) + ((q11EdgeS003G015082P03LogK : Rat) * L2.lo)) = N3.frac (2203781143695911099596664744548742479436623216294768494878202024043840460733542184952266420730748976143745498615274133116605229491566123075227395938047722296007373139396671) (1938360409596494319624173140159025729093891883299543390066024107282531184900207874224943249992986342045403866761005792881069267657080814386509598162944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8629628791002941362335236616231296529080343908479279755514545328402760835164107973251432929294641613131362275978106000931230610243891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (369548764518737023217133995384616465983701231895036729051249326239615894497803703986053471509935572108472982725961529141101834255052940368390670618783121408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4065036409706107255388473949230781125820713550845404019563742588635774839475840743846588186609291293193202809985576820552120176805582344052297376806614335488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2151917225729534432444222429381625541290320167078280628249302796502656835249462664159828196923354448597177918438368068690938684131640 : Int) * 369548764518737023217133995384616465983701231895036729051249326239615894497803703986053471509935572108472982725961529141101834255052940368390670618783121408 + (1235180224486031039126075396573588788570198834863183529896878542974817730542711980253079180776162197510896995714704876903602722275454954833984375 : Int) * 8629628791002941362335236616231296529080343908479279755514545328402760835164107973251432929294641613131362275978106000931230610243891) * (4065036409706107255388473949230781125820713550845404019563742588635774839475840743846588186609291293193202809985576820552120176805582344052297376806614335488 : Int) = (-1013673019431280566868597717911075538234560735341572225896453873666246046637946909935461118823975146417392816070201741755873229799765516399301210243659559395 : Int) * 8629628791002941362335236616231296529080343908479279755514545328402760835164107973251432929294641613131362275978106000931230610243891 * 369548764518737023217133995384616465983701231895036729051249326239615894497803703986053471509935572108472982725961529141101834255052940368390670618783121408 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082P03LogY) * q11EdgeS003G015082P03LogP6) / ((1 : Rat) - (q11EdgeS003G015082P03LogY ^ 2))))) = N3.frac (-1013673019431280566868597717911075538234560735341572225896453873666246046637946909935461118823975146417392816070201741755873229799765516399301210243659559395) (4065036409706107255388473949230781125820713550845404019563742588635774839475840743846588186609291293193202809985576820552120176805582344052297376806614335488) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4065036409706107255388473949230781125820713550845404019563742588635774839475840743846588186609291293193202809985576820552120176805582344052297376806614335488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (856845448786 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4065036409706107255388473949230781125820713550845404019563742588635774839475840743846588186609291293193202809985576820552120176805582344052297376806614335488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1013673019431280566868597717911075538234560735341572225896453873666246046637946909935461118823975146417392816070201741755873229799765516399301210243659559395 : Int) * 856845448786 + (1 : Int) * 4065036409706107255388473949230781125820713550845404019563742588635774839475840743846588186609291293193202809985576820552120176805582344052297376806614335488) * (4065036409706107255388473949230781125820713550845404019563742588635774839475840743846588186609291293193202809985576820552120176805582344052297376806614335488 : Int) = (-1013673019426536378269048578430622990720303439806970191970904904239869106114708581909459264035094794773686196412417436459584706063954830829249161036774601187 : Int) * 4065036409706107255388473949230781125820713550845404019563742588635774839475840743846588186609291293193202809985576820552120176805582344052297376806614335488 * 856845448786 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082P03LogY) * q11EdgeS003G015082P03LogP6) / ((1 : Rat) - (q11EdgeS003G015082P03LogY ^ 2))))) + ((q11EdgeS003G015082P03LogUp - q11EdgeS003G015082P03LogDown) / q11EdgeS003G015082P03LogDown)) = N3.frac (-1013673019426536378269048578430622990720303439806970191970904904239869106114708581909459264035094794773686196412417436459584706063954830829249161036774601187) (4065036409706107255388473949230781125820713550845404019563742588635774839475840743846588186609291293193202809985576820552120176805582344052297376806614335488) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G015082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4065036409706107255388473949230781125820713550845404019563742588635774839475840743846588186609291293193202809985576820552120176805582344052297376806614335488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1938360409596494319624173140159025729093891883299543390066024107282531184900207874224943249992986342045403866761005792881069267657080814386509598162944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1013673019426536378269048578430622990720303439806970191970904904239869106114708581909459264035094794773686196412417436459584706063954830829249161036774601187 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 4065036409706107255388473949230781125820713550845404019563742588635774839475840743846588186609291293193202809985576820552120176805582344052297376806614335488) * (1938360409596494319624173140159025729093891883299543390066024107282531184900207874224943249992986342045403866761005792881069267657080814386509598162944000000000000000000000 : Int) = (2203781143711130861228807715187322048657000755348498491818900854736989587028542167440523384476533628428594362396365165997578299945048321361863890844875543620405697511503809 : Int) * 4065036409706107255388473949230781125820713550845404019563742588635774839475840743846588186609291293193202809985576820552120176805582344052297376806614335488 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082P03LogY) * q11EdgeS003G015082P03LogP6) / ((1 : Rat) - (q11EdgeS003G015082P03LogY ^ 2))))) + ((q11EdgeS003G015082P03LogUp - q11EdgeS003G015082P03LogDown) / q11EdgeS003G015082P03LogDown)) + ((q11EdgeS003G015082P03LogK : Rat) * L2.hi)) = N3.frac (2203781143711130861228807715187322048657000755348498491818900854736989587028542167440523384476533628428594362396365165997578299945048321361863890844875543620405697511503809) (1938360409596494319624173140159025729093891883299543390066024107282531184900207874224943249992986342045403866761005792881069267657080814386509598162944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1938360409596494319624173140159025729093891883299543390066024107282531184900207874224943249992986342045403866761005792881069267657080814386509598162944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1250068346717 : Int) * 1938360409596494319624173140159025729093891883299543390066024107282531184900207874224943249992986342045403866761005792881069267657080814386509598162944000000000000000000000 ≤ (2203781143695911099596664744548742479436623216294768494878202024043840460733542184952266420730748976143745498615274133116605229491566123075227395938047722296007373139396671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1169578661243024232587454505332846957647726735773229052481317044388886817230218836209819729195528673463354808607936266220935107376827005389075139797426946195853085765533696 rfl
  have hInt115 : (2203781143695911099596664744548742479436623216294768494878202024043840460733542184952266420730748976143745498615274133116605229491566123075227395938047722296007373139396671 : Int) * 1099511627776 < ((1250068346717 : Int)+1) * 1938360409596494319624173140159025729093891883299543390066024107282531184900207874224943249992986342045403866761005792881069267657080814386509598162944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 768781748353470087036718634826178771446165147526314337584707062893644367669989038015123520797457668582049058153069526660134160280253808997434458365517053804146914234466303 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082P03LogY) * q11EdgeS003G015082P03LogP6) / ((1 : Rat) - (q11EdgeS003G015082P03LogY ^ 2))))) + ((q11EdgeS003G015082P03LogK : Rat) * L2.lo))) = N3.frac (1250068346717) 1099511627776 := root129_rdn_cert (1250068346717 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1938360409596494319624173140159025729093891883299543390066024107282531184900207874224943249992986342045403866761005792881069267657080814386509598162944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1250068346727 : Int)-1) * 1938360409596494319624173140159025729093891883299543390066024107282531184900207874224943249992986342045403866761005792881069267657080814386509598162944000000000000000000000 < (2203781143711130861228807715187322048657000755348498491818900854736989587028542167440523384476533628428594362396365165997578299945048321361863890844875543620405697511503809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458639861394803525950692581895790630038379446744610020291326302973740868683256981280431771330983433146211699954723683420254024041590418923880037283816720378225519214198783 rfl
  have hInt119 : (2203781143711130861228807715187322048657000755348498491818900854736989587028542167440523384476533628428594362396365165997578299945048321361863890844875543620405697511503809 : Int) * 1099511627776 ≤ (1250068346727 : Int) * 1938360409596494319624173140159025729093891883299543390066024107282531184900207874224943249992986342045403866761005792881069267657080814386509598162944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1479720548201690793673480558263235099055512436554933369774697804308790316216950892944511478662002908899192166806282109460815243615490395462629560879127279621774480785801216 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082P03LogY) * q11EdgeS003G015082P03LogP6) / ((1 : Rat) - (q11EdgeS003G015082P03LogY ^ 2))))) + ((q11EdgeS003G015082P03LogUp - q11EdgeS003G015082P03LogDown) / q11EdgeS003G015082P03LogDown)) + ((q11EdgeS003G015082P03LogK : Rat) * L2.hi))) = N3.frac (1250068346727) 1099511627776 := root129_rup_cert (1250068346727 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G015082P03LogPositive.lo = N3.frac (1250068346717) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G015082P03LogPositive.hi = N3.frac (1250068346727) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1250068346717 : Int) * 1099511627776 = (1250068346717 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G015082P03LogY) * q11EdgeS003G015082P03LogP6) / ((1 : Rat) - (q11EdgeS003G015082P03LogY ^ 2))))) + ((q11EdgeS003G015082P03LogK : Rat) * L2.lo))) = q11EdgeS003G015082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1250068346727 : Int) * 1099511627776 = (1250068346727 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G015082P03LogY * q11EdgeS003G015082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G015082P03LogY) * q11EdgeS003G015082P03LogP6) / ((1 : Rat) - (q11EdgeS003G015082P03LogY ^ 2))))) + ((q11EdgeS003G015082P03LogUp - q11EdgeS003G015082P03LogDown) / q11EdgeS003G015082P03LogDown)) + ((q11EdgeS003G015082P03LogK : Rat) * L2.hi))) = q11EdgeS003G015082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G015082P03LogValue : QI := ⟨((1250068346717 : Rat) / 1099511627776), ((1250068346727 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G015082P03LogValue_exact : logI q11EdgeS003G015082P03LogArgument = q11EdgeS003G015082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G015082P03LogArgument q11EdgeS003G015082P03LogK q11EdgeS003G015082P03LogPositive q11EdgeS003G015082P03LogValue q11EdgeS003G015082P03LogK_exact q11EdgeS003G015082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P03LogArgument = N3.frac (5016142292569522444832114127268820579586721) (1609189494170985073156308837089647126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1609189494170985073156308837089647126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1609189494170985073156308837089647126562499 rfl
  have hInt7 : (0 : Int) * 1609189494170985073156308837089647126562500 < (5016142292569522444832114127268820579586721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5016142292569522444832114127268820579586720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G015082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082P03LogPositive.lo = N3.frac (1250068346717) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G015082P03LogPositive.hi = N3.frac (1250068346727) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G015082P03LogValue.lo = N3.frac (1250068346717) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G015082P03LogValue.hi = N3.frac (1250068346727) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1250068346717 : Int) * 1099511627776 = (1250068346717 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G015082P03LogPositive.lo = q11EdgeS003G015082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1250068346727 : Int) * 1099511627776 = (1250068346727 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G015082P03LogPositive.hi = q11EdgeS003G015082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G015082P03AtanMagnitude : Rat := ((2212379086739280923439 : Rat) / 348598722212500000000)
def q11EdgeS003G015082P03AtanReduced : Rat := ((348598722212500000000 : Rat) / 2212379086739280923439)
def q11EdgeS003G015082P03AtanRatio : Rat := ((-817984197889280923439 : Rat) / 9198115069169623693756)
def q11EdgeS003G015082P03AtanDown : Rat := ((-6111191873 : Rat) / 68719476736)
def q11EdgeS003G015082P03AtanUp : Rat := ((-97779069967 : Rat) / 1099511627776)
def q11EdgeS003G015082P03AtanIndex : Nat := 1
theorem q11EdgeS003G015082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G015082P03AtanArgument = q11EdgeS003G015082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G015082P03AtanArgument = N3.frac (2212379086739280923439) (348598722212500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (348598722212500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348598722212499999999 rfl
  have hInt5 : (0 : Int) * 348598722212500000000 ≤ (2212379086739280923439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2212379086739280923439 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G015082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G015082P03AtanMagnitude = N3.frac (2212379086739280923439) (348598722212500000000) := rfl
  have hInt8 : (348598722212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (348598722212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2212379086739280923439 : Int) * 348598722212500000000 = (2212379086739280923439 : Int) * 348598722212500000000 := rfl
  have hBridge11 : q11EdgeS003G015082P03AtanArgument = q11EdgeS003G015082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G015082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G015082P03AtanMagnitude = q11EdgeS003G015082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G015082P03AtanMagnitude = N3.frac (2212379086739280923439) (348598722212500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (348598722212500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348598722212499999999 rfl
  have hInt5 : (1 : Int) * 348598722212500000000 < (2212379086739280923439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1863780364526780923438 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G015082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (348598722212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2212379086739280923439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2212379086739280923439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 348598722212500000000 * (2212379086739280923439 : Int) = (348598722212500000000 : Int) * 1 * (2212379086739280923439 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G015082P03AtanMagnitude) = N3.frac (348598722212500000000) (2212379086739280923439) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G015082P03AtanReduced = N3.frac (348598722212500000000) (2212379086739280923439) := rfl
  have hInt14 : (2212379086739280923439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2212379086739280923439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (348598722212500000000 : Int) * 2212379086739280923439 = (348598722212500000000 : Int) * 2212379086739280923439 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G015082P03AtanMagnitude) = q11EdgeS003G015082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G015082P03AtanIndex_exact : atIdx q11EdgeS003G015082P03AtanReduced = q11EdgeS003G015082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G015082P03AtanReduced = N3.frac (348598722212500000000) (2212379086739280923439) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2212379086739280923439 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2212379086739280923438 rfl
  have hInt12 : (1 : Int) * 2212379086739280923439 ≤ (348598722212500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 576410690960719076561 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G015082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2212379086739280923439 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2212379086739280923438 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (348598722212500000000 : Int) * 8 < (3 : Int) * 2212379086739280923439 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3848347482517842770316 rfl
  have hBridge25 : q11EdgeS003G015082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G015082P03AtanIndex]
theorem q11EdgeS003G015082P03AtanRatio_exact : (q11EdgeS003G015082P03AtanReduced - (q11EdgeS003G015082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G015082P03AtanReduced * ((q11EdgeS003G015082P03AtanIndex : Rat) / 4)) = q11EdgeS003G015082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G015082P03AtanReduced = N3.frac (348598722212500000000) (2212379086739280923439) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G015082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G015082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G015082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G015082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2212379086739280923439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8849516346957123693756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((348598722212500000000 : Int) * 4 - (1 : Int) * 2212379086739280923439) * (8849516346957123693756 : Int) = (-817984197889280923439 : Int) * 2212379086739280923439 * 4 := rfl
  have hBridge16 : (q11EdgeS003G015082P03AtanReduced - ((q11EdgeS003G015082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-817984197889280923439) (8849516346957123693756) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2212379086739280923439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2212379086739280923439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (348598722212500000000 : Int) * (1 : Int) * (2212379086739280923439 : Int) = (87149680553125000000 : Int) * 2212379086739280923439 * 4 := rfl
  have hBridge22 : (q11EdgeS003G015082P03AtanReduced * ((q11EdgeS003G015082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (87149680553125000000) (2212379086739280923439) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2212379086739280923439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2212379086739280923439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2212379086739280923439 + (87149680553125000000 : Int) * 1) * (2212379086739280923439 : Int) = (2299528767292405923439 : Int) * 1 * 2212379086739280923439 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G015082P03AtanReduced * ((q11EdgeS003G015082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2299528767292405923439) (2212379086739280923439) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8849516346957123693756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2212379086739280923439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9198115069169623693756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2299528767292405923439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-817984197889280923439 : Int) * 2212379086739280923439 * (9198115069169623693756 : Int) = (-817984197889280923439 : Int) * 8849516346957123693756 * (2299528767292405923439 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G015082P03AtanReduced - ((q11EdgeS003G015082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082P03AtanReduced * ((q11EdgeS003G015082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-817984197889280923439) (9198115069169623693756) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G015082P03AtanRatio = N3.frac (-817984197889280923439) (9198115069169623693756) := rfl
  have hInt35 : (9198115069169623693756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9198115069169623693756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-817984197889280923439 : Int) * 9198115069169623693756 = (-817984197889280923439 : Int) * 9198115069169623693756 := rfl
  have hBridge38 : ((q11EdgeS003G015082P03AtanReduced - ((q11EdgeS003G015082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G015082P03AtanReduced * ((q11EdgeS003G015082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G015082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G015082P03AtanDown_exact : rdn q11EdgeS003G015082P03AtanRatio = q11EdgeS003G015082P03AtanDown := by
  have hBridge1 : q11EdgeS003G015082P03AtanRatio = N3.frac (-817984197889280923439) (9198115069169623693756) := rfl
  have hInt2 : 0 < (9198115069169623693756 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-97779069968 : Int) * 9198115069169623693756 ≤ (-817984197889280923439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5762823259439206878144 rfl
  have hInt4 : (-817984197889280923439 : Int) * 1099511627776 < ((-97779069968 : Int)+1) * 9198115069169623693756 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3435291809730416815611 rfl
  have hBridge5 : (rdn q11EdgeS003G015082P03AtanRatio) = N3.frac (-97779069968) 1099511627776 := root129_rdn_cert (-97779069968 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082P03AtanDown = N3.frac (-6111191873) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-97779069968 : Int) * 68719476736 = (-6111191873 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G015082P03AtanRatio) = q11EdgeS003G015082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G015082P03AtanUp_exact : rup q11EdgeS003G015082P03AtanRatio = q11EdgeS003G015082P03AtanUp := by
  have hBridge1 : q11EdgeS003G015082P03AtanRatio = N3.frac (-817984197889280923439) (9198115069169623693756) := rfl
  have hInt2 : 0 < (9198115069169623693756 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-97779069967 : Int)-1) * 9198115069169623693756 < (-817984197889280923439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5762823259439206878143 rfl
  have hInt4 : (-817984197889280923439 : Int) * 1099511627776 ≤ (-97779069967 : Int) * 9198115069169623693756 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3435291809730416815612 rfl
  have hBridge5 : (rup q11EdgeS003G015082P03AtanRatio) = N3.frac (-97779069967) 1099511627776 := root129_rup_cert (-97779069967 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G015082P03AtanUp = N3.frac (-97779069967) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-97779069967 : Int) * 1099511627776 = (-97779069967 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G015082P03AtanRatio) = q11EdgeS003G015082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G015082P03AtanH0 : Rat := ((8116349033943651225895833361521637264629533871497096232642638525247938242981135404215455441225642278883418001733 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS003G015082P03AtanH1 : Rat := ((571698028026982525937871966840916023902796591487828011665348531319703336015044247813242683 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS003G015082P03AtanH2 : Rat := ((72571672621010402714159358609336845759618617193590096417028135809093 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS003G015082P03AtanH3 : Rat := ((2194281567773678401748928894963052777331643199 : Rat) / (693 * 2 ^ 144))
def q11EdgeS003G015082P03AtanH4 : Rat := ((51609911316588506117495 : Rat) / (99 * 2 ^ 72))
def q11EdgeS003G015082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G015082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G015082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G015082P03AtanP1 : Rat := ((37346666108621248129 : Rat) / (1 * 2 ^ 72))
def q11EdgeS003G015082P03AtanP2 : Rat := ((1394773469428838960552351373101786000641 : Rat) / (1 * 2 ^ 144))
def q11EdgeS003G015082P03AtanP3 : Rat := ((52090139059922094534111954888413187161498166454684614050689 : Rat) / (1 * 2 ^ 216))
def q11EdgeS003G015082P03AtanP4 : Rat := ((1945393031022560370487817415623803877515543391940319950142830850112489652410881 : Rat) / (1 * 2 ^ 288))
def q11EdgeS003G015082P03AtanP5 : Rat := ((72653943979638219752573698689924769337198631165750383941336748117760552237590013569213268160491649 : Rat) / (1 * 2 ^ 360))
def q11EdgeS003G015082P03AtanP6 : Rat := ((2713382587282021470496721356753394637320999256323413614042992106049087909638069538112206833632307327172012800661374721 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS003G015082P03AtanH6_exact : hsum (-q11EdgeS003G015082P03AtanDown ^ 2) 6 0 = q11EdgeS003G015082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G015082P03AtanDown = N3.frac (-6111191873) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6111191873 : Int) * (-6111191873 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37346666108621248129 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanDown) = N3.frac (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P03AtanDown ^ 2) = (q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanDown) := pow_two q11EdgeS003G015082P03AtanDown
  have hBridge8 : (q11EdgeS003G015082P03AtanDown ^ 2) = N3.frac (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P03AtanDown ^ 2)) = N3.frac (-37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G015082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G015082P03AtanH5_exact : hsum (-q11EdgeS003G015082P03AtanDown ^ 2) 5 1 = q11EdgeS003G015082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G015082P03AtanDown = N3.frac (-6111191873) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6111191873 : Int) * (-6111191873 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37346666108621248129 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanDown) = N3.frac (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P03AtanDown ^ 2) = (q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanDown) := pow_two q11EdgeS003G015082P03AtanDown
  have hBridge8 : (q11EdgeS003G015082P03AtanDown ^ 2) = N3.frac (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P03AtanDown ^ 2)) = N3.frac (-37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-37346666108621248129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P03AtanDown ^ 2)) * q11EdgeS003G015082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082P03AtanDown ^ 2)) * q11EdgeS003G015082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G015082P03AtanDown ^ 2)) * q11EdgeS003G015082P03AtanH6)) = q11EdgeS003G015082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P03AtanDown ^ 2) 5 0 q11EdgeS003G015082P03AtanH6 q11EdgeS003G015082P03AtanH5 q11EdgeS003G015082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6327842dc84d77cd : q11EdgeS003G015082P03AtanH4 = N3.frac (51609911316588506117495) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G015082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P03AtanH4_exact : hsum (-q11EdgeS003G015082P03AtanDown ^ 2) 4 2 = q11EdgeS003G015082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G015082P03AtanDown = N3.frac (-6111191873) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6111191873 : Int) * (-6111191873 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37346666108621248129 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanDown) = N3.frac (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P03AtanDown ^ 2) = (q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanDown) := pow_two q11EdgeS003G015082P03AtanDown
  have hBridge8 : (q11EdgeS003G015082P03AtanDown ^ 2) = N3.frac (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P03AtanDown ^ 2)) = N3.frac (-37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P03AtanH4 = N3.frac (51609911316588506117495) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_6327842dc84d77cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-37346666108621248129 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-37346666108621248129 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P03AtanDown ^ 2)) * q11EdgeS003G015082P03AtanH5) = N3.frac (-37346666108621248129) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-37346666108621248129 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51609911316588506117495 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082P03AtanDown ^ 2)) * q11EdgeS003G015082P03AtanH5)) = N3.frac (51609911316588506117495) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51609911316588506117495 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51609911316588506117495 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G015082P03AtanDown ^ 2)) * q11EdgeS003G015082P03AtanH5)) = q11EdgeS003G015082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P03AtanDown ^ 2) 4 1 q11EdgeS003G015082P03AtanH5 q11EdgeS003G015082P03AtanH4 q11EdgeS003G015082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_aa659b91b4c8e713 : q11EdgeS003G015082P03AtanH3 = N3.frac (2194281567773678401748928894963052777331643199) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G015082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P03AtanH3_exact : hsum (-q11EdgeS003G015082P03AtanDown ^ 2) 3 3 = q11EdgeS003G015082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G015082P03AtanDown = N3.frac (-6111191873) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6111191873 : Int) * (-6111191873 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37346666108621248129 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanDown) = N3.frac (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P03AtanDown ^ 2) = (q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanDown) := pow_two q11EdgeS003G015082P03AtanDown
  have hBridge8 : (q11EdgeS003G015082P03AtanDown ^ 2) = N3.frac (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P03AtanDown ^ 2)) = N3.frac (-37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P03AtanH3 = N3.frac (2194281567773678401748928894963052777331643199) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_aa659b91b4c8e713
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P03AtanH4 = N3.frac (51609911316588506117495) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_6327842dc84d77cd
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-37346666108621248129 : Int) * (51609911316588506117495 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-1927458125836184180443887718447858822916855 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P03AtanDown ^ 2)) * q11EdgeS003G015082P03AtanH4) = N3.frac (-1927458125836184180443887718447858822916855) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-1927458125836184180443887718447858822916855 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2194281567773678401748928894963052777331643199 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082P03AtanDown ^ 2)) * q11EdgeS003G015082P03AtanH4)) = N3.frac (2194281567773678401748928894963052777331643199) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2194281567773678401748928894963052777331643199 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2194281567773678401748928894963052777331643199 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G015082P03AtanDown ^ 2)) * q11EdgeS003G015082P03AtanH4)) = q11EdgeS003G015082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P03AtanDown ^ 2) 3 2 q11EdgeS003G015082P03AtanH4 q11EdgeS003G015082P03AtanH3 q11EdgeS003G015082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_13de0e54a9a27a0e : q11EdgeS003G015082P03AtanH2 = N3.frac (72571672621010402714159358609336845759618617193590096417028135809093) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G015082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P03AtanH2_exact : hsum (-q11EdgeS003G015082P03AtanDown ^ 2) 2 4 = q11EdgeS003G015082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G015082P03AtanDown = N3.frac (-6111191873) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6111191873 : Int) * (-6111191873 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37346666108621248129 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanDown) = N3.frac (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P03AtanDown ^ 2) = (q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanDown) := pow_two q11EdgeS003G015082P03AtanDown
  have hBridge8 : (q11EdgeS003G015082P03AtanDown ^ 2) = N3.frac (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P03AtanDown ^ 2)) = N3.frac (-37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P03AtanH2 = N3.frac (72571672621010402714159358609336845759618617193590096417028135809093) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_13de0e54a9a27a0e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P03AtanH3 = N3.frac (2194281567773678401748928894963052777331643199) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_aa659b91b4c8e713
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-37346666108621248129 : Int) * (2194281567773678401748928894963052777331643199 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-81949101059945533499566915089352767475136783798087536441874324671 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P03AtanDown ^ 2)) * q11EdgeS003G015082P03AtanH3) = N3.frac (-81949101059945533499566915089352767475136783798087536441874324671) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-81949101059945533499566915089352767475136783798087536441874324671 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72571672621010402714159358609336845759618617193590096417028135809093 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082P03AtanDown ^ 2)) * q11EdgeS003G015082P03AtanH3)) = N3.frac (72571672621010402714159358609336845759618617193590096417028135809093) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72571672621010402714159358609336845759618617193590096417028135809093 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72571672621010402714159358609336845759618617193590096417028135809093 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G015082P03AtanDown ^ 2)) * q11EdgeS003G015082P03AtanH3)) = q11EdgeS003G015082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P03AtanDown ^ 2) 2 3 q11EdgeS003G015082P03AtanH3 q11EdgeS003G015082P03AtanH2 q11EdgeS003G015082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b017e14f717254f6 : q11EdgeS003G015082P03AtanH1 = N3.frac (571698028026982525937871966840916023902796591487828011665348531319703336015044247813242683) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G015082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P03AtanH1_exact : hsum (-q11EdgeS003G015082P03AtanDown ^ 2) 1 5 = q11EdgeS003G015082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G015082P03AtanDown = N3.frac (-6111191873) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6111191873 : Int) * (-6111191873 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37346666108621248129 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanDown) = N3.frac (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P03AtanDown ^ 2) = (q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanDown) := pow_two q11EdgeS003G015082P03AtanDown
  have hBridge8 : (q11EdgeS003G015082P03AtanDown ^ 2) = N3.frac (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P03AtanDown ^ 2)) = N3.frac (-37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P03AtanH1 = N3.frac (571698028026982525937871966840916023902796591487828011665348531319703336015044247813242683) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_b017e14f717254f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P03AtanH2 = N3.frac (72571672621010402714159358609336845759618617193590096417028135809093) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_13de0e54a9a27a0e
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-37346666108621248129 : Int) * (72571672621010402714159358609336845759618617193590096417028135809093 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-2710310026321045751594529768662046413230262683108601978387361991895883034431800927436997 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P03AtanDown ^ 2)) * q11EdgeS003G015082P03AtanH2) = N3.frac (-2710310026321045751594529768662046413230262683108601978387361991895883034431800927436997) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-2710310026321045751594529768662046413230262683108601978387361991895883034431800927436997 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (571698028026982525937871966840916023902796591487828011665348531319703336015044247813242683 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082P03AtanDown ^ 2)) * q11EdgeS003G015082P03AtanH2)) = N3.frac (571698028026982525937871966840916023902796591487828011665348531319703336015044247813242683) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (571698028026982525937871966840916023902796591487828011665348531319703336015044247813242683 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (571698028026982525937871966840916023902796591487828011665348531319703336015044247813242683 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G015082P03AtanDown ^ 2)) * q11EdgeS003G015082P03AtanH2)) = q11EdgeS003G015082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P03AtanDown ^ 2) 1 4 q11EdgeS003G015082P03AtanH2 q11EdgeS003G015082P03AtanH1 q11EdgeS003G015082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f60305abb3d99d7b : q11EdgeS003G015082P03AtanH0 = N3.frac (8116349033943651225895833361521637264629533871497096232642638525247938242981135404215455441225642278883418001733) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G015082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P03AtanH0_exact : hsum (-q11EdgeS003G015082P03AtanDown ^ 2) 0 6 = q11EdgeS003G015082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G015082P03AtanDown = N3.frac (-6111191873) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6111191873 : Int) * (-6111191873 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37346666108621248129 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanDown) = N3.frac (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G015082P03AtanDown ^ 2) = (q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanDown) := pow_two q11EdgeS003G015082P03AtanDown
  have hBridge8 : (q11EdgeS003G015082P03AtanDown ^ 2) = N3.frac (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G015082P03AtanDown ^ 2)) = N3.frac (-37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G015082P03AtanH0 = N3.frac (8116349033943651225895833361521637264629533871497096232642638525247938242981135404215455441225642278883418001733) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_f60305abb3d99d7b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G015082P03AtanH1 = N3.frac (571698028026982525937871966840916023902796591487828011665348531319703336015044247813242683) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_b017e14f717254f6
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-37346666108621248129 : Int) * (571698028026982525937871966840916023902796591487828011665348531319703336015044247813242683 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-21351015367680908741216906353415535227206160470232119358124691111166029040982852386261588177581277122236690107 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G015082P03AtanDown ^ 2)) * q11EdgeS003G015082P03AtanH1) = N3.frac (-21351015367680908741216906353415535227206160470232119358124691111166029040982852386261588177581277122236690107) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-21351015367680908741216906353415535227206160470232119358124691111166029040982852386261588177581277122236690107 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8116349033943651225895833361521637264629533871497096232642638525247938242981135404215455441225642278883418001733 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082P03AtanDown ^ 2)) * q11EdgeS003G015082P03AtanH1)) = N3.frac (8116349033943651225895833361521637264629533871497096232642638525247938242981135404215455441225642278883418001733) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8116349033943651225895833361521637264629533871497096232642638525247938242981135404215455441225642278883418001733 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8116349033943651225895833361521637264629533871497096232642638525247938242981135404215455441225642278883418001733 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G015082P03AtanDown ^ 2)) * q11EdgeS003G015082P03AtanH1)) = q11EdgeS003G015082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G015082P03AtanDown ^ 2) 0 5 q11EdgeS003G015082P03AtanH1 q11EdgeS003G015082P03AtanH0 q11EdgeS003G015082P03AtanH1_exact hBridge33
theorem q11EdgeS003G015082P03AtanP0_exact : (q11EdgeS003G015082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G015082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G015082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G015082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6443bc3f34d19766 : q11EdgeS003G015082P03AtanP1 = N3.frac (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G015082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P03AtanP1_exact : (q11EdgeS003G015082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G015082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G015082P03AtanP1 = N3.frac (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_6443bc3f34d19766
  have hBridge2 : q11EdgeS003G015082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G015082P03AtanDown = N3.frac (-6111191873) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6111191873 : Int) * (-6111191873 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37346666108621248129 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanDown) = N3.frac (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P03AtanDown ^ 2) = (q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanDown) := pow_two q11EdgeS003G015082P03AtanDown
  have hBridge10 : (q11EdgeS003G015082P03AtanDown ^ 2) = N3.frac (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (37346666108621248129 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37346666108621248129 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P03AtanP0 * (q11EdgeS003G015082P03AtanDown ^ 2)) = N3.frac (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37346666108621248129 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (37346666108621248129 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P03AtanP0 * (q11EdgeS003G015082P03AtanDown ^ 2)) = q11EdgeS003G015082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P03AtanDown ^ 2) 0 q11EdgeS003G015082P03AtanP0 q11EdgeS003G015082P03AtanP1 q11EdgeS003G015082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2ba65e985975f8cd : q11EdgeS003G015082P03AtanP2 = N3.frac (1394773469428838960552351373101786000641) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G015082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P03AtanP2_exact : (q11EdgeS003G015082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G015082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G015082P03AtanP2 = N3.frac (1394773469428838960552351373101786000641) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_2ba65e985975f8cd
  have hBridge2 : q11EdgeS003G015082P03AtanP1 = N3.frac (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_6443bc3f34d19766
  have hBridge3 : q11EdgeS003G015082P03AtanDown = N3.frac (-6111191873) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6111191873 : Int) * (-6111191873 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37346666108621248129 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanDown) = N3.frac (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P03AtanDown ^ 2) = (q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanDown) := pow_two q11EdgeS003G015082P03AtanDown
  have hBridge10 : (q11EdgeS003G015082P03AtanDown ^ 2) = N3.frac (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37346666108621248129 : Int) * (37346666108621248129 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (1394773469428838960552351373101786000641 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P03AtanP1 * (q11EdgeS003G015082P03AtanDown ^ 2)) = N3.frac (1394773469428838960552351373101786000641) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1394773469428838960552351373101786000641 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (1394773469428838960552351373101786000641 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P03AtanP1 * (q11EdgeS003G015082P03AtanDown ^ 2)) = q11EdgeS003G015082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P03AtanDown ^ 2) 1 q11EdgeS003G015082P03AtanP1 q11EdgeS003G015082P03AtanP2 q11EdgeS003G015082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_be0ed202a121d30b : q11EdgeS003G015082P03AtanP3 = N3.frac (52090139059922094534111954888413187161498166454684614050689) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G015082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P03AtanP3_exact : (q11EdgeS003G015082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G015082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G015082P03AtanP3 = N3.frac (52090139059922094534111954888413187161498166454684614050689) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_be0ed202a121d30b
  have hBridge2 : q11EdgeS003G015082P03AtanP2 = N3.frac (1394773469428838960552351373101786000641) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_2ba65e985975f8cd
  have hBridge3 : q11EdgeS003G015082P03AtanDown = N3.frac (-6111191873) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6111191873 : Int) * (-6111191873 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37346666108621248129 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanDown) = N3.frac (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P03AtanDown ^ 2) = (q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanDown) := pow_two q11EdgeS003G015082P03AtanDown
  have hBridge10 : (q11EdgeS003G015082P03AtanDown ^ 2) = N3.frac (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1394773469428838960552351373101786000641 : Int) * (37346666108621248129 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (52090139059922094534111954888413187161498166454684614050689 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P03AtanP2 * (q11EdgeS003G015082P03AtanDown ^ 2)) = N3.frac (52090139059922094534111954888413187161498166454684614050689) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52090139059922094534111954888413187161498166454684614050689 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (52090139059922094534111954888413187161498166454684614050689 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P03AtanP2 * (q11EdgeS003G015082P03AtanDown ^ 2)) = q11EdgeS003G015082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P03AtanDown ^ 2) 2 q11EdgeS003G015082P03AtanP2 q11EdgeS003G015082P03AtanP3 q11EdgeS003G015082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fac99bec8a0a7912 : q11EdgeS003G015082P03AtanP4 = N3.frac (1945393031022560370487817415623803877515543391940319950142830850112489652410881) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G015082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P03AtanP4_exact : (q11EdgeS003G015082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G015082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G015082P03AtanP4 = N3.frac (1945393031022560370487817415623803877515543391940319950142830850112489652410881) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_fac99bec8a0a7912
  have hBridge2 : q11EdgeS003G015082P03AtanP3 = N3.frac (52090139059922094534111954888413187161498166454684614050689) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_be0ed202a121d30b
  have hBridge3 : q11EdgeS003G015082P03AtanDown = N3.frac (-6111191873) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6111191873 : Int) * (-6111191873 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37346666108621248129 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanDown) = N3.frac (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P03AtanDown ^ 2) = (q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanDown) := pow_two q11EdgeS003G015082P03AtanDown
  have hBridge10 : (q11EdgeS003G015082P03AtanDown ^ 2) = N3.frac (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52090139059922094534111954888413187161498166454684614050689 : Int) * (37346666108621248129 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (1945393031022560370487817415623803877515543391940319950142830850112489652410881 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P03AtanP3 * (q11EdgeS003G015082P03AtanDown ^ 2)) = N3.frac (1945393031022560370487817415623803877515543391940319950142830850112489652410881) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1945393031022560370487817415623803877515543391940319950142830850112489652410881 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (1945393031022560370487817415623803877515543391940319950142830850112489652410881 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P03AtanP3 * (q11EdgeS003G015082P03AtanDown ^ 2)) = q11EdgeS003G015082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P03AtanDown ^ 2) 3 q11EdgeS003G015082P03AtanP3 q11EdgeS003G015082P03AtanP4 q11EdgeS003G015082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0534daa816e99288 : q11EdgeS003G015082P03AtanP5 = N3.frac (72653943979638219752573698689924769337198631165750383941336748117760552237590013569213268160491649) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G015082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P03AtanP5_exact : (q11EdgeS003G015082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G015082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G015082P03AtanP5 = N3.frac (72653943979638219752573698689924769337198631165750383941336748117760552237590013569213268160491649) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_0534daa816e99288
  have hBridge2 : q11EdgeS003G015082P03AtanP4 = N3.frac (1945393031022560370487817415623803877515543391940319950142830850112489652410881) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_fac99bec8a0a7912
  have hBridge3 : q11EdgeS003G015082P03AtanDown = N3.frac (-6111191873) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6111191873 : Int) * (-6111191873 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37346666108621248129 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanDown) = N3.frac (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P03AtanDown ^ 2) = (q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanDown) := pow_two q11EdgeS003G015082P03AtanDown
  have hBridge10 : (q11EdgeS003G015082P03AtanDown ^ 2) = N3.frac (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1945393031022560370487817415623803877515543391940319950142830850112489652410881 : Int) * (37346666108621248129 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (72653943979638219752573698689924769337198631165750383941336748117760552237590013569213268160491649 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P03AtanP4 * (q11EdgeS003G015082P03AtanDown ^ 2)) = N3.frac (72653943979638219752573698689924769337198631165750383941336748117760552237590013569213268160491649) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72653943979638219752573698689924769337198631165750383941336748117760552237590013569213268160491649 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (72653943979638219752573698689924769337198631165750383941336748117760552237590013569213268160491649 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P03AtanP4 * (q11EdgeS003G015082P03AtanDown ^ 2)) = q11EdgeS003G015082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P03AtanDown ^ 2) 4 q11EdgeS003G015082P03AtanP4 q11EdgeS003G015082P03AtanP5 q11EdgeS003G015082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_26fc67dce97fb325 : q11EdgeS003G015082P03AtanP6 = N3.frac (2713382587282021470496721356753394637320999256323413614042992106049087909638069538112206833632307327172012800661374721) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS003G015082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P03AtanP6_exact : (q11EdgeS003G015082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G015082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G015082P03AtanP6 = N3.frac (2713382587282021470496721356753394637320999256323413614042992106049087909638069538112206833632307327172012800661374721) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_26fc67dce97fb325
  have hBridge2 : q11EdgeS003G015082P03AtanP5 = N3.frac (72653943979638219752573698689924769337198631165750383941336748117760552237590013569213268160491649) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_0534daa816e99288
  have hBridge3 : q11EdgeS003G015082P03AtanDown = N3.frac (-6111191873) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6111191873 : Int) * (-6111191873 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (37346666108621248129 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanDown) = N3.frac (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G015082P03AtanDown ^ 2) = (q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanDown) := pow_two q11EdgeS003G015082P03AtanDown
  have hBridge10 : (q11EdgeS003G015082P03AtanDown ^ 2) = N3.frac (37346666108621248129) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72653943979638219752573698689924769337198631165750383941336748117760552237590013569213268160491649 : Int) * (37346666108621248129 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (2713382587282021470496721356753394637320999256323413614042992106049087909638069538112206833632307327172012800661374721 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G015082P03AtanP5 * (q11EdgeS003G015082P03AtanDown ^ 2)) = N3.frac (2713382587282021470496721356753394637320999256323413614042992106049087909638069538112206833632307327172012800661374721) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2713382587282021470496721356753394637320999256323413614042992106049087909638069538112206833632307327172012800661374721 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (2713382587282021470496721356753394637320999256323413614042992106049087909638069538112206833632307327172012800661374721 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G015082P03AtanP5 * (q11EdgeS003G015082P03AtanDown ^ 2)) = q11EdgeS003G015082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G015082P03AtanDown ^ 2) 5 q11EdgeS003G015082P03AtanP5 q11EdgeS003G015082P03AtanP6 q11EdgeS003G015082P03AtanP5_exact hBridge19
def q11EdgeS003G015082P03AtanSeries : QI := ⟨((-3045016670961239133918352795601187342197357761021078755301884393953536392939415063983259617780732184701513147648465911449505361199969670965995977 : Rat) / (45045 * 2 ^ 468)), ((-3045016670929900494054237707676567213731474699094473966225896424510673173114443203723338488121769522058377849304732864615132110654526154633139767 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS003G015082P03AtanShifted : QI := ⟨((511675756133460275253689617609863499659110573760977219126473058377888453334962745953803440876636121708530817981767144805055270777318160274476028329641124330119 : Rat) / (4295825958251953125 * 2 ^ 468)), ((511675756136448960855188868863701493640460440507050797809670042830797661223468777318874088600454872548744912101866366895043022862377672810425031846545833297273 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS003G015082P03AtanPositive : QI := ⟨((4631182156387107752907422196305748150185174506125629548288991002547348168238444919428193514509524200376700558318781052125906511757997757962385349767559356119687 : Rat) / (4295825958251953125 * 2 ^ 468)), ((4631182156390096438525291672727533950358921518334860709097167874546337497139640813804310110599876955945028790378581014121236537735934400490842386349644538676601 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS003G015082P03AtanValue : QI := ⟨((1555274462951 : Rat) / 1099511627776), ((1555274462953 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_71bab20eb73800a8 : q11EdgeS003G015082P03AtanSeries.lo = N3.frac (-3045016670961239133918352795601187342197357761021078755301884393953536392939415063983259617780732184701513147648465911449505361199969670965995977) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G015082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_911f5b95877cccf1 : q11EdgeS003G015082P03AtanSeries.hi = N3.frac (-3045016670929900494054237707676567213731474699094473966225896424510673173114443203723338488121769522058377849304732864615132110654526154633139767) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G015082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P03AtanSeries_exact : atser q11EdgeS003G015082P03AtanRatio = q11EdgeS003G015082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G015082P03AtanRatio q11EdgeS003G015082P03AtanDown q11EdgeS003G015082P03AtanUp q11EdgeS003G015082P03AtanH0 q11EdgeS003G015082P03AtanP6 q11EdgeS003G015082P03AtanSeries
    q11EdgeS003G015082P03AtanDown_exact q11EdgeS003G015082P03AtanUp_exact q11EdgeS003G015082P03AtanH0_exact q11EdgeS003G015082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P03AtanDown = N3.frac (-6111191873) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G015082P03AtanUp = N3.frac (-97779069967) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G015082P03AtanH0 = N3.frac (8116349033943651225895833361521637264629533871497096232642638525247938242981135404215455441225642278883418001733) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_f60305abb3d99d7b
  have hBridge7 : q11EdgeS003G015082P03AtanP6 = N3.frac (2713382587282021470496721356753394637320999256323413614042992106049087909638069538112206833632307327172012800661374721) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_26fc67dce97fb325
  have hInt8 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-6111191873 : Int) * 1 < (0 : Int) * 68719476736 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6111191872 rfl
  have hBridge11 : q11EdgeS003G015082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-6111191873 : Int) * (8116349033943651225895833361521637264629533871497096232642638525247938242981135404215455441225642278883418001733 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (-49600566254667842511641103983493300565257957751271280840024609868771905500512213974554061233411774253917543606652609515909 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanH0) = N3.frac (-49600566254667842511641103983493300565257957751271280840024609868771905500512213974554061233411774253917543606652609515909) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G015082P03AtanDown) = N3.frac (6111191873) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-6111191873) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (6111191873 : Int) * (2713382587282021470496721356753394637320999256323413614042992106049087909638069538112206833632307327172012800661374721 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (16582001615737602769511072828536878972757873147482689137757092031090340172442728932720182163788819608051956700453762219982842433 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G015082P03AtanDown) * q11EdgeS003G015082P03AtanP6) = N3.frac (16582001615737602769511072828536878972757873147482689137757092031090340172442728932720182163788819608051956700453762219982842433) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16582001615737602769511072828536878972757873147482689137757092031090340172442728932720182163788819608051956700453762219982842433 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (16582001615737602769511072828536878972757873147482689137757092031090340172442728932720182163788819608051956700453762219982842433 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G015082P03AtanDown) * q11EdgeS003G015082P03AtanP6) / (13 : Rat)) = N3.frac (16582001615737602769511072828536878972757873147482689137757092031090340172442728932720182163788819608051956700453762219982842433) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-49600566254667842511641103983493300565257957751271280840024609868771905500512213974554061233411774253917543606652609515909 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (16582001615737602769511072828536878972757873147482689137757092031090340172442728932720182163788819608051956700453762219982842433 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-3045016670961239133918352795601187342197357761021078755301884393953536392939415063983259617780732184701513147648465911449505361199969670965995977 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanH0) - (((-q11EdgeS003G015082P03AtanDown) * q11EdgeS003G015082P03AtanP6) / (13 : Rat))) = N3.frac (-3045016670961239133918352795601187342197357761021078755301884393953536392939415063983259617780732184701513147648465911449505361199969670965995977) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-49600566254667842511641103983493300565257957751271280840024609868771905500512213974554061233411774253917543606652609515909 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (16582001615737602769511072828536878972757873147482689137757092031090340172442728932720182163788819608051956700453762219982842433 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-3045016670961124220647155734013994630462656000449797543240972338917811736291639607925864589669228433839118091128582111389571216627785189867935287 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanH0) + (((-q11EdgeS003G015082P03AtanDown) * q11EdgeS003G015082P03AtanP6) / (13 : Rat))) = N3.frac (-3045016670961124220647155734013994630462656000449797543240972338917811736291639607925864589669228433839118091128582111389571216627785189867935287) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-97779069967 : Int) * 68719476736 - (-6111191873 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge44 : (q11EdgeS003G015082P03AtanUp - q11EdgeS003G015082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-3045016670961124220647155734013994630462656000449797543240972338917811736291639607925864589669228433839118091128582111389571216627785189867935287 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-3045016670929900494054237707676567213731474699094473966225896424510673173114443203723338488121769522058377849304732864615132110654526154633139767 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanH0) + (((-q11EdgeS003G015082P03AtanDown) * q11EdgeS003G015082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G015082P03AtanUp - q11EdgeS003G015082P03AtanDown)) = N3.frac (-3045016670929900494054237707676567213731474699094473966225896424510673173114443203723338488121769522058377849304732864615132110654526154633139767) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G015082P03AtanSeries.lo = N3.frac (-3045016670961239133918352795601187342197357761021078755301884393953536392939415063983259617780732184701513147648465911449505361199969670965995977) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_71bab20eb73800a8
  have hBridge53 : q11EdgeS003G015082P03AtanSeries.hi = N3.frac (-3045016670929900494054237707676567213731474699094473966225896424510673173114443203723338488121769522058377849304732864615132110654526154633139767) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_911f5b95877cccf1
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-3045016670961239133918352795601187342197357761021078755301884393953536392939415063983259617780732184701513147648465911449505361199969670965995977 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (-3045016670961239133918352795601187342197357761021078755301884393953536392939415063983259617780732184701513147648465911449505361199969670965995977 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanH0) - (((-q11EdgeS003G015082P03AtanDown) * q11EdgeS003G015082P03AtanP6) / (13 : Rat))) = q11EdgeS003G015082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-3045016670929900494054237707676567213731474699094473966225896424510673173114443203723338488121769522058377849304732864615132110654526154633139767 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (-3045016670929900494054237707676567213731474699094473966225896424510673173114443203723338488121769522058377849304732864615132110654526154633139767 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G015082P03AtanDown * q11EdgeS003G015082P03AtanH0) + (((-q11EdgeS003G015082P03AtanDown) * q11EdgeS003G015082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G015082P03AtanUp - q11EdgeS003G015082P03AtanDown)) = q11EdgeS003G015082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_bd88a006516df72a : q11EdgeS003G015082P03AtanShifted.lo = N3.frac (511675756133460275253689617609863499659110573760977219126473058377888453334962745953803440876636121708530817981767144805055270777318160274476028329641124330119) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G015082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9a274c55447f58c6 : q11EdgeS003G015082P03AtanShifted.hi = N3.frac (511675756136448960855188868863701493640460440507050797809670042830797661223468777318874088600454872548744912101866366895043022862377672810425031846545833297273) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G015082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P03AtanShifted_exact : atanS q11EdgeS003G015082P03AtanReduced = q11EdgeS003G015082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G015082P03AtanReduced q11EdgeS003G015082P03AtanRatio q11EdgeS003G015082P03AtanIndex q11EdgeS003G015082P03AtanSeries q11EdgeS003G015082P03AtanShifted
    q11EdgeS003G015082P03AtanIndex_exact q11EdgeS003G015082P03AtanRatio_exact q11EdgeS003G015082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G015082P03AtanSeries.lo = N3.frac (-3045016670961239133918352795601187342197357761021078755301884393953536392939415063983259617780732184701513147648465911449505361199969670965995977) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_71bab20eb73800a8
  have hBridge9 : q11EdgeS003G015082P03AtanSeries.hi = N3.frac (-3045016670929900494054237707676567213731474699094473966225896424510673173114443203723338488121769522058377849304732864615132110654526154633139767) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_911f5b95877cccf1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (-3045016670961239133918352795601187342197357761021078755301884393953536392939415063983259617780732184701513147648465911449505361199969670965995977 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (511675756133460275253689617609863499659110573760977219126473058377888453334962745953803440876636121708530817981767144805055270777318160274476028329641124330119 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G015082P03AtanSeries.lo) = N3.frac (511675756133460275253689617609863499659110573760977219126473058377888453334962745953803440876636121708530817981767144805055270777318160274476028329641124330119) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (-3045016670929900494054237707676567213731474699094473966225896424510673173114443203723338488121769522058377849304732864615132110654526154633139767 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (511675756136448960855188868863701493640460440507050797809670042830797661223468777318874088600454872548744912101866366895043022862377672810425031846545833297273 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G015082P03AtanSeries.hi) = N3.frac (511675756136448960855188868863701493640460440507050797809670042830797661223468777318874088600454872548744912101866366895043022862377672810425031846545833297273) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G015082P03AtanShifted.lo = N3.frac (511675756133460275253689617609863499659110573760977219126473058377888453334962745953803440876636121708530817981767144805055270777318160274476028329641124330119) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bd88a006516df72a
  have hBridge21 : q11EdgeS003G015082P03AtanShifted.hi = N3.frac (511675756136448960855188868863701493640460440507050797809670042830797661223468777318874088600454872548744912101866366895043022862377672810425031846545833297273) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9a274c55447f58c6
  have hInt22 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (511675756133460275253689617609863499659110573760977219126473058377888453334962745953803440876636121708530817981767144805055270777318160274476028329641124330119 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (511675756133460275253689617609863499659110573760977219126473058377888453334962745953803440876636121708530817981767144805055270777318160274476028329641124330119 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G015082P03AtanSeries.lo) = q11EdgeS003G015082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (511675756136448960855188868863701493640460440507050797809670042830797661223468777318874088600454872548744912101866366895043022862377672810425031846545833297273 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (511675756136448960855188868863701493640460440507050797809670042830797661223468777318874088600454872548744912101866366895043022862377672810425031846545833297273 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G015082P03AtanSeries.hi) = q11EdgeS003G015082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G015082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3fdf77acb11dfbd0 : q11EdgeS003G015082P03AtanPositive.lo = N3.frac (4631182156387107752907422196305748150185174506125629548288991002547348168238444919428193514509524200376700558318781052125906511757997757962385349767559356119687) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G015082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4b4655742be2c087 : q11EdgeS003G015082P03AtanPositive.hi = N3.frac (4631182156390096438525291672727533950358921518334860709097167874546337497139640813804310110599876955945028790378581014121236537735934400490842386349644538676601) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G015082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G015082P03AtanPositive_exact : atanP q11EdgeS003G015082P03AtanMagnitude = q11EdgeS003G015082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G015082P03AtanMagnitude q11EdgeS003G015082P03AtanReduced q11EdgeS003G015082P03AtanShifted q11EdgeS003G015082P03AtanPositive
    q11EdgeS003G015082P03AtanReduced_exact q11EdgeS003G015082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P03AtanMagnitude = N3.frac (2212379086739280923439) (348598722212500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (348598722212500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348598722212499999999 rfl
  have hInt7 : (1 : Int) * 348598722212500000000 < (2212379086739280923439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1863780364526780923438 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G015082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G015082P03AtanShifted.lo = N3.frac (511675756133460275253689617609863499659110573760977219126473058377888453334962745953803440876636121708530817981767144805055270777318160274476028329641124330119) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bd88a006516df72a
  have hBridge24 : q11EdgeS003G015082P03AtanShifted.hi = N3.frac (511675756136448960855188868863701493640460440507050797809670042830797661223468777318874088600454872548744912101866366895043022862377672810425031846545833297273) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9a274c55447f58c6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (511675756136448960855188868863701493640460440507050797809670042830797661223468777318874088600454872548744912101866366895043022862377672810425031846545833297273 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (4631182156387107752907422196305748150185174506125629548288991002547348168238444919428193514509524200376700558318781052125906511757997757962385349767559356119687 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082P03AtanShifted.hi) = N3.frac (4631182156387107752907422196305748150185174506125629548288991002547348168238444919428193514509524200376700558318781052125906511757997757962385349767559356119687) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (511675756133460275253689617609863499659110573760977219126473058377888453334962745953803440876636121708530817981767144805055270777318160274476028329641124330119 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (4631182156390096438525291672727533950358921518334860709097167874546337497139640813804310110599876955945028790378581014121236537735934400490842386349644538676601 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082P03AtanShifted.lo) = N3.frac (4631182156390096438525291672727533950358921518334860709097167874546337497139640813804310110599876955945028790378581014121236537735934400490842386349644538676601) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G015082P03AtanPositive.lo = N3.frac (4631182156387107752907422196305748150185174506125629548288991002547348168238444919428193514509524200376700558318781052125906511757997757962385349767559356119687) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3fdf77acb11dfbd0
  have hBridge46 : q11EdgeS003G015082P03AtanPositive.hi = N3.frac (4631182156390096438525291672727533950358921518334860709097167874546337497139640813804310110599876955945028790378581014121236537735934400490842386349644538676601) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4b4655742be2c087
  have hInt47 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (4631182156387107752907422196305748150185174506125629548288991002547348168238444919428193514509524200376700558318781052125906511757997757962385349767559356119687 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (4631182156387107752907422196305748150185174506125629548288991002547348168238444919428193514509524200376700558318781052125906511757997757962385349767559356119687 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G015082P03AtanShifted.hi) = q11EdgeS003G015082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (4631182156390096438525291672727533950358921518334860709097167874546337497139640813804310110599876955945028790378581014121236537735934400490842386349644538676601 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (4631182156390096438525291672727533950358921518334860709097167874546337497139640813804310110599876955945028790378581014121236537735934400490842386349644538676601 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G015082P03AtanShifted.lo) = q11EdgeS003G015082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G015082P03AtanValue_exact : atanI q11EdgeS003G015082P03AtanArgument = q11EdgeS003G015082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G015082P03AtanArgument q11EdgeS003G015082P03AtanMagnitude q11EdgeS003G015082P03AtanPositive q11EdgeS003G015082P03AtanValue
    q11EdgeS003G015082P03AtanMagnitude_exact q11EdgeS003G015082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P03AtanArgument = N3.frac (2212379086739280923439) (348598722212500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (348598722212500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348598722212499999999 rfl
  have hInt7 : (0 : Int) * 348598722212500000000 ≤ (2212379086739280923439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2212379086739280923439 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G015082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G015082P03AtanPositive.lo = N3.frac (4631182156387107752907422196305748150185174506125629548288991002547348168238444919428193514509524200376700558318781052125906511757997757962385349767559356119687) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3fdf77acb11dfbd0
  have hBridge10 : q11EdgeS003G015082P03AtanPositive.hi = N3.frac (4631182156390096438525291672727533950358921518334860709097167874546337497139640813804310110599876955945028790378581014121236537735934400490842386349644538676601) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4b4655742be2c087
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1555274462951 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) ≤ (4631182156387107752907422196305748150185174506125629548288991002547348168238444919428193514509524200376700558318781052125906511757997757962385349767559356119687 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2961029644128857788639223173247744071581133146328702786203521662934494904008087245812852223742902344885681869472218242251910202616162306352290885855520449626112 rfl
  have hInt13 : (4631182156387107752907422196305748150185174506125629548288991002547348168238444919428193514509524200376700558318781052125906511757997757962385349767559356119687 : Int) * 1099511627776 < ((1555274462951 : Int)+1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 313015389460703449840205919383772353414844362887321416334450939274694769298713699809975364197245636182772909103207756249696410419932411599709114144479550373887 rfl
  have hBridge14 : (rdn q11EdgeS003G015082P03AtanPositive.lo) = N3.frac (1555274462951) 1099511627776 := root129_rdn_cert (1555274462951 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1555274462953 : Int)-1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) < (4631182156390096438525291672727533950358921518334860709097167874546337497139640813804310110599876955945028790378581014121236537735934400490842386349644538676601 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2973079199153684883782351178455468661973455150773246806190301107733044529233408845062100480782376786944152677325046017079787677840092282449949399298154352869375 rfl
  have hInt17 : (4631182156390096438525291672727533950358921518334860709097167874546337497139640813804310110599876955945028790378581014121236537735934400490842386349644538676601 : Int) * 1099511627776 ≤ (1555274462953 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 300965834435876354697077914176047763022522358442777396347671494476145144073392100560727107157771194124302101250379981421818935196002435502050600701845647130624 rfl
  have hBridge18 : (rup q11EdgeS003G015082P03AtanPositive.hi) = N3.frac (1555274462953) 1099511627776 := root129_rup_cert (1555274462953 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G015082P03AtanValue.lo = N3.frac (1555274462951) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G015082P03AtanValue.hi = N3.frac (1555274462953) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1555274462951 : Int) * 1099511627776 = (1555274462951 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G015082P03AtanPositive.lo) = q11EdgeS003G015082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1555274462953 : Int) * 1099511627776 = (1555274462953 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G015082P03AtanPositive.hi) = q11EdgeS003G015082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G015082P03 : EV := ⟨⟨((-200055960031 : Rat) / 549755813888), ((-100027980013 : Rat) / 274877906944)⟩, ⟨((1250068346717 : Rat) / 2199023255552), ((1250068346727 : Rat) / 2199023255552)⟩, ⟨((1555274462951 : Rat) / 1099511627776), ((1555274462953 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G015082P03AtU_exact : edge q11EdgeS003G015082P03U q11EdgeS003G015082Y = q11EdgeS003G015082P03 := by
  refine q11Edge082_exact q11EdgeS003G015082P03U q11EdgeS003G015082Y q11EdgeS003G015082P03LogArgument q11EdgeS003G015082P03AtanArgument q11EdgeS003G015082P03LogValue q11EdgeS003G015082P03AtanValue q11EdgeS003G015082P03
    q11EdgeS003G015082P03LogArgument_exact q11EdgeS003G015082P03AtanArgument_exact q11EdgeS003G015082P03LogValue_exact q11EdgeS003G015082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G015082P03U = N3.frac (2212379086739280923439) (1268538329799689211250) := rfl
  have hBridge5 : q11EdgeS003G015082Y = N3.frac (278878977770000000) (1014830663839751369) := rfl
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
  have hInt17 : 0 < (1268538329799689211250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1268538329799689211249 rfl
  have hInt18 : (0 : Int) * 1268538329799689211250 ≤ (2212379086739280923439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2212379086739280923439 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G015082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1014830663839751369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1014830663839751368 rfl
  have hInt22 : (0 : Int) * 1014830663839751369 ≤ (278878977770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 278878977770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G015082P03LogValue.lo = N3.frac (1250068346717) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G015082P03LogValue.hi = N3.frac (1250068346727) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1250068346717 : Int) * (2199023255552 : Int) = (1250068346717 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P03LogValue.lo) = N3.frac (1250068346717) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1250068346727 : Int) * (2199023255552 : Int) = (1250068346727 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P03LogValue.hi) = N3.frac (1250068346727) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G015082P03AtanValue.lo = N3.frac (1555274462951) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G015082P03AtanValue.hi = N3.frac (1555274462953) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1250068346717 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-948954908835 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P03LogValue.lo) - (1 : Rat)) = N3.frac (-948954908835) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1268538329799689211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (557909057557721845072157212672000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2212379086739280923439 : Int) * (-948954908835 : Int) * (557909057557721845072157212672000 : Int) = (-419889598913026977223102171936713 : Int) * 1268538329799689211250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P03LogValue.lo) - (1 : Rat))) = N3.frac (-419889598913026977223102171936713) (557909057557721845072157212672000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (278878977770000000 : Int) * (1555274462951 : Int) * (8717329024339403829252456448 : Int) = (3388541815465317324994296875 : Int) * 1014830663839751369 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G015082Y * q11EdgeS003G015082P03AtanValue.lo) = N3.frac (3388541815465317324994296875) (8717329024339403829252456448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (557909057557721845072157212672000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (557909057557721845072157212672000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-419889598913026977223102171936713 : Int) * 8717329024339403829252456448 + (3388541815465317324994296875 : Int) * 557909057557721845072157212672000) * (557909057557721845072157212672000 : Int) = (-203022922723246668423467171936713 : Int) * 557909057557721845072157212672000 * 8717329024339403829252456448 := rfl
  have hBridge57 : ((q11EdgeS003G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P03AtanValue.lo)) = N3.frac (-203022922723246668423467171936713) (557909057557721845072157212672000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1250068346727 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-948954908825 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P03LogValue.hi) - (1 : Rat)) = N3.frac (-948954908825) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1268538329799689211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (111581811511544369014431442534400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2212379086739280923439 : Int) * (-948954908825 : Int) * (111581811511544369014431442534400 : Int) = (-83977919781720443809924722017967 : Int) * 1268538329799689211250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P03LogValue.hi) - (1 : Rat))) = N3.frac (-83977919781720443809924722017967) (111581811511544369014431442534400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1014830663839751369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (278878977770000000 : Int) * (1555274462953 : Int) * (8717329024339403829252456448 : Int) = (3388541815469674809021953125 : Int) * 1014830663839751369 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G015082Y * q11EdgeS003G015082P03AtanValue.hi) = N3.frac (3388541815469674809021953125) (8717329024339403829252456448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (111581811511544369014431442534400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8717329024339403829252456448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (111581811511544369014431442534400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-83977919781720443809924722017967 : Int) * 8717329024339403829252456448 + (3388541815469674809021953125 : Int) * 111581811511544369014431442534400) * (111581811511544369014431442534400 : Int) = (-40604584543708606254443722017967 : Int) * 111581811511544369014431442534400 * 8717329024339403829252456448 := rfl
  have hBridge77 : ((q11EdgeS003G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P03AtanValue.hi)) = N3.frac (-40604584543708606254443722017967) (111581811511544369014431442534400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (557909057557721845072157212672000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-400111920062 : Int) * 557909057557721845072157212672000 ≤ (-203022922723246668423467171936713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 122956672486785404681420340723712 rfl
  have hInt80 : (-203022922723246668423467171936713 : Int) * 1099511627776 < ((-400111920062 : Int)+1) * 557909057557721845072157212672000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434952385070936440390736871948287 rfl
  have hBridge81 : (rdn ((q11EdgeS003G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P03AtanValue.lo))) = N3.frac (-400111920062) 1099511627776 := root129_rdn_cert (-400111920062 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (111581811511544369014431442534400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-400111920052 : Int)-1) * 111581811511544369014431442534400 < (-40604584543708606254443722017967 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54695779020852509214368814071807 rfl
  have hInt84 : (-40604584543708606254443722017967 : Int) * 1099511627776 ≤ (-400111920052 : Int) * 111581811511544369014431442534400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56886032490691859800062628462592 rfl
  have hBridge85 : (rup ((q11EdgeS003G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P03AtanValue.hi))) = N3.frac (-400111920052) 1099511627776 := root129_rup_cert (-400111920052 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G015082P03.g.lo = N3.frac (-200055960031) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-400111920062 : Int) * 549755813888 = (-200055960031 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P03AtanValue.lo))) = q11EdgeS003G015082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G015082P03.g.hi = N3.frac (-100027980013) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-400111920052 : Int) * 274877906944 = (-100027980013 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G015082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G015082Y * q11EdgeS003G015082P03AtanValue.hi))) = q11EdgeS003G015082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G015082P03.l.lo = N3.frac (1250068346717) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1250068346717 : Int) * 2199023255552 = (1250068346717 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P03LogValue.lo) = q11EdgeS003G015082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G015082P03.l.hi = N3.frac (1250068346727) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1250068346727 : Int) * 2199023255552 = (1250068346727 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G015082P03LogValue.hi) = q11EdgeS003G015082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G015082P03.a.lo = N3.frac (1555274462951) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1555274462951 : Int) * 1099511627776 = (1555274462951 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G015082P03AtanValue.lo = q11EdgeS003G015082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G015082P03.a.hi = N3.frac (1555274462953) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1555274462953 : Int) * 1099511627776 = (1555274462953 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G015082P03AtanValue.hi = q11EdgeS003G015082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G015082P03_exact : edge (q11EdgeS003G015082X - pinnedEdge 3) q11EdgeS003G015082Y = q11EdgeS003G015082P03 := by
  rw [q11EdgeS003G015082P03U_exact]
  exact q11EdgeS003G015082P03AtU_exact

end Li2Lean.P0.Q11Data
end
